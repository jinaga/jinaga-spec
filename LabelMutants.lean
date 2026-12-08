import JinagaSpec

/-!
# Mutants of canonical labelling (jinaga-spec#117)

The procedure of `Label.lean` with one of its choices varied, for the normal
form (`Specification.normalize`) and for the canonical key of a form
(`Form.canon`). With nothing varied the family is the procedure
(`Procedure.normalize_default`, `Procedure.canonKey_default`). `lake exe
vectors` runs the mutants on the normal form vectors (`checkLabelMutants`,
`Vectors.lean`): each vector catches the mutants it names, by another normal
form (`NormalFormCase.catches`) or another canonical key
(`NormalFormCase.catchesByKey`); every mutant in `labelMutants` is caught by
some vector; and the search without automorphism pruning (`noAutPruning`)
gives the same normal form and canonical key on every vector of at most
`mutantUnknowns` unknowns it finishes, since pruning never
changes the result (`canonicalLeaf_least`).

Here, and not in the spec: `Specification.normalize` and `Form.canon` stay
the standalone procedure every implementation ports.
-/
namespace JinagaSpec

/-- The choices of `Label.lean`'s procedure a mutant varies. -/
structure Procedure where
  /-- Whether refinement and the invariant read the roles on an edge. -/
  roles : Bool := true
  /-- The target cell at the node `p` of the search of `G`, of the names `r`
  left. -/
  cell : CGraph → List Name → List Name → List Name := CGraph.cell
  /-- Whether the search prunes by automorphisms. -/
  autPrune : Bool := true

/-- `G` with the roles dropped from each edge whose label starts with one of
`tags`: the edge's kind is kept, the roles at either end are not. -/
def withoutRoles (tags : List Nat) (G : CGraph) : CGraph :=
  { G with edges := G.edges.map fun (x, l, y) => (x, if tags.any (l.head? == some ·) then l.take 1 else l, y) }

/-- A target-cell rule: the names of `r` whose cell, in `G` refined with `p`
individualized, has the least key, a cell of two or more keyed `0`, then
`rank` of its size among `r.length` names, then its colour, and a cell of one
keyed `1` and its colour. The spec's rule (`CGraph.cell`) ranks by the size
itself. -/
def cellRule (rank : Nat → Nat → List Nat) (G : CGraph) (p r : List Name) : List Name :=
  let c := (G.individualize p).colours
  let cellKey (u : Name) : List Nat :=
    let size := r.countP (lookup c · == lookup c u)
    if 2 ≤ size then 0 :: rank r.length size ++ [lookup c u] else [1, lookup c u]
  r.filter fun u => r.all fun v => cellKey u ≤ cellKey v

/-- The first largest cell of two or more, in colour order. -/
def largestCell : CGraph → List Name → List Name → List Name := cellRule fun n size => [n - size]

/-- The first cell of two or more in colour order, whatever its size:
nauty's first non-trivial cell. -/
def firstNonTrivialCell : CGraph → List Name → List Name → List Name := cellRule fun _ _ => []

/-- The nodes the search without automorphism pruning gives up after: it is
exponential where pruning is not, and each node refines a graph
(`alike-negatives-8` would take a minute, `lopsided-tree-5` longer). -/
def nodeCap : Nat := 500

/-- `search` without automorphism pruning, invariant pruning alone, counting
the nodes it searches below; past `nodeCap` it searches no further. -/
def searchNoAut (cell : List Name → List Name → List Name) (inv key : List Name → List Nat) :
    Nat → List Name → List Name → List Nat → Best × Nat → Best × Nat
  | _, p, [], t, (b, k) => (improve b p (t ++ 0 :: key p), k)
  | 0, _, _ :: _, _, st => st
  | n + 1, p, r@(_ :: _), t, (b, k) =>
    (byInvariant inv p (cell p r)).foldl (fun st u =>
      let t' := t ++ 1 :: inv (p ++ [u])
      if nodeCap < st.2 || beats st.1 t' then st else searchNoAut cell inv key n (p ++ [u]) (r.filter (· != u)) t' st)
      (b, k + 1)

/-- The search under `P` of the structure whose graph is `G`, its roles on the
edges whose labels start with one of `tags`: what `canonicalLeaf` gives;
`none` if the search gave up. -/
def Procedure.leaf (P : Procedure) (tags : List Nat) (G : CGraph) (key : List Name → List Nat)
    (domain : List Name) : Option Best :=
  let G := if P.roles then G else withoutRoles tags G
  if P.autPrune then some (canonicalLeaf (P.cell G) G.inv key domain) else
  match searchNoAut (P.cell G) G.inv key domain.length [] domain (tracePre G.inv []) (none, 0) with
  | (b, k) => if nodeCap < k then none else some b

/-- `Specification.normalize` under `P`; `none` if the search gave up. A
specification's roles are on its path edges, `1` and `2`. -/
def Procedure.normalize (P : Procedure) (s : Specification) : Option Specification :=
  let s := s.erase
  (P.leaf [1, 2] s.graph s.leafKey s.unknowns).map fun
    | some (o, _) => s.named o
    | none => s.named s.unknowns

/-- A condition of a form is smaller than the form: the measure of
`Procedure.canonKey` and of `Procedure.canonKey_default`. -/
theorem sizeOf_cond {c : Form} {e : Bool} {ns ts : List Label} {es : List Edge} {cs : List Form} (h : c ∈ cs) :
    sizeOf c < sizeOf (Form.mk e ns ts es cs) := by
  have := List.sizeOf_lt_of_mem h; simp; omega

/-- `Form.canon`'s key under `P`, no node coloured; `none` if a search gave
up. A form's roles are on its path edges, `0`. A condition's search that gives
up under some order of the nodes around it but not under the one chosen
leaves a key that is not the production's: a loud failure, not a silent one. -/
def Procedure.canonKey (P : Procedure) (outer : List Name) (F : Form) : Option (List Nat) :=
  match F with
  | .mk e ns ts es cs =>
    let conds (o : List Name) := cs.attach.mapM fun c => P.canonKey (outer ++ o) c.1
    let key (o : List Name) := levelKey outer noColour o e ns ts es ((conds o).getD [])
    match P.leaf [0] (formGraph outer noColour (.mk e ns ts es cs)) key (ns.map (·.name)) with
    | some (some (o, k)) => (conds o).map fun _ => k
    | some none => (conds (ns.map (·.name))).map fun _ => key (ns.map (·.name))
    | none => none
termination_by sizeOf F
decreasing_by exact sizeOf_cond c.2

/-- With nothing varied, the family's normal form is the spec's. -/
theorem Procedure.normalize_default (s : Specification) : ({} : Procedure).normalize s = some s.normalize := by
  simp only [Procedure.normalize, Procedure.leaf, Specification.normalize, Specification.leastNamed,
    Specification.leafOrder, if_true, Option.map_some]
  split <;> rename_i h <;> simp [h]

/-- With nothing varied, the family's canonical key is `Form.canon`'s. -/
theorem Procedure.canonKey_default (outer : List Name) (F : Form) :
    ({} : Procedure).canonKey outer F = some (F.canon outer).2 := by
  match F with
  | .mk e ns ts es cs =>
    have ih (o : List Name) : (cs.attach.mapM fun c => ({} : Procedure).canonKey (outer ++ o) c.1) =
        some (cs.attach.map fun c => (Form.canon (outer ++ o) c.1).2) :=
      (mapM_congr_mem fun c _ => Procedure.canonKey_default (outer ++ o) c.1).trans List.mapM_pure
    rw [Procedure.canonKey, Form.canon]
    simp only [Procedure.leaf, ih]
    split <;> simp_all
termination_by sizeOf F
decreasing_by exact sizeOf_cond c.2

/-- `Specification.canonKey` under `P`; `none` if a search gave up. -/
def Procedure.specCanonKey (P : Procedure) (s : Specification) : Option (Option (List Nat)) :=
  if s.canonical then (P.canonKey (s.usedGiven.map (·.name)) s.form).map some else some none

/-- The search without automorphism pruning runs on the vectors of at most
this many unknowns: on `cycle-family-2` and up it takes minutes even to give
up. -/
def mutantUnknowns : Nat := 20

/-- Each mutant of the procedure that some normal form vector must catch, by
another normal form (`NormalFormCase.catches`) or, where it changes only the
canonical key, by another canonical key (`NormalFormCase.catchesByKey`). -/
def labelMutants : List (String × Procedure) := [
  ("refinement that ignores roles", { roles := false }),
  ("another target-cell rule (the first largest cell)", { cell := largestCell }),
  ("another target-cell rule (the first non-trivial cell)", { cell := firstNonTrivialCell })
]

/-- The mutant that must give the same normal form and canonical key on every
vector it runs on: pruning never changes the result. -/
def noAutPruning : String × Procedure := ("search without automorphism pruning", { autPrune := false })

end JinagaSpec
