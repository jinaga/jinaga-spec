import JinagaSpec

/-!
# Mutants of canonical labelling (jinaga-spec#117)

The procedure of `Label.lean` with one of its choices varied, for the normal
form (`Specification.normalize`) and for the canonical key of a form
(`Form.canon`). `lake exe vectors` runs them on the normal form vectors
(`checkLabelMutants`, `Vectors.lean`): with nothing varied the family is the
production procedure on every vector of at most `mutantUnknowns` unknowns; each vector catches the mutants it
names (`NormalFormCase.catches`), by another normal form or another
canonical key; every mutant in `labelMutants` is caught by some vector; and
the search without automorphism pruning (`noAutPruning`) gives the same normal
form and canonical key on every such vector it finishes, since pruning never
changes the result (`canonicalLeaf_least`).

Here, and not in the spec: `Specification.normalize` and `Form.canon` stay
the standalone procedure every implementation ports.
-/
namespace JinagaSpec

/-- The choices of `Label.lean`'s procedure a mutant varies. -/
structure Procedure where
  /-- Whether refinement and the invariant read the roles on an edge. -/
  roles : Bool := true
  /-- The target cell among the names `r` coloured `c`. -/
  cell : List (Name × Nat) → List Name → List Name := targetCell
  /-- Whether the search prunes by automorphisms. -/
  autPrune : Bool := true

/-- `G` with the roles dropped from each edge whose label starts with one of
`tags`: the edge's kind is kept, the roles at either end are not. -/
def withoutRoles (tags : List Nat) (G : CGraph) : CGraph :=
  { G with edges := G.edges.map fun (x, l, y) => (x, if tags.any (l.head? == some ·) then l.take 1 else l, y) }

/-- The first largest cell of two or more, in colour order; or, if each is
alone, the one of least colour: `targetCell` with larger before smaller. -/
def largestCell (c : List (Name × Nat)) (r : List Name) : List Name :=
  let cellKey (u : Name) : List Nat :=
    let size := r.countP (lookup c · == lookup c u)
    if 2 ≤ size then [0, r.length - size, lookup c u] else [1, lookup c u]
  let keys := r.map fun u => (u, cellKey u)
  (keys.filter fun (_, k) => keys.all fun (_, k') => k ≤ k').map (·.1)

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

/-- The canonical leaf under `P` of the structure whose graph, its names `p`
individualized, is `graph p`, its roles on the edges whose labels start with
one of `tags`; `none` if the search gave up. -/
def Procedure.leaf (P : Procedure) (tags : List Nat) (graph : List Name → CGraph) (key : List Name → List Nat)
    (domain : List Name) : Option (List Name × List Nat) :=
  let G (p : List Name) := if P.roles then graph p else withoutRoles tags (graph p)
  let cell (p r : List Name) := P.cell (G p).colours r
  let inv (p : List Name) := (G p).invariant
  if P.autPrune then canonicalLeaf cell inv key domain else
  match searchNoAut cell inv key domain.length [] domain (tracePre inv []) (none, 0) with
  | (b, k) => if nodeCap < k then none else b

/-- `Specification.normalize` under `P`; `none` if the search gave up. A
specification's roles are on its path edges, `1` and `2`. -/
def Procedure.normalize (P : Procedure) (s : Specification) : Option Specification :=
  let s := s.erase
  (P.leaf [1, 2] s.graph s.leafKey s.unknowns).map (s.named ·.1)

/-- `Form.canon`'s key under `P`, no node coloured; `none` if a search gave
up. A form's roles are on its path edges, `0`. A condition's search that gives
up under some order of the nodes around it but not under the one chosen
leaves a key that is not the production's: a loud failure, not a silent one. -/
partial def Procedure.canonKey (P : Procedure) (outer : List Name) : Form → Option (List Nat)
  | .mk e ns ts es cs =>
    let conds (o : List Name) := cs.mapM (P.canonKey (outer ++ o))
    let key (o : List Name) := levelKey outer noColour o e ns ts es ((conds o).getD [])
    match P.leaf [0] (formGraph outer noColour (.mk e ns ts es cs)) key (ns.map (·.name)) with
    | some (o, k) => (conds o).map fun _ => k
    | none => none

/-- `Specification.canonKey` under `P`; `none` if a search gave up. -/
def Procedure.specCanonKey (P : Procedure) (s : Specification) : Option (Option (List Nat)) :=
  if s.canonical then (P.canonKey (s.usedGiven.map (·.name)) s.form).map some else some none

/-- The family with nothing varied, and the search without automorphism
pruning, run on the vectors of at most this many unknowns: each search of the
family copies `Form.canon`'s recursion and the search without pruning is
exponential, and on `cycle-family-2` and up either takes minutes. -/
def mutantUnknowns : Nat := 20

/-- Each mutant of the procedure that some normal form vector must catch, by
another normal form or another canonical key. -/
def labelMutants : List (String × Procedure) := [
  ("refinement that ignores roles", { roles := false }),
  ("another target-cell rule (the first largest cell)", { cell := largestCell })
]

/-- The mutant that must give the same normal form and canonical key on every
vector it runs on: pruning never changes the result. -/
def noAutPruning : String × Procedure := ("search without automorphism pruning", { autPrune := false })

end JinagaSpec
