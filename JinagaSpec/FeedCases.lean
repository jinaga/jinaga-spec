import JinagaSpec.Build
import JinagaSpec.Semantics
import JinagaSpec.DistinctLabelsCases
import JinagaSpec.Content

/-!
# Named cases for feeds

Each is a specification, the subscription's givens, and a graph a replicator
holds. `lake exe vectors` writes one feed vector per case (`vectors/feeds/`):
the feeds `buildFeeds` makes, the facts they deliver on the graph, and the
results, which a replica holding those facts and their predecessors reads
(`feeds_cover`), child specifications' included. `check-feeds` checks each. Several are where `jinaga.js`'s
`buildFeeds` misses a result (`docs/findings.md`).
-/
namespace JinagaSpec

open Build

structure FeedCase where
  name : String
  description : String
  source : String
  spec : Specification
  givens : List (Name × FactId)
  graph : Graph
  /-- The same read written in another order its scope allows (jinaga-spec#156):
  the vector gives whether the two have feeds of the same keys, cut at what each
  condition depends on (`dependentFeeds`) and cut as written (`buildFeeds`). -/
  reordered : Option Specification := none
  /-- The same read with its conditions written on other matches (jinaga-spec#156,
  option B): the vector gives whether the two have feeds of the same keys,
  placed and then cut at what each condition depends on (`placedFeeds`). -/
  moved : Option Specification := none
  /-- The same read written with a condition repeated, or not (jinaga-spec#156):
  the vector gives whether the two have feeds of the same keys in canonical
  order (`canonFeeds`, which orders, collapses, then orders again). -/
  rewritten : Option Specification := none

/-- The orders of a list. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (orders l).flatMap fun o => (List.range (o.length + 1)).map fun i => o.take i ++ a :: o.drop i

mutual
  /-- Each match's conditions, at every depth, in the reverse order. -/
  def reverseConditions : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (reverseEach cs).reverse :: reverseConditions rest

  def reverseEach : List Condition → List Condition
    | [] => []
    | .existential e ms :: cs => .existential e (reverseConditions ms) :: reverseEach cs
    | c :: cs => c :: reverseEach cs
end

mutual
  /-- The level `ms` with one nested existential level, at any depth below
  it, in another order. -/
  partial def innerVariants : List Match → List (List Match)
    | [] => []
    | .mk u cs :: rest => (condVariants cs).map (.mk u · :: rest) ++ (innerVariants rest).map (.mk u cs :: ·)

  partial def condVariants : List Condition → List (List Condition)
    | [] => []
    | c :: cs => (condVariant c).map (· :: cs) ++ (condVariants cs).map (c :: ·)

  partial def condVariant : Condition → List Condition
    | .existential e ms => (levelVariants ms).map (.existential e ·)
    | _ => []

  /-- The level `ms` in another order, or with one level nested in it in
  another order. -/
  partial def levelVariants (ms : List Match) : List (List Match) :=
    (orders ms).filter (· != ms) ++ innerVariants ms
end

mutual
  /-- The projection with one child specification's level, at any depth, in
  another order (or one level nested in it). -/
  partial def projectionVariants : Projection → List Projection
    | .composite cs => (componentVariants cs).map .composite
    | _ => []

  partial def componentVariants : List Component → List (List Component)
    | [] => []
    | c :: cs => (componentVariant c).map (· :: cs) ++ (componentVariants cs).map (c :: ·)

  partial def componentVariant : Component → List Component
    | .specification n ms p => (levelVariants ms).map (.specification n · p) ++ (projectionVariants p).map (.specification n ms ·)
    | _ => []
end

/-- Writings of `s` in another order (`Specification.Reorders`), at most
`n`: its top-level matches in each order, each with its conditions as
written and reversed; and, of the writings that reorder one level nested in
an existential condition or one level of a child specification, at any
depth, those that stay apart, up to half of `n`. A vector gives, for each,
whether it is apart, and whether its dependent feeds have the read's keys
(jinaga-spec#156, `dependentReadKeys_reorders`). -/
def Specification.reorderings (s : Specification) (n : Nat := 8) : List Specification :=
  let top := (((orders s.matchList).flatMap fun ms => [ms, reverseConditions ms]).filter (· != s.matchList)).eraseDups
    |>.map fun ms => { s with matchList := ms }
  let deep := ((innerVariants s.matchList).map (fun ms => { s with matchList := ms }) ++
      (projectionVariants s.projection).map fun p => { s with projection := p }).filter fun (t : Specification) => t.isApart
  let k := min deep.length (n / 2)
  top.take (n - k) ++ deep.take k

private def r (n t : Name) : Role := role n t

/-- An event, unless it has a delete that is not cancelled. `cancel` lists the
negative conditions on the delete. -/
private def eventSpec (cancel : List Condition) : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [r "tenant" "Tenant"] "t",
      notExists [unknown "d" "Delete" ([path [r "event" "Event"] "e"] ++ cancel)]],
     unknown "n" "Name" [path [r "event" "Event"] "e"]]
    (.composite [.fact "event" "e", .fact "name" "n"])

private def restored : Condition := notExists [unknown "x" "Restore" [path [r "delete" "Delete"] "d"]]
private def undone : Condition := notExists [unknown "u" "Undo" [path [r "delete" "Delete"] "d"]]

/-- A mutable property, the latest of its values: `label` of type `type`, of the
fact `owner`, with no `next` that replaces it. -/
private def latest (label type ownerRole ownerType owner : Name) : Match :=
  unknown label type [path [r ownerRole ownerType] owner,
    notExists [unknown "next" type [path [r "prior" type] label]]]

/-- Chapter 12's Entity List: a restaurant's servers, unless terminated and not
rehired, each with its current names and rates. -/
def serversSpec : Specification :=
  spec [("r", "Restaurant")]
    [unknown "s" "Server" [path [r "restaurant" "Restaurant"] "r",
      notExists [unknown "st" "Terminated" [path [r "server" "Server"] "s",
        notExists [unknown "sr" "Rehired" [path [r "terminated" "Terminated"] "st"]]]]]]
    (.composite [.fact "server" "s",
      .specification "names" [latest "sn" "Name" "server" "Server" "s"] (fact "sn"),
      .specification "rates" [latest "rt" "Rate" "server" "Server" "s"] (fact "rt")])

/-- An event's names, unless its delete stands: a delete stands unless restored,
a restore unless revoked, and a revoke unless unrevoked. Four levels of negative
condition, where an exclusion can be contested: a restore revoked twice, one
revocation undone. No feeds that page by bookmark withhold its names exactly
(`exact_deferral_impossible`, `Proofs/Contested.lean`). -/
def contested : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [r "tenant" "Tenant"] "t",
      notExists [unknown "d" "Delete" [path [r "event" "Event"] "e",
        notExists [unknown "x" "Restore" [path [r "delete" "Delete"] "d",
          notExists [unknown "v" "Revoke" [path [r "restore" "Restore"] "x",
            notExists [unknown "z" "Unrevoke" [path [r "revoke" "Revoke"] "v"]]]]]]]]],
     unknown "n" "Name" [path [r "event" "Event"] "e"]]
    (fact "n")

/-- `d`'s flag of type `Flag{i}`, a predecessor, unless unflagged by an
`Unflag{i}`, another predecessor. -/
private def predecessorFlag (i : Nat) : Condition :=
  notExists [unknown s!"f{i}" s!"Flag{i}" [path [] "d" [r s!"flag{i}" s!"Flag{i}"],
    notExists [unknown s!"u{i}" s!"Unflag{i}" [path [] s!"f{i}" [r "unflag" s!"Unflag{i}"]]]]]

/-- A group's document, reached as a predecessor, not deleted, and not
flagged by any of `n` flags, each with an unflag, all of them predecessors.
Only the deletion walks a successor edge: of the `2^(n+2) − 1` partial feeds
`buildFeeds` builds, it keeps one. -/
def predecessorOnlyRestorable (n : Nat) : Specification :=
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [] "g" [r "document" "Document"],
      notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]] ++
      (List.range n).map fun i => predecessorFlag (i + 1))]
    (fact "d")

/-- A predecessor flag on the document. -/
private def predecessorFlagged : Condition :=
  notExists [unknown "f" "Flag" [path [] "d" [r "flag" "Flag"]]]

/-- A group's document, reached as a predecessor, under the conditions `cs`,
then the matches `ms` and the projection `p`. -/
private def predecessorDocument (cs : List Condition) (ms : List Match) (p : Projection) : Specification :=
  spec [("g", "Group")] (unknown "d" "Document" (path [] "g" [r "document" "Document"] :: cs) :: ms) p

/-- A flagged document under group 2, and an unflagged one under group 4. -/
private def flaggedGraph : Graph :=
  [⟨0, "Flag", []⟩, ⟨1, "Document", [("flag", 0)]⟩, ⟨2, "Group", [("document", 1)]⟩,
   ⟨3, "Document", []⟩, ⟨4, "Group", [("document", 3)]⟩]

/-- A group's documents, each unless deleted, and the group's tags
(jinaga-spec#156, counterexample 1); `tagFirst` writes the tag first, which its
scope allows: each of the two names only the group. Cut as written, the
deletion's excluding feed holds the tag when it comes first, though the
condition does not depend on it. -/
def taggedDocuments (tagFirst : Bool) : Specification :=
  let d := unknown "d" "Document" [path [r "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]]
  let t := unknown "t" "Tag" [path [r "group" "Group"] "g"]
  spec [("g", "Group")] (if tagFirst then [t, d] else [d, t]) (.composite [.fact "document" "d", .fact "tag" "t"])

/-- A group's items unless assigned, and unless closed by a closure that no
review restores, itself unless retracted (jinaga-spec#156, from the review of
T7); `closedFirst` writes the closure's condition first. A restoration's
inner levels are cut from the excluding feed at the condition they restore,
`E`, not from the whole feed so far. -/
def restoredInCut (closedFirst : Bool) : Specification :=
  let x := notExists [unknown "x" "Assigned" [path [r "item" "Item"] "a"]]
  let y := notExists [unknown "y" "Closed" [path [r "item" "Item"] "a",
    notExists [unknown "z" "Review" [path [r "closed" "Closed"] "y",
      notExists [unknown "w" "Retracted" [path [r "review" "Review"] "z"]]]]]]
  spec [("g", "Group")] [unknown "a" "Item" ([path [r "group" "Group"] "g"] ++ if closedFirst then [y, x] else [x, y])]
    (fact "a")

/-- A group's documents, unless deleted or archived (jinaga-spec#156,
counterexample 2); `archivedFirst` writes the archive's condition first. Cut as
written, the second condition's excluding feed holds the first's filter. -/
def deletedOrArchived (archivedFirst : Bool) : Specification :=
  let x := notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]
  let y := notExists [unknown "y" "Archived" [path [r "document" "Document"] "d"]]
  spec [("g", "Group")] [unknown "d" "Document" ([path [r "group" "Group"] "g"] ++ if archivedFirst then [y, x] else [x, y])]
    (fact "d")

/-- A group's documents unless deleted, and each one's comments unless hidden;
`onComment` writes the deletion on the comment, which its scope allows. -/
def hiddenComments (onComment : Bool) : Specification :=
  let x := notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]
  let h := notExists [unknown "h" "Hidden" [path [r "comment" "Comment"] "c"]]
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [r "group" "Group"] "g"] ++ if onComment then [] else [x]),
     unknown "c" "Comment" ([path [r "document" "Document"] "d"] ++ if onComment then [x, h] else [h])]
    (fact "c")

/-- `taggedDocuments` with its types renamed so that the tag's sorts first:
`E1` the tag, `E2` the document, `E3` the deletion (jinaga-spec#156). -/
def taggedTyped (tagFirst : Bool) : Specification :=
  let d := unknown "d" "E2" [path [r "group" "Group"] "g",
    notExists [unknown "x" "E3" [path [r "e2" "E2"] "d"]]]
  let t := unknown "t" "E1" [path [r "group" "Group"] "g"]
  spec [("g", "Group")] (if tagFirst then [t, d] else [d, t]) (.composite [.fact "document" "d", .fact "tag" "t"])

/-- A group's documents twice, one unless deleted and one unless archived
(jinaga-spec#156); `swapped` writes the archived one first, under the first
one's names. The two matches have one type and the same path condition. -/
def deletedAndArchived (swapped : Bool) : Specification :=
  let doc (n x t : Name) := unknown n "Document" [path [r "group" "Group"] "g",
    notExists [unknown x t [path [r "document" "Document"] n]]]
  spec [("g", "Group")]
    (if swapped then [doc "d1" "y" "Archived", doc "d2" "x" "Deleted"] else [doc "d1" "x" "Deleted", doc "d2" "y" "Archived"])
    (.composite [.fact "first" "d1", .fact "second" "d2"])

/-- A group's two documents of one author, one unless deleted and one unless
archived (jinaga-spec#156): the join through the author written on the second
document, or written first and joined on the first (`onFirst`). -/
def sharedAuthor (onFirst : Bool) : Specification :=
  let doc (n x t : Name) (join : List Condition) := unknown n "Document" ([path [r "group" "Group"] "g"] ++ join ++
    [notExists [unknown x t [path [r "document" "Document"] n]]])
  let join (other : Name) := [path [r "author" "Author"] other [r "author" "Author"]]
  spec [("g", "Group")]
    (if onFirst then [doc "d2" "y" "Archived" [], doc "d1" "x" "Deleted" (join "d2")]
     else [doc "d1" "x" "Deleted" [], doc "d2" "y" "Archived" (join "d1")])
    (.composite [.fact "first" "d1", .fact "second" "d2"])

/-- A group's two documents, one unless deleted and one unless archived, both
unless linked (jinaga-spec#156): the link written on the second document, or
written first and the link on the first (`onFirst`). -/
def linkedDocuments (onFirst : Bool) : Specification :=
  let neg (x t on : Name) := notExists [unknown x t [path [r "document" "Document"] on]]
  let link := notExists [unknown "z" "Link" [path [r "from" "Document"] "d1", path [r "to" "Document"] "d2"]]
  let doc (n : Name) (conds : List Condition) := unknown n "Document" ([path [r "group" "Group"] "g"] ++ conds)
  spec [("g", "Group")]
    (if onFirst then [doc "d2" [neg "y" "Archived" "d2"], doc "d1" [neg "x" "Deleted" "d1", link]]
     else [doc "d1" [neg "x" "Deleted" "d1"], doc "d2" [neg "y" "Archived" "d2", link]])
    (.composite [.fact "first" "d1", .fact "second" "d2"])

/-- A group's documents unless deleted, the condition written `twice` or once
(jinaga-spec#156, from the review of the canonical order). -/
def repeatedNegative (twice : Bool) : Specification :=
  let deleted (x : Name) := notExists [unknown x "Deleted" [path [r "document" "Document"] "d"]]
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [r "group" "Group"] "g", deleted "x"] ++ if twice then [deleted "y"] else [])]
    (.fact "d")

/-- A group's documents unless deleted, with their extras, the deletion
written twice: on the document and on the extra (`together`: both on the
document). -/
def repeatedOnTwo (together : Bool) : Specification :=
  let deleted (x : Name) := notExists [unknown x "Deleted" [path [r "document" "Document"] "d"]]
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [r "group" "Group"] "g", deleted "x"] ++ if together then [deleted "y"] else []),
     unknown "e" "Extra" ([path [r "document" "Document"] "d"] ++ if together then [] else [deleted "y"])]
    (.composite [.fact "document" "d", .fact "extra" "e"])

/-- A group's documents `d` unless deleted, with their notes, and its
documents `f` unless archived or hidden: the deletion written twice, on the
document and on the note (`k = 0`), both on the document (`k = 1`), or once
(`k = 2`). -/
def countedTwice (k : Nat) : Specification :=
  let neg (x t : Name) (on : Name) := notExists [unknown x t [path [r "document" "Document"] on]]
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [r "group" "Group"] "g", neg "x" "Deleted" "d"] ++
       if k == 1 then [neg "y" "Deleted" "d"] else []),
     unknown "f" "Document" [path [r "group" "Group"] "g", neg "z" "Archived" "f", neg "w" "Hidden" "f"],
     unknown "e" "Note" ([path [r "document" "Document"] "d"] ++ if k == 0 then [neg "y" "Deleted" "d"] else [])]
    (.composite [.fact "document" "d", .fact "other" "f", .fact "note" "e"])

/-- `candidateTaken` with the mirror's condition written on the owner. -/
def candidateTakenMoved : Specification :=
  spec [("p1", "Tenant")]
    [unknown "a" "Account" [path [r "tenant" "Tenant"] "p1",
      notExists [unknown "y" "Freeze" [path [r "account" "Account"] "a"]]],
     unknown "y2" "Owner" [path [r "account" "Account"] "a",
      exists' [unknown "y" "Mirror" [path [r "account" "Account"] "a"]]]]
    (.composite [.fact "account" "a", .fact "owner" "y2"])

/-- `candidateTaken` with the Mirror condition's `y` named `w`: a label declared
again in another scope, renamed in one of them. -/
def candidateTakenRenamed : Specification :=
  spec [("p1", "Tenant")]
    [unknown "a" "Account" [path [r "tenant" "Tenant"] "p1",
      notExists [unknown "y" "Freeze" [path [r "account" "Account"] "a"]],
      exists' [unknown "w" "Mirror" [path [r "account" "Account"] "a"]]],
     unknown "y2" "Owner" [path [r "account" "Account"] "a"]]
    (.composite [.fact "account" "a", .fact "owner" "y2"])

private def taggedGraph : Graph :=
  [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
    ⟨3, "Deleted", [("document", 1)]⟩, ⟨4, "Tag", [("group", 0)]⟩]

private def archivedGraph : Graph :=
  [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩, ⟨3, "Document", [("group", 0)]⟩,
    ⟨4, "Deleted", [("document", 1)]⟩, ⟨5, "Archived", [("document", 2)]⟩]

/-- A group's authors with a profile, its boards' messages unless deleted,
and its hubs with a link of an author and a board (jinaga-spec#156): not
bridged. The author and the board are joined only through the link, a
positive condition written on the hub, written after the message, or before
it (`hubFirst`). -/
def linkedAuthorsAndBoards (hubFirst : Bool := false) : Specification :=
  let m := unknown "m" "Message" [path [r "board" "Board"] "b", notExists [unknown "d" "Deleted" [path [r "message" "Message"] "m"]]]
  let h := unknown "h" "Hub" [path [r "group" "Group"] "g",
    exists' [unknown "y" "Link" [path [r "author" "Author"] "a", path [r "board" "Board"] "b", path [r "hub" "Hub"] "h"]]]
  spec [("g", "Group")]
    ([unknown "a" "Author" [path [r "group" "Group"] "g", exists' [unknown "p" "Profile" [path [r "author" "Author"] "a"]]],
      unknown "b" "Board" [path [r "group" "Group"] "g"]] ++ if hubFirst then [h, m] else [m, h])
    (fact "m")

/-- A project's tasks, unless done, and unless the sprint is frozen, given a
plan for the project in the sprint (jinaga-spec#165, T12, T13): the read of
the vector `dependent-unestablished-writing`. -/
def unestablishedWriting : Specification :=
  spec [("p", "Project"), ("s", "Sprint")]
    [unknown "l" "Plan" [path [r "project" "Project"] "p", path [r "sprint" "Sprint"] "s"],
     unknown "t" "Task" [path [r "project" "Project"] "p",
       notExists [unknown "f" "Freeze" [path [r "sprint" "Sprint"] "s"]],
       notExists [unknown "d" "Done" [path [r "task" "Task"] "t"]]]]
    (fact "t")

/-- Team alerts (T14 example 2): an organization's projects, the user's
teams, the team's assignment to the project, and the team's alerts, unless
resolved for the project, unless retracted. The resolution names the project
and the alert, both unknowns, and is on its earliest binder already. -/
def teamAlerts : Specification :=
  spec [("o", "Organization"), ("u", "User")]
    [unknown "p" "Project" [path [r "organization" "Organization"] "o"],
     unknown "t" "Team" [path [r "lead" "User"] "u"],
     unknown "z" "Assignment" [path [r "team" "Team"] "t", path [r "project" "Project"] "p"],
     unknown "m" "Alert" [path [r "team" "Team"] "t",
       notExists [unknown "d" "Resolution" [path [r "alert" "Alert"] "m", path [r "project" "Project"] "p"]],
       notExists [unknown "c" "Retraction" [path [r "alert" "Alert"] "m"]]]]
    (fact "m")
/-- A queue and a message, unless the message is acknowledged for the queue,
with a kid of the message, unless blocked (jinaga-spec#165 T16). The block's
excluding feed keeps the acknowledgement's state, a filter that names the
queue. -/
def ackedKids : Specification :=
  spec [("g", "Group")]
    [unknown "q" "Queue" [path [r "group" "Group"] "g"],
     unknown "m" "Message" [path [r "group" "Group"] "g",
       notExists [unknown "a" "Ack" [path [r "message" "Message"] "m", path [r "queue" "Queue"] "q"]],
       exists' [unknown "k" "Kid" [path [r "message" "Message"] "m",
         notExists [unknown "b" "Block" [path [r "kid" "Kid"] "k"]]]]]]
    (.composite [.fact "queue" "q", .fact "message" "m"])

/-- A queue and a message, unless the message has a note not retracted for
the queue, a retraction counting unless undone (jinaga-spec#165 T16): the
note's level names only the message, and the retraction inside it names the
queue. -/
def retractedNotes : Specification :=
  spec [("g", "Group")]
    [unknown "q" "Queue" [path [r "group" "Group"] "g"],
     unknown "m" "Message" [path [r "group" "Group"] "g",
       notExists [unknown "n" "Note" [path [r "message" "Message"] "m",
         notExists [unknown "x" "Retract" [path [r "note" "Note"] "n", path [r "queue" "Queue"] "q",
           notExists [unknown "y" "Undo" [path [r "retract" "Retract"] "x"]]]]]]]]
    (.composite [.fact "queue" "q", .fact "message" "m"])

/-- The feed cases on which production sends facts a revoked or excluded row
should withhold, and which `Withholds` as stated approves (jinaga-spec#165,
T18, from the re-review). Cut G sends them too, and each read is refused
since T18b: the first writes a grant after what it grants
(`Specification.isGrantsBefore`), the second writes it as a positive
condition on its host (`Specification.isGrantsOutside`). A vector marks them
(`withholdLeak`), so that a `withholds` of `true` there is not read as
passing the requirement. `withhold-frozen-group` and
`withhold-closed-group-item` left the list when placement named the gate in
the later matches. -/
def withholdLeaks : List String :=
  ["withhold-product-deleted-document", "withhold-revoked-grant-on-the-match", "withhold-revoked-grant-beside-a-nested-host"]

def feedCases : List FeedCase := [
  { name := "hidden-comment-in-a-folder"
    description := "A group's folders, their documents, and each document's comments unless hidden (jinaga-spec#156). The comment names only its document, and the document its folder: cut at what the hiding depends on, its excluding feed holds the folder too, through the document. A cut that keeps only the matches the comment names leaves the document's folder unbound, a feed no writing of the read has."
    source := "jinaga/jinaga-spec#156"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g"],
       unknown "b" "Document" [path [r "folder" "Folder"] "a"],
       unknown "m" "Comment" [path [r "document" "Document"] "b",
         notExists [unknown "h" "Hidden" [path [r "comment" "Comment"] "m"]]]]
      (fact "m")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Document", [("folder", 1)]⟩,
      ⟨3, "Comment", [("document", 2)]⟩, ⟨4, "Hidden", [("comment", 3)]⟩, ⟨5, "Comment", [("document", 2)]⟩] },
  { name := "hidden-comment-on-a-deleted-document"
    description := "A group's documents unless deleted, and each one's comments unless hidden (jinaga-spec#156). The hiding depends on the comment, and the comment on its document: cut there, the hiding's excluding feed holds the document filtered by its deletion, {d !x, c, h}. Without the document's filter, it would send a new client the comments of a deleted document, which the read withholds: their hidings. The deletion may be written on the comment too (`moved`): cut there, the hiding's feed would hold {d, c !x, h}, so option B places it first, on the last match it names, the document (`placedFeeds`), and the two writings have feeds of the same keys."
    source := "jinaga/jinaga-spec#156"
    spec := hiddenComments false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Deleted", [("document", 1)]⟩,
      ⟨3, "Comment", [("document", 1)]⟩, ⟨4, "Hidden", [("comment", 3)]⟩, ⟨5, "Document", [("group", 0)]⟩,
      ⟨6, "Comment", [("document", 5)]⟩, ⟨7, "Hidden", [("comment", 6)]⟩]
    moved := some (hiddenComments true) },
  { name := "needed-sibling-in-a-unit"
    description := "A group's folders that have a document, unhidden, in a section, unarchived, of the folder (jinaga-spec#156). The hiding is written on the document, and the document names the section, so every writing walks the archive before the hiding: cut at what the hiding depends on, its excluding feed holds the section filtered by its archive, {a, c !z, b, y}. A cut that keeps only the states of the matches that enclose the document's makes {a, c, b, y}, a feed no writing of the read has."
    source := "jinaga/jinaga-spec#156"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
        exists' [unknown "c" "Section" [path [r "folder" "Folder"] "a",
                   notExists [unknown "z" "Archived" [path [r "section" "Section"] "c"]]],
                 unknown "b" "Document" [path [r "section" "Section"] "c",
                   notExists [unknown "y" "Hidden" [path [r "document" "Document"] "b"]]]]]]
      (fact "a")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Section", [("folder", 1)]⟩,
      ⟨3, "Archived", [("section", 2)]⟩, ⟨4, "Document", [("section", 2)]⟩, ⟨5, "Hidden", [("document", 4)]⟩,
      ⟨6, "Section", [("folder", 1)]⟩, ⟨7, "Document", [("section", 6)]⟩, ⟨8, "Hidden", [("document", 7)]⟩] },
  { name := "dependent-positional-deferral"
    description := "A group's folders, each folder's documents unless the folder is archived, and the folder's tags unless removed (jinaga-spec#165, T10). The archive is written on the document but names only the folder. The tag needs the folder, not the document. Cut at what the removal depends on, its excluding feed holds {a, t, x}: it binds the tag, a match after the document, at a folder that is archived, uncancelled. So the positional deferral `feeds_defer` proves of `buildFeeds` (each feed that binds a match after the document passes the document's negative conditions) fails of `dependentFeeds`; what `dependentFeeds_defer` proves holds, since the tag does not need the document."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g"],
       unknown "d" "Document" [path [r "folder" "Folder"] "a",
         notExists [unknown "z" "Archived" [path [r "folder" "Folder"] "a"]]],
       unknown "t" "Tag" [path [r "folder" "Folder"] "a",
         notExists [unknown "x" "Removed" [path [r "tag" "Tag"] "t"]]]]
      (.composite [.fact "document" "d", .fact "tag" "t"])
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Archived", [("folder", 1)]⟩,
      ⟨3, "Document", [("folder", 1)]⟩, ⟨4, "Tag", [("folder", 1)]⟩, ⟨5, "Removed", [("tag", 4)]⟩] },
  { name := "dependent-positional-deferral-bound"
    description := "A group's folders, each folder's documents unless archived, and the folder's tags unless removed (jinaga-spec#165, T10). Unlike `dependent-positional-deferral`, the archive names the document it is written on, so the read is forked (`isForked`). The tag does not need the document, so the dependent excluding feed at the removal holds {a, t, x} and does not bind `d`. With only the givens bound, every tuple leaves `d` unbound and passes the archive vacuously (`dependentFeeds_defer_tier`). Bound to the archived document as well, the environment makes that feed's tuple fail the archive: the positional statement needs the environment to bind only the givens."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g"],
       unknown "d" "Document" [path [r "folder" "Folder"] "a",
         notExists [unknown "z" "Archived" [path [r "document" "Document"] "d"]]],
       unknown "t" "Tag" [path [r "folder" "Folder"] "a",
         notExists [unknown "x" "Removed" [path [r "tag" "Tag"] "t"]]]]
      (.composite [.fact "document" "d", .fact "tag" "t"])
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Document", [("folder", 1)]⟩,
      ⟨3, "Archived", [("document", 2)]⟩, ⟨4, "Tag", [("folder", 1)]⟩, ⟨5, "Removed", [("tag", 4)]⟩] },
  { name := "dependent-positional-deferral-hosted"
    description := "A group's folders unless archived, and the group's tags unless removed (jinaga-spec#165, T10). Each condition's first match joins the match it is written on, so the read is hosted (`isHostedDeep`), but the tag joins only the given, so it is in no tier (`isForked` is false). The tag does not need the folder, so the dependent excluding feed at the removal holds {g, b, x} and does not bind `a`. With only the givens bound, every tuple of a feed that binds the tag and not the folder leaves `a` unbound and passes the archive vacuously: the positional deferral holds (`dependentFeeds_defer_hosted`)."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "z" "Archived" [path [r "folder" "Folder"] "a"]]],
       unknown "b" "Tag" [path [r "group" "Group"] "g",
         notExists [unknown "x" "Removed" [path [r "tag" "Tag"] "b"]]]]
      (.composite [.fact "folder" "a", .fact "tag" "b"])
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Archived", [("folder", 1)]⟩,
      ⟨3, "Tag", [("group", 0)]⟩, ⟨4, "Removed", [("tag", 3)]⟩] },
  { name := "own-defer-through-a-sibling-condition"
    description := "A group's documents unless removed, and unless linked to a folder of the group; the folders unless the group is frozen (jinaga-spec#165, T17). The freeze is written on the folder but names only the group, so the read is not hosted. The document needs the folder only through its link condition. Cut at what the removal's own paths need, its excluding feed holds {d, x}: it binds the document, which needs the folder, while the group is frozen, uncancelled, and binds no folder. So the dependency form `dependentFeeds_defer` proves of the dependent cut, whose excluding feed holds {a !z, d, x}, fails of `ownFeeds`; what `ownFeeds_defer` proves holds only because the feed binds no label of the folder. That is a loss, not a technicality: the own cut sends the document and its removal while every folder is excluded, and the dependent cut withholds them. `own-defer-hosted-deleted-folder` shows the same on a hosted read. Withholding the details of an excluded entity is a requirement (the maintainer's decision), so the own cut is not fit to switch. Placed, the freeze goes onto a gate that the folder and the document join (T18), so on this graph the read reaches neither, and each cut of the read as written sends the folder: the dependent cut with the freeze, [1, 2], the own cut with the document and its removal too, [1, 2, 3, 4]. Production, cut G of the placed form as the dependent cut before it, sends the group and its freeze, [0, 2]."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "z" "Frozen" [path [r "group" "Group"] "g"]]],
       unknown "d" "Document" [path [r "group" "Group"] "g",
         notExists [unknown "k" "Link" [path [r "document" "Document"] "d", path [r "folder" "Folder"] "a"]],
         notExists [unknown "x" "Removed" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Frozen", [("group", 0)]⟩,
      ⟨3, "Document", [("group", 0)]⟩, ⟨4, "Removed", [("document", 3)]⟩] },
  { name := "own-defer-hosted-deleted-folder"
    description := "A group's folders unless deleted, and its documents unless removed and unless linked to such a folder (jinaga-spec#165, T17, from the review). The deletion names the folder, so the read is hosted (`isHostedDeep`). The only folder is deleted, so the read has no result. The document needs the folder only through its link condition. Cut at what each condition depends on, the removal's excluding feed holds {a !z, d, x} and the feeds deliver only the folder and its deletion. Cut at what the removal's own paths need, its excluding feed holds {d, x} and binds no folder, so the own feeds also deliver the document and its removal: the facts of a document for an excluded folder. Every form of deferral proved holds of the own feeds here, even the dependency form, vacuously: no tuple of {d, x} binds `a`, so the folder's deletion cannot be evaluated against it. When a match needs another only through a negative condition, the own cut sends its facts for an excluded match, hosted or not, where the dependent cut withholds them: the same mechanism that joins team alerts (`own-paths-team-alerts`). The maintainer decided that withholding the details of an excluded entity is a requirement: it controls information distribution, keeps a purge under jinaga-spec#20's guard invisible, and limits the load on replicas. So the own cut stays a candidate, not fit to switch."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "z" "Deleted" [path [r "folder" "Folder"] "a"]]],
       unknown "d" "Document" [path [r "group" "Group"] "g",
         notExists [unknown "k" "Link" [path [r "document" "Document"] "d", path [r "folder" "Folder"] "a"]],
         notExists [unknown "x" "Removed" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Deleted", [("folder", 1)]⟩,
      ⟨3, "Document", [("group", 0), ("folder", 1)]⟩, ⟨4, "Removed", [("document", 3)]⟩] },
  { name := "withhold-project-without-membership"
    description := "A company's projects that the user is a member of, and their documents (jinaga-spec#165, T18). Access is granted by a positive condition. Joined into the project's level, the membership is a match every context of the project binds, so a project with no membership is reached by no context, and neither are its documents: the read reaches only the project with a membership, its membership and its document. Every cut withholds the other project and its document."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c",
         exists' [unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u"]]],
       unknown "d" "Document" [path [r "project" "Project"] "p"]]
      (fact "d")
    givens := [("c", 0), ("u", 1)]
    graph := [⟨0, "Company", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("company", 0)]⟩, ⟨3, "Document", [("project", 2)]⟩,
      ⟨4, "Project", [("company", 0)]⟩, ⟨5, "Membership", [("project", 4), ("user", 1)]⟩,
      ⟨6, "Document", [("project", 4)]⟩] },
  { name := "withhold-child-names-no-parent-match"
    description := "A group's folders unless deleted, each with the group's tags as a child specification that names no label of the folder (jinaga-spec#165, T18). A child's results are read per row of the enclosing specification, so its contexts hold the enclosing level whole, guarded by its negative conditions: with the only folder deleted, the tag is reached through no row and is withheld. The child's feeds go on from a filtered or restored feed of the folder, so every cut withholds it; the folder and its deletion are reached and delivered."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "z" "Deleted" [path [r "folder" "Folder"] "a"]]]]
      (.composite [.fact "folder" "a",
        .specification "tags" [unknown "t" "Tag" [path [r "group" "Group"] "g"]] (fact "t")])
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Deleted", [("folder", 1)]⟩,
      ⟨3, "Tag", [("group", 0)]⟩] },
  { name := "withhold-condition-on-the-later-match"
    description := "A group's documents, written with a condition that names only the document's folder: unless the folder is deleted (jinaga-spec#165, T18, from the review). The condition excludes the folder, and with it its documents, wherever it is written: `moved` writes it on the folder. Withholding is stated on the placed form, which places the condition on the folder, so the read reaches the folder and its deletion and not the document, in both writings. Cut from the read as written, every cut sends the document; cut from the placed form, as production cuts, none does. Of the form as written, the document is reached through the witness context of its own condition."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g"],
       unknown "d" "Doc" [path [r "folder" "Folder"] "a",
         notExists [unknown "x" "Deleted" [path [r "folder" "Folder"] "a"]]]]
      (fact "d")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Deleted", [("folder", 1)]⟩,
      ⟨3, "Doc", [("folder", 1)]⟩]
    moved := some <| spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "x" "Deleted" [path [r "folder" "Folder"] "a"]]],
       unknown "d" "Doc" [path [r "folder" "Folder"] "a"]]
      (fact "d") },
  { name := "withhold-product-revoked-membership"
    description := "A company's projects, their documents, and the user's memberships of them unless revoked (jinaga-spec#165, T18, from the review). The document does not need the membership, but a row of the read binds both, so the read reaches a document only through a row whose membership is not revoked: with the only membership revoked, the document is withheld, and the project, the membership and its revocation are reached. Cut at what the revocation depends on, its excluding feed holds the project and the membership only, so the dependent cut withholds the document. Cut as written, the excluding feed holds the matches before the membership, the document among them, and sends it; so does jinaga.js's cut."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c"],
       unknown "d" "Document" [path [r "project" "Project"] "p"],
       unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]]]
      (fact "d")
    givens := [("c", 0), ("u", 1)]
    graph := [⟨0, "Company", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("company", 0)]⟩,
      ⟨3, "Membership", [("project", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("membership", 3)]⟩,
      ⟨5, "Document", [("project", 2)]⟩] },
  { name := "withhold-deleted-again"
    description := "A folder's documents unless deleted, a deletion undone by a restore, and each one's comments (jinaga-spec#165, T18, from the review). The document is deleted, restored, and deleted again: the second deletion has no restore, so the read excludes the document and has no result. `Passes` is one level deep: the condition passes when some witness has a canceller, and the first deletion has one, so the read's contexts reach the comment, and every cut sends it. A known gap of the requirement as stated (the maintainer's decision): feed filters that nest a negative inside a negative are a later stage of their own. Purges are unaffected, as jinaga-spec#20 forbids existential conditions in purge conditions."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("f", "Folder")]
      [unknown "a" "Doc" [path [r "folder" "Folder"] "f",
         notExists [unknown "d" "Delete" [path [r "doc" "Doc"] "a",
           notExists [unknown "x" "Restore" [path [r "delete" "Delete"] "d"]]]]],
       unknown "c" "Comment" [path [r "doc" "Doc"] "a"]]
      (fact "c")
    givens := [("f", 0)]
    graph := [⟨0, "Folder", []⟩, ⟨1, "Doc", [("folder", 0)]⟩, ⟨2, "Delete", [("doc", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Delete", [("doc", 1)]⟩, ⟨5, "Comment", [("doc", 1)]⟩] },
  { name := "withhold-purge-sibling-condition"
    description := "A store's orders unless cancelled and unless held (jinaga-spec#165, T18, from the review). The order is both, so the read has no result. A purge on the cancellation, under jinaga-spec#20, removes the order's descendants but its trigger, the cancellation: the hold among them. The requirement as stated reaches the hold through the witness context of its own condition, which the cancellation does not guard: the dependent cut, cut at what the hold depends on, sends it, and the written cut, whose excluding feed holds the order filtered by its cancellation, does not. The maintainer decided that a root's purge condition guards the root's other conditions, so that a hold is sent only for an order not cancelled and the trigger always: the next stage (T19) brings jinaga-spec#20's purge definitions in."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("s", "Store")]
      [unknown "o" "Order" [path [r "store" "Store"] "s",
         notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]],
         notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]]]]
      (fact "o")
    givens := [("s", 0)]
    graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
      ⟨3, "Hold", [("order", 1)]⟩] },
  { name := "withhold-product-deleted-document"
    description := "Known leak, refused (jinaga-spec#165, T18, from the re-review; T18b). `withhold-product-revoked-membership` with a deletion on the document: a company's projects, their documents unless deleted, and the user's memberships of them unless revoked. The membership is revoked and the document deleted, so the read has no result. A row of the read guards the document by the revocation, but the deletion's witness context binds the project and the document only, guarded by nothing the document needs, so the statement reaches the document and its deletion and approves sending them. Production's feed for the deletion, {p, d, y}, sends the project, the document and its deletion, [2, 5, 6], whether the membership is revoked, as here, or absent. Edge 2's guarantee holds only while the partner match, the document, has no negative condition of its own. Cut G sends the same: the membership is a grant of the document written after it, which the walk has not reached, so the read is refused (`isGrantsBefore`, T18b). `moved` writes the membership first."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c"],
       unknown "d" "Document" [path [r "project" "Project"] "p",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]],
       unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]]]
      (fact "d")
    givens := [("c", 0), ("u", 1)]
    graph := [⟨0, "Company", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("company", 0)]⟩,
      ⟨3, "Membership", [("project", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("membership", 3)]⟩,
      ⟨5, "Document", [("project", 2)]⟩, ⟨6, "Deleted", [("document", 5)]⟩]
    moved := some <| spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c"],
       unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]],
       unknown "d" "Document" [path [r "project" "Project"] "p",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]]]
      (fact "d") },
  { name := "withhold-frozen-group"
    description := "A group's folders unless the group is frozen, and its documents unless removed (jinaga-spec#165, T18, from the re-review). The group is frozen, so the read has no result. Placement lifts the freeze, which names only the given, onto a gate, and names the gate in the later matches: the folder and the document join the gate, so the freeze guards both, and the statement reaches neither. Production sends the group and its freeze, [0, 2]. Before the gate was named in the later matches, the document still joined the given, the removal's witness context, {d, x}, was guarded by nothing, and production's feed for the removal sent the document and its removal, [3, 4]: a leak, fixed in T18."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "a" "Folder" [path [r "group" "Group"] "g",
         notExists [unknown "z" "Frozen" [path [r "group" "Group"] "g"]]],
       unknown "d" "Document" [path [r "group" "Group"] "g",
         notExists [unknown "x" "Removed" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Folder", [("group", 0)]⟩, ⟨2, "Frozen", [("group", 0)]⟩,
      ⟨3, "Document", [("group", 0)]⟩, ⟨4, "Removed", [("document", 3)]⟩] },
  { name := "withhold-closed-group-item"
    description := "A group's items unless removed, given the group unless closed: `given g [!E Closed(g)]`, reduced as `reduceGivenConditions` reduced it before T18, with the item still joining `g` (jinaga-spec#165, T18, from the re-review). The group is closed, so the read has no result. Placement lifts the closure, which names only the given, onto a gate and names the gate in the later matches, so the item joins it and the closure guards the item: production sends the group and its closure, [0, 1]. Before, the removal's witness context, {i, x}, was guarded by nothing and production sent the item and its removal, [2, 3]: a leak, fixed in T18, where `reduceGivenConditions` too came to name its gate in the matches."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group")]
      [unknown "given" "Group" [path [] "g",
         notExists [unknown "z" "Closed" [path [r "group" "Group"] "g"]]],
       unknown "i" "Item" [path [r "group" "Group"] "g",
         notExists [unknown "x" "Removed" [path [r "item" "Item"] "i"]]]]
      (fact "i")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Closed", [("group", 0)]⟩,
      ⟨2, "Item", [("group", 0)]⟩, ⟨3, "Removed", [("item", 2)]⟩] },
  { name := "withhold-revoked-grant-on-the-match"
    description := "Known leak, refused (jinaga-spec#165, T18, from the re-review; T18b). A project's documents that the user has access to, unless the access is revoked, and unless deleted. The only access is revoked, so the read has no result. The deletion's witness context binds the document and its access, guarded by nothing it needs, not by the revocation, which is a condition of the access inside the positive condition. So the statement reaches the document, the access and the deletion, and production's feed for the deletion, {d, a, x}, sends them, [2, 3, 5]: a document's facts to a user whose grant is revoked. Cut G sends the same, and the read is refused: the access is a grant written as a positive condition on its host (`isGrantsOutside`, T18b)."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project"), ("u", "User")]
      [unknown "d" "Document" [path [r "project" "Project"] "p",
         exists' [unknown "a" "Access" [path [r "document" "Document"] "d", path [r "user" "User"] "u",
           notExists [unknown "q" "Revoked" [path [r "access" "Access"] "a"]]]],
         notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("p", 0), ("u", 1)]
    graph := [⟨0, "Project", []⟩, ⟨1, "User", []⟩, ⟨2, "Document", [("project", 0)]⟩,
      ⟨3, "Access", [("document", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("access", 3)]⟩,
      ⟨5, "Deleted", [("document", 2)]⟩] },
  { name := "withhold-revoked-grant-beside-a-nested-host"
    description := "Known leak, refused (jinaga-spec#165, T18b, from the review of #186). `withhold-revoked-grant-on-the-match` with the deletion on a holder of the document inside a positive condition, a nested host, written after the access. The only access is revoked, so the read has no result. The holder's deletion is walked as a condition of the document's unit, and its excluding feed holds the access without its revocation, so cut G sends the document, the access, its revocation, the holder and its deletion, [2, 3, 4, 5, 6], to a user whose grant is revoked. The read permits them, as it permits the original's. The document has no negative condition of its own, so a check that asked only of the unit's own match missed it; the read is refused: the access is a grant written as a positive condition beside a negative condition outside it (`isGrantsOutside`)."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project"), ("u", "User")]
      [unknown "d" "Document" [path [r "project" "Project"] "p",
         exists' [unknown "a" "Access" [path [r "document" "Document"] "d", path [r "user" "User"] "u",
           notExists [unknown "q" "Revoked" [path [r "access" "Access"] "a"]]]],
         exists' [unknown "h" "Holder" [path [r "document" "Document"] "d",
           notExists [unknown "x" "Deleted" [path [r "holder" "Holder"] "h"]]]]]]
      (fact "d")
    givens := [("p", 0), ("u", 1)]
    graph := [⟨0, "Project", []⟩, ⟨1, "User", []⟩, ⟨2, "Document", [("project", 0)]⟩,
      ⟨3, "Access", [("document", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("access", 3)]⟩,
      ⟨5, "Holder", [("document", 2)]⟩, ⟨6, "Deleted", [("holder", 5)]⟩] },
  { name := "grant-through-a-child-gate"
    description := "A group's teams, and in each, its documents unless deleted, given a note and a membership of the user's on the team (jinaga-spec#165, T18b, from the review of #186). The child specification binds the user through a chain of gates, `x = u` and `y = x`, and the membership names `y`. There is a note and no membership. The membership joins the user through the chain, which the document does not reach, so it is a grant of the document, as it is when it names `u` itself: the gates are read from every level (`Specification.grantCtx`). Cut G carries it in the deletion's excluding feed and sends only the team, [2]. Reading gates from the top level alone missed the grant: the feed carried the note and the gate but not the membership, and sent the document and its deletion, [1, 2, 3, 4, 6], to a client with no membership."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("g", "Group"), ("u", "User")] [unknown "t" "Team" [path [r "group" "Group"] "g"]]
      (.composite [.fact "t" "t", .specification "docs"
        [unknown "x" "User" [path [] "u"], unknown "y" "User" [path [] "x"],
         unknown "n" "Note" [path [r "user" "User"] "u", path [r "team" "Team"] "t"],
         unknown "m" "Member" [path [r "user" "User"] "y", path [r "team" "Team"] "t"],
         unknown "d" "Document" [path [r "team" "Team"] "t",
           notExists [unknown "del" "Deleted" [path [r "document" "Document"] "d"]]]] (fact "d")])
    givens := [("g", 0), ("u", 1)]
    graph := [⟨0, "Group", []⟩, ⟨1, "User", []⟩, ⟨2, "Team", [("group", 0)]⟩,
      ⟨3, "Document", [("team", 2)]⟩, ⟨4, "Deleted", [("document", 3)]⟩, ⟨6, "Note", [("user", 1), ("team", 2)]⟩] },
  { name := "grant-revoked-exemption"
    description := "A project's documents, given the user's membership in the project, unless the project is frozen and the document has no exemption from the freeze that is not revoked (jinaga-spec#165, T18c, `rand5.17` of probe C, minimized). The membership joins the user, which the document does not reach: a grant of the document. Document 3's only exemption is revoked, so the freeze hides it; document 7's exemption stands. The exemption's restoring feed holds the membership, the document, the freeze and the exemption, filtered by the revocation. The revocation is a guard of the context that permits the exemption, so its witness is evaluated in a context that binds the membership, the document, the freeze and the exemption with no guard: a plain context of what the read permits (`Specification.permittedContextsBy`). Before T18c the check took the plain contexts of the read as written, which hold no grant, and failed here, though P holds. The comment on document 7, 9, is read by nothing."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project"), ("u", "User")]
      [unknown "m" "Member" [path [r "project" "Project"] "p", path [r "user" "User"] "u"],
       unknown "d" "Document" [path [r "project" "Project"] "p",
         notExists [unknown "f" "Freeze" [path [r "project" "Project"] "p",
           notExists [unknown "x" "Exemption" [path [r "document" "Document"] "d",
             notExists [unknown "v" "Revocation" [path [r "exemption" "Exemption"] "x"]]]]]]]]
      (fact "d")
    givens := [("p", 0), ("u", 1)]
    graph := [⟨0, "Project", []⟩, ⟨1, "User", []⟩, ⟨2, "Member", [("project", 0), ("user", 1)]⟩,
      ⟨3, "Document", [("project", 0)]⟩, ⟨4, "Freeze", [("project", 0)]⟩, ⟨5, "Exemption", [("document", 3)]⟩,
      ⟨6, "Revocation", [("exemption", 5)]⟩, ⟨7, "Document", [("project", 0)]⟩, ⟨8, "Exemption", [("document", 7)]⟩,
      ⟨9, "Comment", [("document", 7)]⟩] },
  { name := "grant-sprint-board"
    description := "A project's tasks unless done, while the sprint is not frozen, given a plan for the project in the sprint (jinaga-spec#165, T18, cut G). There is no plan, so the read has no result. The plan joins the sprint, which the task does not reach, so it is a grant of the task, and the freeze's gate joins the sprint too. The dependent cut sends the task and its completion, with the sprint's freeze, [1, 2, 3, 4], to a client with no plan; cut G carries the plan in the completion's excluding feed and sends only the sprint and its freeze, [1, 4]: a grant travels with what it grants. The freeze is a condition on a given the client names; the plan needs its gate, so it is no grant of it, and the read permits it."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project"), ("s", "Sprint")]
      [unknown "l" "Plan" [path [r "project" "Project"] "p", path [r "sprint" "Sprint"] "s"],
       unknown "t" "Task" [path [r "project" "Project"] "p",
         notExists [unknown "f" "Freeze" [path [r "sprint" "Sprint"] "s"]],
         notExists [unknown "d" "Done" [path [r "task" "Task"] "t"]]]]
      (fact "t")
    givens := [("p", 0), ("s", 1)]
    graph := [⟨0, "Project", []⟩, ⟨1, "Sprint", []⟩, ⟨2, "Task", [("project", 0)]⟩,
      ⟨3, "Done", [("task", 2)]⟩, ⟨4, "Freeze", [("sprint", 1)]⟩] },
  { name := "grant-catalog"
    description := "A store's products unless discontinued, while the customer is verified, given the customer's membership in the store (jinaga-spec#165, T18, cut G). There is no membership, so the read has no result. The membership joins the customer, which the product does not reach: a grant of the product. The dependent cut sends the product and its discontinuation; cut G sends neither."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("s", "Store"), ("c", "Customer")]
      [unknown "l" "Membership" [path [r "store" "Store"] "s", path [r "customer" "Customer"] "c"],
       unknown "t" "Product" [path [r "store" "Store"] "s",
         exists' [unknown "v" "Verification" [path [r "customer" "Customer"] "c"]],
         notExists [unknown "x" "Discontinued" [path [r "product" "Product"] "t"]]]]
      (fact "t")
    givens := [("s", 0), ("c", 1)]
    graph := [⟨0, "Store", []⟩, ⟨1, "Customer", []⟩, ⟨2, "Product", [("store", 0)]⟩,
      ⟨3, "Discontinued", [("product", 2)]⟩, ⟨4, "Verification", [("customer", 1)]⟩] },
  { name := "grant-pure-product-membership-first"
    description := "An organization's documents in a project unless deleted, with the user's memberships in the organization unless revoked, the membership written first (jinaga-spec#165, T18, cut G). Nothing joins the two but the givens: each joins a given the other does not (the user, the project), so the one written first, the membership, is the grant of the document. There is no membership, so the read has no result; the dependent cut sends the document and its deletion, [3, 4], and cut G sends neither."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("o", "Organization"), ("p", "Project"), ("u", "User")]
      [unknown "m" "Membership" [path [r "user" "User"] "u", path [r "organization" "Organization"] "o",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]],
       unknown "d" "Document" [path [r "project" "Project"] "p", path [r "organization" "Organization"] "o",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("o", 0), ("p", 1), ("u", 2)]
    graph := [⟨0, "Organization", []⟩, ⟨1, "Project", []⟩, ⟨2, "User", []⟩,
      ⟨3, "Document", [("project", 1), ("organization", 0)]⟩, ⟨4, "Deleted", [("document", 3)]⟩] },
  { name := "grant-pure-product-document-first"
    description := "The same read with the document written first (jinaga-spec#165, T18, cut G). The one written first is the grant: the document is the membership's grant, and the membership is not the document's. So the deletion is permitted with no membership, and both cuts send the document and its deletion, [3, 4]. The written order is the one place grants read it: write the grant first."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("o", "Organization"), ("p", "Project"), ("u", "User")]
      [unknown "d" "Document" [path [r "project" "Project"] "p", path [r "organization" "Organization"] "o",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]],
       unknown "m" "Membership" [path [r "user" "User"] "u", path [r "organization" "Organization"] "o",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]]]
      (fact "d")
    givens := [("o", 0), ("p", 1), ("u", 2)]
    graph := [⟨0, "Organization", []⟩, ⟨1, "Project", []⟩, ⟨2, "User", []⟩,
      ⟨3, "Document", [("project", 1), ("organization", 0)]⟩, ⟨4, "Deleted", [("document", 3)]⟩] },
  { name := "grant-reinstated-membership"
    description := "A company's projects, the user's memberships of them unless revoked, a revocation being cancelled by a reinstatement, and the projects' documents unless deleted (jinaga-spec#165, T18b, cut G). The membership was revoked and reinstated, so it stands; the document is deleted, so the read has no result. A replica that held the project, the membership and the document before the deletion shows the document until it holds the deletion. Cut G as screened in T18 carried the grant filtered by its revocation's level, so it withheld the deletion from that replica, which never converged; cut G carries the grant in the state the walk has it in, so the restored feed {p, m, x, z, d, y} sends the deletion, [2, 3, 4, 5, 6, 7]."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c"],
       unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m",
           notExists [unknown "z" "Reinstated" [path [r "revoked" "Revoked"] "x"]]]]],
       unknown "d" "Document" [path [r "project" "Project"] "p",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]]]
      (fact "d")
    givens := [("c", 0), ("u", 1)]
    graph := [⟨0, "Company", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("company", 0)]⟩,
      ⟨3, "Membership", [("project", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("membership", 3)]⟩,
      ⟨5, "Reinstated", [("revoked", 4)]⟩, ⟨6, "Document", [("project", 2)]⟩, ⟨7, "Deleted", [("document", 6)]⟩] },
  { name := "grant-kept-match"
    description := "A company's projects, the user's memberships unless revoked, the projects' documents unless deleted, and the user's comments on them unless hidden (jinaga-spec#165, T18b, cut G). The membership is revoked, the document deleted and the comment hidden, so the read has no result. The membership is a grant of the document, not of the comment, which joins the user itself. The hiding's excluding feed keeps the document with its deletion as a filter, and the deletion travels only with a live membership, so that filter is backed only if the hiding's feed keeps the document's grant too, with its state: {p, m !x, d !y, k, h}. Keeping the document without its grant, a replica holding the document, the comment and the hiding but not the deletion (a drop-one replica) reads a tuple of the hiding's feed the graph does not have: the page fails, and the feed would show a revoked member that the document was deleted."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("c", "Company"), ("u", "User")]
      [unknown "p" "Project" [path [r "company" "Company"] "c"],
       unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u",
         notExists [unknown "x" "Revoked" [path [r "membership" "Membership"] "m"]]],
       unknown "d" "Document" [path [r "project" "Project"] "p",
         notExists [unknown "y" "Deleted" [path [r "document" "Document"] "d"]]],
       unknown "k" "Comment" [path [r "document" "Document"] "d", path [r "author" "User"] "u",
         notExists [unknown "h" "Hidden" [path [r "comment" "Comment"] "k"]]]]
      (fact "k")
    givens := [("c", 0), ("u", 1)]
    graph := [⟨0, "Company", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("company", 0)]⟩,
      ⟨3, "Membership", [("project", 2), ("user", 1)]⟩, ⟨4, "Revoked", [("membership", 3)]⟩,
      ⟨5, "Document", [("project", 2)]⟩, ⟨6, "Deleted", [("document", 5)]⟩,
      ⟨7, "Comment", [("document", 5), ("author", 1)]⟩, ⟨8, "Hidden", [("comment", 7)]⟩] },
  { name := "dependent-page-enclosing"
    description := "A root's A unless zapped (Z), that has a B unless yanked (Y), that has a C unless x-ed (X) (jinaga-spec#165, T10, closure (a) of the page). A context chain (T4). The C's match is written in the B's existential condition, which is written in the A's, so the X's excluding feed holds the states of both enclosing matches: {u !z, e !y, i, x}. A cut that keeps only the state of the match the condition is written in holds {u, e !y, i, x}: on the replica of the feeds' facts with the X and without the Y (a drop-one replica, `dropOnes`), the Z the feeds deliver no longer excludes the X, and that feed reads a tuple the whole graph does not have. The page holds on the replica with no extra facts."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p1", "R")]
      [unknown "u" "A" [path [r "r" "R"] "p1",
        notExists [unknown "z" "Z" [path [r "a" "A"] "u"]],
        exists' [unknown "e" "B" [path [r "a" "A"] "u",
          notExists [unknown "y" "Y" [path [r "b" "B"] "e"]],
          exists' [unknown "i" "C" [path [r "b" "B"] "e",
            notExists [unknown "x" "X" [path [r "c" "C"] "i"]]]]]]]]
      (fact "u")
    givens := [("p1", 0)]
    graph := [⟨0, "R", []⟩, ⟨1, "A", [("r", 0)]⟩, ⟨2, "Z", [("a", 1)]⟩, ⟨3, "B", [("a", 1)]⟩,
      ⟨4, "Y", [("b", 3)]⟩, ⟨5, "C", [("b", 3)]⟩, ⟨6, "X", [("c", 5)]⟩] },
  { name := "dependent-unestablished-writing"
    description := "A project's tasks, unless done, and unless the sprint is frozen, given a plan for the project in the sprint (jinaga-spec#165, T12). A read apart and rooted, in no tier. Theorem 5 holds of it: the dependent excluding feed at the completion, {t, d}, is cut as written in the writing that puts the task first and the completion first among its conditions. But in that writing, and in every writing that puts the task first, the freeze's feed cut as written is {t, f}, a product (the freeze joins only the sprint), so the rule side before jinaga-spec#165 T15, which kept only writings that connect every feed, dropped the writing. In the writings that put the plan first, the completion's feed holds the plan. So that rule side had no feed with the key of {t, d}. The rule side now cuts the rule's own feed form (`Rule.feeds`, T15), placed onto its givens: the freeze moves to a gate bound to the sprint, and the rule establishes {t, d} (established vector `dependent-unestablished-writing-rule`)."
    source := "jinaga/jinaga-spec#165"
    spec := unestablishedWriting
    givens := [("p", 0), ("s", 1)]
    graph := [⟨0, "Project", []⟩, ⟨1, "Sprint", []⟩, ⟨2, "Plan", [("project", 0), ("sprint", 1)]⟩,
      ⟨3, "Task", [("project", 0)]⟩, ⟨4, "Done", [("task", 3)]⟩, ⟨5, "Task", [("project", 0)]⟩] },
  { name := "nested-condition-on-an-outer-match"
    description := "A project's tasks unless done, where a completion counts unless the task is on hold (jinaga-spec#165 T14). The hold names only the task, a match of the level above, but it is a condition of the completion, inside the task's negative condition: moved out beside it, the task would be withheld whenever it is on hold, and every completion would count. Placement moves a condition only among the matches of its own level (`Specification.placeGivens`), so it keeps the results: here both tasks, the one done while on hold and the one not done."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project")]
      [unknown "t" "Task" [path [r "project" "Project"] "p",
        notExists [unknown "d" "Done" [path [r "task" "Task"] "t",
          notExists [unknown "h" "Hold" [path [r "task" "Task"] "t"]]]]]]
      (fact "t")
    givens := [("p", 0)]
    graph := [⟨0, "Project", []⟩, ⟨1, "Task", [("project", 0)]⟩, ⟨2, "Done", [("task", 1)]⟩,
      ⟨3, "Hold", [("task", 1)]⟩, ⟨4, "Task", [("project", 0)]⟩] },
  { name := "dependent-rule-repeated-positive-condition"
    description := "A project's tasks that have a comment, the condition written twice (jinaga-spec#165, T13). A read collapses its repeated conditions before its feeds are cut (`Specification.collapsed`), so its dependent feeds hold one comment: {t, c1}. A rule that shares this read cut without collapsing its share specification has the feed {t, c1, c2} in its place, of another key, so it would not share the read's: the rule side collapses too (`Rule.feeds`, `Specification.feedForm`)."
    source := "jinaga/jinaga-spec#165"
    spec := spec [("p", "Project")]
      [unknown "t" "Task" [path [r "project" "Project"] "p",
         exists' [unknown "c1" "Comment" [path [r "task" "Task"] "t"]],
         exists' [unknown "c2" "Comment" [path [r "task" "Task"] "t"]]]]
      (fact "t")
    givens := [("p", 0)]
    graph := [⟨0, "Project", []⟩, ⟨1, "Task", [("project", 0)]⟩, ⟨2, "Comment", [("task", 1)]⟩,
      ⟨3, "Task", [("project", 0)]⟩] },
  { name := "nested-level-reordered"
    description := "A group's items unless reviewed by a review that has a comment and an unretracted note, the two written in either order (jinaga-spec#156, from the review of T7: a reordering below the top level). The restoration's level holds two matches that do not name each other. Cut at what the retraction depends on, its excluding feed holds the note, not the comment, in either order of the level, so the reorderings that reverse that level keep the dependent keys. Cut as written, it holds the comment only when the comment is written first."
    source := "jinaga/jinaga-spec#156"
    spec := spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g",
        notExists [unknown "y" "Review" [path [r "item" "Item"] "a",
          notExists [unknown "z1" "Comment" [path [r "review" "Review"] "y"],
                     unknown "z2" "Note" [path [r "review" "Review"] "y",
                       notExists [unknown "w" "Retracted" [path [r "note" "Note"] "z2"]]]]]]]]
      (fact "a")
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Item", [("group", 0)]⟩, ⟨2, "Review", [("item", 1)]⟩,
      ⟨3, "Comment", [("review", 2)]⟩, ⟨4, "Note", [("review", 2)]⟩, ⟨5, "Retracted", [("note", 4)]⟩,
      ⟨6, "Item", [("group", 0)]⟩, ⟨7, "Review", [("item", 6)]⟩, ⟨8, "Note", [("review", 7)]⟩] },
  { name := "child-level-reordered"
    description := "A group's items, each with a child specification of its tags and its undeleted documents, the two written in either order (jinaga-spec#156, from the review of T7: a reordering of a child specification's level). Cut at what the deletion depends on, its excluding feed holds the item and the document, not the tag, in either order of the child's level. Cut as written, it holds the tag only when the tag is written first."
    source := "jinaga/jinaga-spec#156"
    spec := spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g"]]
      (.composite [.fact "item" "a", .specification "parts"
        [unknown "t" "Tag" [path [r "item" "Item"] "a"],
         unknown "d" "Document" [path [r "item" "Item"] "a",
           notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]]]
        (.composite [.fact "tag" "t", .fact "document" "d"])])
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Item", [("group", 0)]⟩, ⟨2, "Tag", [("item", 1)]⟩,
      ⟨3, "Document", [("item", 1)]⟩, ⟨4, "Deleted", [("document", 3)]⟩, ⟨5, "Document", [("item", 1)]⟩] },
  { name := "restoration-cut-from-its-condition"
    description := "A group's items unless assigned, and unless closed by a closure that no review restores, the review itself unless retracted (jinaga-spec#156, from the review of T7). Cut at what each condition depends on, the restoration's inner level is cut from the closure's excluding feed, {a, y, z, w}, in this order and with the closure written first (`reordered`). A restoration cut from the whole feed so far holds the assignment's filter in one order only, {a !x, y, z, w}."
    source := "jinaga/jinaga-spec#156"
    spec := restoredInCut false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Item", [("group", 0)]⟩, ⟨2, "Assigned", [("item", 1)]⟩,
      ⟨3, "Closed", [("item", 1)]⟩, ⟨4, "Review", [("closed", 3)]⟩, ⟨5, "Retracted", [("review", 4)]⟩,
      ⟨6, "Item", [("group", 0)]⟩, ⟨7, "Closed", [("item", 6)]⟩, ⟨8, "Review", [("closed", 7)]⟩]
    reordered := some (restoredInCut true) },
  { name := "tagged-documents"
    description := "A group's documents, each unless deleted, and the group's tags (jinaga-spec#156, counterexample 1). Cut at what each condition depends on, the deletion's excluding feed is {d, x}, in this order and with the tag written first (`reordered`), so the two orders have feeds of the same keys. Cut as written, the tag written first joins the excluding feed, {t, d, x}, which no writing of the rule that shares documents and their tags has."
    source := "jinaga/jinaga-spec#156"
    spec := taggedDocuments false
    givens := [("g", 0)]
    graph := taggedGraph
    reordered := some (taggedDocuments true) },
  { name := "tagged-documents-tag-first"
    description := "Counterexample 1 written with the tag first (jinaga-spec#156). Cut at what the deletion depends on, its excluding feed holds the document and the deletion, not the tag: the feeds have the keys of the order with the document first (`reordered`). Cut as written, the excluding feed is {t, d, x}."
    source := "jinaga/jinaga-spec#156"
    spec := taggedDocuments true
    givens := [("g", 0)]
    graph := taggedGraph
    reordered := some (taggedDocuments false) },
  { name := "tagged-documents-typed"
    description := "Counterexample 1 with its types renamed so that the tag's sorts before the document's: `E1` the tag, `E2` the document, `E3` the deletion (jinaga-spec#156). The canonical order puts the document first, as the match a negative condition names, whatever the types are called: the deletion's excluding feed is {d, x}, the cut at what it depends on (`dependentFeeds`). An order that compares structure before conditions puts the tag first, by its type, and the excluding feed is {t, d, x}."
    source := "jinaga/jinaga-spec#156"
    spec := taggedTyped false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "E2", [("group", 0)]⟩, ⟨2, "E2", [("group", 0)]⟩,
      ⟨3, "E3", [("e2", 1)]⟩, ⟨4, "E1", [("group", 0)]⟩]
    reordered := some (taggedTyped true) },
  { name := "deleted-and-archived-documents"
    description := "A group's documents twice, one unless deleted and one unless archived (jinaga-spec#156). The two matches have one type and the same path condition, and one negative condition each: only the canonical labelling of the specification, which reads the conditions' types, tells which is placed first. Written the other way under the same names (`reordered`), the canonical order is the same, and so are the feeds' keys. An order that decides the tie by the labels' names, or by where the matches are written, puts the deleted document first in one writing and the archived one in the other."
    source := "jinaga/jinaga-spec#156"
    spec := deletedAndArchived false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
      ⟨3, "Deleted", [("document", 1)]⟩, ⟨4, "Archived", [("document", 2)]⟩]
    reordered := some (deletedAndArchived true) },
  { name := "documents-of-one-author"
    description := "A group's two documents of one author, one unless deleted and one unless archived, the join through the author written on the second (jinaga-spec#156). The two documents tie on their cost, the conditions naming them and their path conditions read from both ends, so the labelling decides. Written the other way, the archived document first and the join on the deleted one (`moved`), the canonical order is the same, and so are the feeds' keys. A structure that reads only the path conditions written on a match puts the document without the join first: the deleted one in one writing and the archived one in the other."
    source := "jinaga/jinaga-spec#156"
    spec := sharedAuthor false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Author", []⟩, ⟨2, "Document", [("group", 0), ("author", 1)]⟩,
      ⟨3, "Document", [("group", 0), ("author", 1)]⟩, ⟨4, "Deleted", [("document", 2)]⟩, ⟨5, "Archived", [("document", 3)]⟩]
    moved := some (sharedAuthor true) },
  { name := "documents-unless-linked"
    description := "A group's two documents, one unless deleted and one unless archived, both unless linked, the link written on the second (jinaga-spec#156). Each document is named by two negative conditions, so the two tie and the labelling decides. Written the other way, the archived document first and the link on the deleted one (`moved`), the canonical order is the same, and so are the feeds' keys. A key that counts the conditions written on a match, not those naming it, puts the document holding the link first: the archived one in one writing and the deleted one in the other."
    source := "jinaga/jinaga-spec#156"
    spec := linkedDocuments false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
      ⟨3, "Link", [("from", 1), ("to", 2)]⟩, ⟨4, "Deleted", [("document", 1)]⟩]
    moved := some (linkedDocuments true) },
  { name := "repeated-negative-condition"
    description := "A group's documents unless deleted, the condition written twice (jinaga-spec#156, from the review of the canonical order). Cut as written, the second condition's excluding feed holds the first as a filter, {d !x, y}, a feed the read written once (`rewritten`) does not have. The canonical feeds collapse a condition written twice once the order has put both on one match (`Specification.collapse`), so the two writings have feeds of the same keys."
    source := "jinaga/jinaga-spec#156"
    spec := repeatedNegative true
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
      ⟨3, "Deleted", [("document", 1)]⟩]
    rewritten := some (repeatedNegative false) },
  { name := "repeated-condition-on-two-matches"
    description := "A group's documents unless deleted, with their extras, the deletion written twice: on the document and on the extra (jinaga-spec#156, from the attempt to prove invariance). The collapse is per match, so collapsed before the order both copies stay, the order puts both on the document, and the written cut keeps the second's excluding feed {d !x, y}. Written with both on the document (`moved`), the collapse keeps one. Collapsed after the order, the two writings have feeds of the same keys."
    source := "jinaga/jinaga-spec#156"
    spec := repeatedOnTwo false
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
      ⟨3, "Deleted", [("document", 1)]⟩, ⟨4, "Extra", [("document", 2)]⟩]
    moved := some (repeatedOnTwo true) },
  { name := "repeated-condition-counted-twice"
    description := "A group's documents unless deleted, with their notes, and its documents unless archived or hidden, the deletion written twice, on the document and on the note (jinaga-spec#156). The order counts the conditions naming a match (criterion b): collapsed before the order, the copy on the note stays and the deleted document counts two conditions, as many as the other; written with both on the document (`moved`), it counts one. Collapsed after the order and not ordered again, the copies count twice, and the read written once (`rewritten`) counts one. Each changes which document goes first, so the feeds' keys. Ordered, collapsed and ordered again, all three have feeds of the same keys."
    source := "jinaga/jinaga-spec#156"
    spec := countedTwice 0
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Document", [("group", 0)]⟩, ⟨2, "Document", [("group", 0)]⟩,
      ⟨3, "Deleted", [("document", 1)]⟩, ⟨4, "Archived", [("document", 2)]⟩, ⟨5, "Note", [("document", 1)]⟩]
    moved := some (countedTwice 1)
    rewritten := some (countedTwice 2) },
  { name := "deleted-or-archived"
    description := "A group's documents, unless deleted or archived (jinaga-spec#156, counterexample 2). Cut at what each condition depends on, each condition's excluding feed holds the document and the condition's level, not the other condition's filter, so the two orders of the conditions have feeds of the same keys (`reordered`). Cut as written, the archive's excluding feed is {d !x, y} in this order and the deletion's {d !y, x} in the other."
    source := "jinaga/jinaga-spec#156"
    spec := deletedOrArchived false
    givens := [("g", 0)]
    graph := archivedGraph
    reordered := some (deletedOrArchived true) },
  { name := "archived-or-deleted"
    description := "Counterexample 2 with the archive's condition written first (jinaga-spec#156): the feeds cut at what each condition depends on have the keys of the other order's (`reordered`), and those cut as written do not."
    source := "jinaga/jinaga-spec#156"
    spec := deletedOrArchived true
    givens := [("g", 0)]
    graph := archivedGraph
    reordered := some (deletedOrArchived false) },
  { name := "sibling-conditions-share-a-name"
    description := "An account with no freeze and with a mirror, each condition declaring y. The feeds are those of the renamed specification (withDistinctLabels), whose second y is y2."
    source := "jinaga/jinaga-spec#71"
    spec := siblingConditionsShareName
    givens := [("p1", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Account", [("tenant", 0)]⟩, ⟨2, "Mirror", [("account", 1)]⟩,
      ⟨3, "Account", [("tenant", 0)]⟩, ⟨4, "Freeze", [("account", 3)]⟩, ⟨5, "Mirror", [("account", 3)]⟩] },
  { name := "condition-and-later-match-share-a-name"
    description := "An event with no delete, and its names, the condition and the match both declaring n. The feeds are those of the renamed specification, whose match is n2."
    source := "jinaga/jinaga-spec#71"
    spec := conditionAndMatchShareName
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Name", [("event", 1)]⟩,
      ⟨3, "Event", [("tenant", 0)]⟩, ⟨4, "Delete", [("event", 3)]⟩, ⟨5, "Name", [("event", 3)]⟩] },
  { name := "repeated-label-with-next"
    description := "jinaga.js's vector: servers not terminated unless rehired, and their current rates. The negative condition and the child specification both declare sr; the child's is sr2 in the renamed specification."
    source := "jinaga/jinaga.js#387, jinaga/jinaga.js#426"
    spec := rehiredServerRates true
    givens := [("r", 0)]
    graph := [⟨0, "Restaurant", []⟩, ⟨1, "Server", [("restaurant", 0)]⟩, ⟨2, "Terminated", [("server", 1)]⟩,
      ⟨3, "Rehired", [("terminated", 2)]⟩, ⟨4, "Rate", [("server", 1)]⟩, ⟨5, "Rate", [("server", 1), ("prior", 4)]⟩,
      ⟨6, "Server", [("restaurant", 0)]⟩, ⟨7, "Terminated", [("server", 6)]⟩, ⟨8, "Rate", [("server", 6)]⟩] },
  { name := "repeated-label-without-next"
    description := "jinaga.js's vector: servers not terminated unless rehired, and their rates. The negative condition and the child specification both declare sr; the child's is sr2 in the renamed specification."
    source := "jinaga/jinaga.js#387, jinaga/jinaga.js#426"
    spec := rehiredServerRates false
    givens := [("r", 0)]
    graph := [⟨0, "Restaurant", []⟩, ⟨1, "Server", [("restaurant", 0)]⟩, ⟨2, "Terminated", [("server", 1)]⟩,
      ⟨3, "Rehired", [("terminated", 2)]⟩, ⟨4, "Rate", [("server", 1)]⟩,
      ⟨6, "Server", [("restaurant", 0)]⟩, ⟨7, "Terminated", [("server", 6)]⟩, ⟨8, "Rate", [("server", 6)]⟩] },
  { name := "candidate-taken"
    description := "Two conditions declare y and a match declares y2, so the renamed specification's second y is y3. The mirror's condition may be written on the owner too (`moved`): placed, positive conditions move as negative ones do, to the account, the last match it names, and the two writings have feeds of the same keys."
    source := "jinaga/jinaga-spec#71"
    spec := candidateTaken
    moved := some candidateTakenMoved
    givens := [("p1", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Account", [("tenant", 0)]⟩, ⟨2, "Mirror", [("account", 1)]⟩,
      ⟨3, "Owner", [("account", 1)]⟩, ⟨4, "Account", [("tenant", 0)]⟩, ⟨5, "Freeze", [("account", 4)]⟩,
      ⟨6, "Mirror", [("account", 4)]⟩, ⟨7, "Owner", [("account", 4)]⟩] },
  { name := "candidate-taken-renamed"
    description := "candidate-taken, its other writing (`reordered`) with the Mirror condition's y named w: the label declared in two scopes, renamed in one. Renamed apart, the two are writings of each other, and have feeds of the same keys."
    source := "review of canonFeeds_writing (jinaga-spec#156)"
    spec := candidateTaken
    reordered := some candidateTakenRenamed
    givens := [("p1", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Account", [("tenant", 0)]⟩, ⟨2, "Mirror", [("account", 1)]⟩,
      ⟨3, "Owner", [("account", 1)]⟩, ⟨4, "Account", [("tenant", 0)]⟩, ⟨5, "Freeze", [("account", 4)]⟩,
      ⟨6, "Mirror", [("account", 4)]⟩, ⟨7, "Owner", [("account", 4)]⟩] },
  { name := "not-exists-excludes"
    description := "One notExists. The ordinary feed is filtered by it; the excluding feed delivers the Done that removes a task, and stops."
    source := "jinaga-server feeds"
    spec := spec [("p1", "Root")]
      [unknown "t" "Task" [path [r "root" "Root"] "p1",
        notExists [unknown "d" "Done" [path [r "task" "Task"] "t"]]]]
      (fact "t")
    givens := [("p1", 0)]
    graph := [⟨0, "Root", []⟩, ⟨1, "Task", [("root", 0)]⟩, ⟨2, "Done", [("task", 1)]⟩,
      ⟨3, "Task", [("root", 0)]⟩] },
  { name := "not-exists-restored"
    description := "notExists { notExists }: an event with a delete that has been restored. The ordinary feed withholds the event; the restoring feed, through the delete and the restore, delivers it and its name."
    source := "jinaga-server docs/analysis/feed-builder-nested-existential-bug.md"
    spec := eventSpec [restored]
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Name", [("event", 1)]⟩] },
  { name := "not-exists-cancelled-twice"
    description := "A delete that is both restored and undone. A restoring feed drops the other negative conditions of the delete it restores. jinaga.js's restoring feed for the restore also asks the delete to have no undo, and the one for the undo no restore, so neither delivers the name."
    source := "check-feeds"
    spec := eventSpec [restored, undone]
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Undo", [("delete", 2)]⟩, ⟨5, "Name", [("event", 1)]⟩] },
  { name := "not-exists-cancelled-by-second"
    description := "A delete undone, whose restore was revoked. The restoring feed for the undo drops the filter on restores. jinaga.js's keeps it, and delivers no name."
    source := "check-feeds"
    spec := eventSpec
      [notExists [unknown "x" "Restore" [path [r "delete" "Delete"] "d",
        notExists [unknown "v" "Revoke" [path [r "restore" "Restore"] "x"]]]], undone]
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Revoke", [("restore", 3)]⟩, ⟨5, "Undo", [("delete", 2)]⟩,
      ⟨6, "Name", [("event", 1)]⟩] },
  { name := "not-exists-cancelled-by-first"
    description := "A delete restored, whose undo was revoked. The restoring feed for the restore delivers the name; a feed through the undo, its revocation, and a feed for the undo's restoring delivers nothing more."
    source := "check-feeds"
    spec := eventSpec
      [restored, notExists [unknown "u" "Undo" [path [r "delete" "Delete"] "d",
        notExists [unknown "v" "Revoke" [path [r "undo" "Undo"] "u"]]]]]
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Undo", [("delete", 2)]⟩, ⟨5, "Revoke", [("undo", 4)]⟩,
      ⟨6, "Name", [("event", 1)]⟩] },
  { name := "restore-revoked-and-unrevoked"
    description := "A delete restored, whose restore is revoked twice, one revocation itself undone. The event stays deleted, but the restoring feed through the undone revocation still delivers its name. No consistent, append-only feeds withhold it on every such graph (exact_deferral_impossible). Deferral is guaranteed only when no witness of the exclusion has a cancelling fact."
    source := "feeds_defer"
    spec := contested
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Revoke", [("restore", 3)]⟩, ⟨5, "Revoke", [("restore", 3)]⟩,
      ⟨6, "Unrevoke", [("revoke", 5)]⟩, ⟨7, "Name", [("event", 1)]⟩] },
  { name := "restore-revoked-and-both-unrevoked"
    description := "restore-revoked-and-unrevoked with the other revocation undone too. The restore stands, the delete is cancelled, and the name is a result, delivered through the restoring feed. Its tuple binds an unrevoke. A tuple that binds no unrevoke would have been there before the last one arrived, while the event was deleted, so withholding the name in restore-revoked-and-unrevoked would take a tuple binding every unrevoke (exact_deferral_impossible)."
    source := "exact_deferral_impossible"
    spec := contested
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Restore", [("delete", 2)]⟩, ⟨4, "Revoke", [("restore", 3)]⟩, ⟨5, "Revoke", [("restore", 3)]⟩,
      ⟨6, "Unrevoke", [("revoke", 5)]⟩, ⟨7, "Name", [("event", 1)]⟩, ⟨8, "Unrevoke", [("revoke", 4)]⟩] },
  { name := "exists-inside-not-exists"
    description := "notExists { exists }: an event with no approved delete. The filter is the delete's level, with the approval joined in. jinaga.js replaces the condition with its positive one, which names a label it does not bind."
    source := "check-feeds"
    spec := spec [("t", "Tenant")]
      [unknown "e" "Event" [path [r "tenant" "Tenant"] "t",
        notExists [unknown "d" "Delete" [path [r "event" "Event"] "e",
          exists' [unknown "a" "Approval" [path [r "delete" "Delete"] "d"]]]]]]
      (fact "e")
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Delete", [("event", 1)]⟩,
      ⟨3, "Event", [("tenant", 0)]⟩, ⟨4, "Delete", [("event", 3)]⟩, ⟨5, "Approval", [("delete", 4)]⟩] },
  { name := "sibling-conditions"
    description := "An account with no unthawed freeze and a mirror that is not retired. The mirror joins the account; the restoring feed for a thawed freeze goes on to the mirror's condition."
    source := "jinaga/jinaga.js#368"
    spec := spec [("p1", "Tenant")]
      [unknown "a" "Account" [path [r "tenant" "Tenant"] "p1",
        notExists [unknown "f" "Freeze" [path [r "account" "Account"] "a",
          notExists [unknown "u" "Unfreeze" [path [r "freeze" "Freeze"] "f"]]]],
        exists' [unknown "m" "Mirror" [path [r "account" "Account"] "a",
          notExists [unknown "x" "Retired" [path [r "mirror" "Mirror"] "m"]]]]]]
      (fact "a")
    givens := [("p1", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Account", [("tenant", 0)]⟩, ⟨2, "Freeze", [("account", 1)]⟩,
      ⟨3, "Unfreeze", [("freeze", 2)]⟩, ⟨4, "Mirror", [("account", 1)]⟩] },
  { name := "predecessors-only"
    description := "Every match walks to predecessors. The feed is dropped: a replica holding the given holds the results."
    source := "jinaga.js traversesSuccessors"
    spec := spec [("p", "Post")]
      [unknown "a" "Author" [path [] "p" [r "author" "Author"]]]
      (fact "a")
    givens := [("p", 1)]
    graph := [⟨0, "Author", []⟩, ⟨1, "Post", [("author", 0)]⟩] },
  { name := "two-givens"
    description := "Messages in a channel that a user has not read. The excluding feed takes both givens."
    source := "jinaga/jinaga-spec#8"
    spec := spec [("p1", "User"), ("p2", "Channel")]
      [unknown "m" "Message" [path [r "channel" "Channel"] "p2",
        notExists [unknown "rd" "Read" [path [r "message" "Message"] "m", path [r "user" "User"] "p1"]]]]
      (fact "m")
    givens := [("p1", 0), ("p2", 1)]
    graph := [⟨0, "User", []⟩, ⟨1, "Channel", []⟩, ⟨2, "Message", [("channel", 1)]⟩,
      ⟨3, "Message", [("channel", 1)]⟩, ⟨4, "Read", [("message", 2), ("user", 0)]⟩] },
  { name := "child-of-excluded"
    description := "Chapter 12's Entity List. A server's names and rates are child specifications, each the latest of a mutable property. The filtered and restoring feeds of the server go on to them; the excluding feed does not, so the name of a terminated server is deferred until it is rehired. The sibling child specifications both declare next, which only one feed at a time binds."
    source := "The Art of Immutable Architecture, chapter 12, Projections"
    spec := serversSpec
    givens := [("r", 0)]
    graph := [⟨0, "Restaurant", []⟩, ⟨1, "Server", [("restaurant", 0)]⟩, ⟨2, "Name", [("server", 1)]⟩,
      ⟨3, "Name", [("server", 1), ("prior", 2)]⟩, ⟨4, "Rate", [("server", 1)]⟩,
      ⟨5, "Server", [("restaurant", 0)]⟩, ⟨6, "Terminated", [("server", 5)]⟩, ⟨7, "Name", [("server", 5)]⟩,
      ⟨8, "Server", [("restaurant", 0)]⟩, ⟨9, "Terminated", [("server", 8)]⟩, ⟨10, "Rehired", [("terminated", 9)]⟩,
      ⟨11, "Name", [("server", 8)]⟩, ⟨12, "Rate", [("server", 8)]⟩] },
  { name := "grandchild"
    description := "A child specification with a child specification of its own: each event's names, and each name's notes that are not retracted. The grandchild's feeds go on from the child's positive feeds, and its negative condition makes an excluding feed of its own."
    source := "The Art of Immutable Architecture, chapter 12: recursively produce feeds from the projections of those child specifications"
    spec := spec [("t", "Tenant")]
      [unknown "e" "Event" [path [r "tenant" "Tenant"] "t"]]
      (.composite [.fact "event" "e",
        .specification "names" [unknown "n" "Name" [path [r "event" "Event"] "e"]]
          (.composite [.fact "name" "n",
            .specification "notes" [unknown "x" "Note" [path [r "name" "Name"] "n",
              notExists [unknown "rx" "Retract" [path [r "note" "Note"] "x"]]]] (fact "x")])])
    givens := [("t", 0)]
    graph := [⟨0, "Tenant", []⟩, ⟨1, "Event", [("tenant", 0)]⟩, ⟨2, "Name", [("event", 1)]⟩,
      ⟨3, "Note", [("name", 2)]⟩, ⟨4, "Note", [("name", 2)]⟩, ⟨5, "Retract", [("note", 4)]⟩,
      ⟨6, "Name", [("event", 1)]⟩, ⟨7, "Event", [("tenant", 0)]⟩] },
  { name := "child-uses-a-given"
    description := "Chapter 12's comments for a user: every post of a blog, and the user's own comments on each. The post feed takes only the blog; the comment feed, a child specification's, takes the blog and the user."
    source := "The Art of Immutable Architecture, chapter 12, Unused Givens"
    spec := spec [("b", "Blog"), ("u", "User")]
      [unknown "p" "Post" [path [r "blog" "Blog"] "b"]]
      (.composite [.fact "post" "p",
        .specification "myComments" [unknown "c" "Comment" [path [r "post" "Post"] "p", path [r "author" "User"] "u"]]
          (fact "c")])
    givens := [("b", 0), ("u", 1)]
    graph := [⟨0, "Blog", []⟩, ⟨1, "User", []⟩, ⟨2, "User", []⟩, ⟨3, "Post", [("blog", 0)]⟩,
      ⟨4, "Comment", [("post", 3), ("author", 1)]⟩, ⟨5, "Comment", [("post", 3), ("author", 2)]⟩,
      ⟨6, "Post", [("blog", 0)]⟩] },
  { name := "predecessor-then-successors"
    description := "The other comments on a comment's post. The feed walks from the given comment to its post, a predecessor, and then to the post's comments, its successors. A replica that holds the given and its predecessors still lacks the other comments, so the feed cannot be dropped."
    source := "jinaga/jinaga-spec#106"
    spec := spec [("c", "Comment")]
      [unknown "p" "Post" [path [] "c" [r "post" "Post"]],
       unknown "o" "Comment" [path [r "post" "Post"] "p"]]
      (fact "o")
    givens := [("c", 1)]
    graph := [⟨0, "Post", []⟩, ⟨1, "Comment", [("post", 0)]⟩, ⟨2, "Comment", [("post", 0)]⟩] },
  { name := "predecessor-only-restorable"
    description := "A group's document, reached as a predecessor, not deleted, and not flagged by any of 4 flags, each flag with an unflag, all of them predecessors. Only the deletion walks a successor edge, so the read has one feed. buildFeeds builds 2^6 − 1 partial feeds, 2^(n+2) − 1 for n flags, and drops all but that one; the walk (walkFeeds) builds 2 (`built`): the document's level, and the deletion's excluding feed, which is the feed."
    source := "jinaga/jinaga-spec#144"
    spec := predecessorOnlyRestorable 4
    givens := [("g", 4)]
    graph := [⟨0, "Unflag1", []⟩, ⟨1, "Flag1", [("unflag", 0)]⟩, ⟨2, "Document", [("flag1", 1)]⟩, ⟨3, "Document", []⟩,
      ⟨4, "Group", [("document", 3)]⟩, ⟨5, "Deleted", [("document", 3)]⟩, ⟨6, "Group", [("document", 2)]⟩] },
  { name := "predecessor-then-successor"
    description := "A group's document, reached as a predecessor, unless flagged, and its comments. The flag's excluding feed walks no successor edge and is dropped; the filtered branch goes on to the comments, a successor. A walk that enters a branch only when its partial feed already walks a successor edge loses the comments' feed."
    source := "jinaga/jinaga-spec#144"
    spec := predecessorDocument [predecessorFlagged] [unknown "c" "Comment" [path [r "document" "Document"] "d"]] (fact "c")
    givens := [("g", 4)]
    graph := flaggedGraph ++ [⟨5, "Comment", [("document", 1)]⟩, ⟨6, "Comment", [("document", 3)]⟩] },
  { name := "predecessor-then-deleted"
    description := "A group's document, reached as a predecessor, unless flagged or deleted. Only the deletion, the condition after the flag, walks a successor edge: the walk goes on past the flag because a condition still to walk walks one."
    source := "jinaga/jinaga-spec#144"
    spec := predecessorDocument [predecessorFlagged, notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]] [] (fact "d")
    givens := [("g", 4)]
    graph := flaggedGraph ++ [⟨5, "Deleted", [("document", 3)]⟩] },
  { name := "successor-two-conditions-deep"
    description := "A group's document, reached as a predecessor, unless flagged, where a hidden flag does not count unless unhidden. The flag and the hide are predecessors; only the unhide, two negative conditions inside the flag, walks a successor edge, so only the feed restored through the hide is kept. A walk that reads a branch's level but not its negative conditions drops it."
    source := "jinaga/jinaga-spec#144"
    spec := predecessorDocument [notExists [unknown "f" "Flag" [path [] "d" [r "flag" "Flag"],
        notExists [unknown "h" "Hide" [path [] "f" [r "hide" "Hide"],
          notExists [unknown "u" "Unhide" [path [r "hide" "Hide"] "h"]]]]]]] [] (fact "d")
    givens := [("g", 3)]
    graph := [⟨0, "Hide", []⟩, ⟨1, "Flag", [("hide", 0)]⟩, ⟨2, "Document", [("flag", 1)]⟩, ⟨3, "Group", [("document", 2)]⟩,
      ⟨4, "Unhide", [("hide", 0)]⟩] },
  { name := "predecessor-parent-successor-child"
    description := "A group's document, reached as a predecessor, unless flagged, with a child specification of its comments. Only the child walks a successor edge: the walk goes on past the flag because the projection that follows adds a feed that walks one."
    source := "jinaga/jinaga-spec#144"
    spec := predecessorDocument [predecessorFlagged] []
      (.composite [.fact "document" "d", .specification "comments" [unknown "c" "Comment" [path [r "document" "Document"] "d"]] (fact "c")])
    givens := [("g", 4)]
    graph := flaggedGraph ++ [⟨5, "Comment", [("document", 1)]⟩, ⟨6, "Comment", [("document", 3)]⟩] },
  { name := "bridged-product-through-a-positive-condition"
    description := "A group's authors with a profile, its boards' messages unless deleted, and its hubs with a link of an author and a board (jinaga-spec#156): well formed and product-free (the link joins the author to the board), but not bridged, so a read refuses it. In canonical order the author comes first (it is named by two positive conditions), then the board, the message (joined to the board) and the hub; the link is on the hub, the last match it names, so it comes after the message. The deletion's excluding feed, {a, p, b, m, d}, joins the author to the board only through the given: a product of the group's authors and its boards' messages' deletions. The connectivity preference reads only the path conditions between a level's matches, not a join through a positive condition's matches. `Bridged` reads the feeds, so it refuses the read (fix F); the check on the whole level it replaced counted the link, placed after the condition, and accepted it. Option B's `placedFeeds` cuts {b, m, d}, which is joined."
    source := "jinaga/jinaga-spec#156"
    spec := linkedAuthorsAndBoards
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Author", [("group", 0)]⟩, ⟨2, "Profile", [("author", 1)]⟩, ⟨3, "Board", [("group", 0)]⟩,
      ⟨4, "Message", [("board", 3)]⟩, ⟨5, "Deleted", [("message", 4)]⟩, ⟨6, "Message", [("board", 3)]⟩,
      ⟨7, "Hub", [("group", 0)]⟩, ⟨8, "Link", [("author", 1), ("board", 3), ("hub", 7)]⟩] },
  { name := "own-paths-team-alerts"
    description := "Team alerts (jinaga-spec#165 T14 example 2, T16): an organization's projects, the user's teams, the team's assignment to the project, and the team's alerts, unless resolved for the project, unless retracted. The resolution names the project, so the alert needs it, and cut at what each condition depends on the retraction's excluding feed holds the project, the team, the alert and the retraction, without the assignment that joins the project to the team: a product. Cut at what the retraction's own paths need (`ownFeeds`, a candidate), it holds the team, the alert and the retraction, which is joined. A replica of either cut's feeds reads the results."
    source := "jinaga/jinaga-spec#165"
    spec := teamAlerts
    givens := [("o", 0), ("u", 1)]
    graph := [⟨0, "Organization", []⟩, ⟨1, "User", []⟩, ⟨2, "Project", [("organization", 0)]⟩, ⟨3, "Team", [("lead", 1)]⟩,
      ⟨4, "Assignment", [("team", 3), ("project", 2)]⟩, ⟨5, "Alert", [("team", 3)]⟩,
      ⟨6, "Resolution", [("alert", 5), ("project", 2)]⟩, ⟨7, "Alert", [("team", 3)]⟩, ⟨8, "Retraction", [("alert", 7)]⟩,
      ⟨9, "Alert", [("team", 3)]⟩] },
  { name := "own-paths-kept-state"
    description := "A queue and a message, unless acknowledged for the queue, with a kid unless blocked (jinaga-spec#165 T16). The block's excluding feed keeps the acknowledgement's state, a filter naming the queue, so cut at what the block's own paths need it holds the queue too: the conditions whose states a feed keeps are part of what its paths need. A cut whose seed leaves them out drops the queue and leaves the filter's queue unbound."
    source := "jinaga/jinaga-spec#165"
    spec := ackedKids
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Queue", [("group", 0)]⟩, ⟨2, "Message", [("group", 0)]⟩,
      ⟨3, "Ack", [("message", 2), ("queue", 1)]⟩, ⟨4, "Kid", [("message", 2)]⟩, ⟨5, "Block", [("kid", 4)]⟩,
      ⟨6, "Message", [("group", 0)]⟩, ⟨7, "Kid", [("message", 6)]⟩, ⟨8, "Kid", [("message", 6)]⟩, ⟨9, "Block", [("kid", 7)]⟩] },
  { name := "own-paths-restored-condition"
    description := "A queue and a message, unless it has a note not retracted for the queue, a retraction counting unless undone (jinaga-spec#165 T16). The note's level names only the message; the retraction inside it names the queue. Cut at what the note's own paths need, counting the conditions inside it, the note's excluding feed holds the queue, and so does the undo's excluding feed, which goes on from it. A cut whose seed holds the note's level only drops the queue, and the undo's excluding feed names a queue it does not bind: not canonical. The retraction's restoring feed holds the whole feed so far either way, so without a condition inside the restoration the two cuts serve alike."
    source := "jinaga/jinaga-spec#165"
    spec := retractedNotes
    givens := [("g", 0)]
    graph := [⟨0, "Group", []⟩, ⟨1, "Queue", [("group", 0)]⟩, ⟨2, "Message", [("group", 0)]⟩,
      ⟨3, "Note", [("message", 2)]⟩, ⟨4, "Retract", [("note", 3), ("queue", 1)]⟩,
      ⟨5, "Message", [("group", 0)]⟩, ⟨6, "Note", [("message", 5)]⟩, ⟨7, "Retract", [("note", 6), ("queue", 1)]⟩,
      ⟨8, "Undo", [("retract", 7)]⟩] }]

def FeedCase.env (c : FeedCase) : Env := c.spec.bindGivens (c.spec.given.map fun l => (c.givens.lookup l.name).getD 0)

end JinagaSpec
