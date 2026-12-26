import Layout20
import Data20

/- Executable enumeration with no imported candidate arrays. This enumerates
marked placements, so taking the same three cells with two different poses
gives two choices. The table corpus enters only at the final comparison. -/
namespace Enum20
open D20
def rules : List Pose := [
  (1,-1,1),(7,-1,0),(0,-2,1),(1,-1,0),(2,0,2),(3,-1,0),
  (8,-1,0),(10,-1,0),(1,-1,-1),(2,0,-1),(6,-1,-1),(1,0,2),
  (3,1,-1),(0,0,-2),(1,1,-2),(7,0,-2),(6,1,-2),(7,2,-2),
  (3,2,1),(9,0,3),(2,2,1),(0,-2,2),(1,3,-2)]

def inverse (p : Pose) : Pose :=
  let g := if p.1 < 6 then (6 - p.1) % 6 else p.1
  (g, D20.mul g (-p.2.1,-p.2.2))

def compose (p q : Pose) : Pose :=
  let i := p.1
  let j := q.1
  let k := (if i < 6 then i+j else i+12-j) % 6
  (k + (if (i<6) ↔ (j<6) then 0 else 6), mv p q.2)

def dictionary : List Pose := (rules ++ rules.map inverse).eraseDups
def base : List Z := [(0,0),(1,0),(0,1)]
def neighbours : List Z := W.filter (!base.contains ·)
def solid (p : Pose) := base.map (mv p)
def boundary (p : Pose) := neighbours.map (mv p)

structure Piece where
  pose : Pose
  inside : List Z
  rim : List Z
  inversePose : Pose
  deriving Inhabited

def piece (p : Pose) : Piece := ⟨p,solid p,boundary p,inverse p⟩

def compatible (x y : Piece) : Bool :=
  !(y.inside.any x.inside.contains) &&
    (!(y.inside.any x.rim.contains) || dictionary.contains (compose x.inversePose y.pose))

def comparePose (p q : Pose) : Bool :=
  p.1 < q.1 || (p.1 == q.1 &&
    (p.2.1 < q.2.1 || (p.2.1 == q.2.1 && p.2.2 ≤ q.2.2)))

/-- An option row lists indices of pieces covering one frontier cell.
Selecting i removes every row it covers and erases incompatible options
from all remaining rows. Each successful choice removes at least one row,
so the initial count of frontier cells is a sufficient fuel bound. -/
def reduceRows (bad : Array (List Nat)) (rows : List (List Nat)) (i : Nat) :=
  let xs := bad[i]!
  rows.filterMap fun row =>
    if row.contains i then none else some (row.filter (!xs.contains ·))

def exactRows (bad : Array (List Nat)) : Nat → List (List Nat) → List (List Nat)
  | _, [] => [[]]
  | 0, _::_ => []
  | fuel+1, row::rest =>
    let shortest := rest.foldl (fun u v => if v.length < u.length then v else u) row
    shortest.flatMap fun i =>
      (exactRows bad fuel (reduceRows bad (row::rest) i)).map (i :: ·)

def extend (l : Patch) : List Patch :=
  let fixed := (allP l).map piece
  let used := fixed.flatMap Piece.inside
  let frontier := (fixed.flatMap Piece.rim).eraseDups.filter (!used.contains ·)
  let candidates := (l.2.flatMap fun p => dictionary.map (compose p)).eraseDups
  let pieces := (candidates.map piece).filter fun q =>
    q.inside.any frontier.contains && fixed.all (compatible q)
  let ar := pieces.toArray
  let indices := List.range ar.size
  let bad := ar.map fun p => indices.filter fun i => !(compatible p ar[i]!)
  let rows := frontier.map fun z => indices.filter fun i => ar[i]!.inside.contains z
  (exactRows bad rows.length rows).map fun solution =>
    (allP l, (solution.map (fun i => ar[i]!.pose)).mergeSort comparePose)

def root : Patch := ([],[(0,0,0)])
def first := extend root
def second := first.flatMap extend
def generated : List Patch := second.flatMap extend

def agrees : Bool :=
  first.length == 58 && second.length == 436 && generated.length == 686 &&
  generated.eraseDups.length == 686 && All20.layouts.length == 686 &&
  generated.all All20.layouts.contains && All20.layouts.all generated.contains

theorem computed : agrees = true := by native_decide
theorem certified : ∀ l ∈ generated, l ∈ All20.layouts := by
  have h := computed
  simp only [agrees, Bool.and_eq_true] at h
  exact fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp h.1.2 l hl)

theorem reverse : ∀ l ∈ All20.layouts, l ∈ generated := by
  have h := computed
  simp only [agrees, Bool.and_eq_true] at h
  exact fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 l hl)
#print axioms certified
#print axioms reverse
end Enum20
