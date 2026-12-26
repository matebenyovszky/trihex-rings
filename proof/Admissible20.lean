import ThreeRings20
import Mathlib.Data.List.Sort
open Enum20 D20 P20 H20 TwoPoint
namespace Declarative
/-- A next ring is an arbitrary exact selection of compatible candidates.
No enumeration, search order, recursion depth or certificate data in this definition. -/
def ring (l k : Patch) : Prop :=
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
  ∃ ids : List Nat, ids.Nodup ∧ Selection bad rows (· ∈ ids) ∧
    k = (allP l, (ids.map (fun i => ar[i]!.pose)).mergeSort comparePose)

theorem sort_eq {a b : List Pose} (h : a.Perm b) :
    a.mergeSort comparePose = b.mergeSort comparePose := by
  have tr : ∀ a b c, comparePose a b → comparePose b c → comparePose a c := by
    intro a b c
    simp [comparePose]
    omega
  have tot : ∀ a b, comparePose a b || comparePose b a := by
    intro a b
    simp [comparePose]
    omega
  apply List.Perm.eq_of_pairwise _ (List.pairwise_mergeSort tr tot a)
    (List.pairwise_mergeSort tr tot b)
    ((List.mergeSort_perm a _).trans (h.trans (List.mergeSort_perm b _).symm))
  intro x y _ _ xy yx
  simp [comparePose] at xy yx
  ext <;> omega
theorem listed {l k : Patch} (h : ring l k) : k ∈ extend l := by
  obtain ⟨ids,nd,hs,rfl⟩ := h
  obtain ⟨sol,m,ns,c⟩ := exhaustive _ _ _ _ hs le_rfl
  have e : sol.Perm ids := (List.perm_ext_iff_of_nodup ns nd).mpr c
  apply List.mem_map.mpr
  exact ⟨sol,m,Prod.ext rfl (sort_eq (e.map _))⟩

theorem lattice {l₁ l₂ l₃ : Patch}
    (h₁ : ring root l₁) (h₂ : ring l₁ l₂) (h₃ : ring l₂ l₃)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l₃) : Tiling (translates S) :=
  three_rings_force_lattice l₃ (List.mem_flatMap.mpr ⟨l₂,
    List.mem_flatMap.mpr ⟨l₁,listed h₁,listed h₂⟩,listed h₃⟩) S K non support physical
#print axioms listed
#print axioms lattice
end Declarative
