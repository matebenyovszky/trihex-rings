import Finite26
open D20 All20
namespace R26
def reflected (l : Patch) : Bool := (allP l).any fun p => 6 ≤ p.1
def targets := layouts.filter reflected
def pairs := V.flatMap (fun u => (V.filter (· != u)).map (fun v => (u,v)))
def challenge (l : Patch) (k : Nat) (uv : Z × Z) (n : Nat) :=
  let i := n/144
  let j := n%144
  idx.contains i && idx.contains j && shifted uv.1 uv.2 i && shifted uv.1 uv.2 j &&
    clash l (i,j) k
def good (l : Patch) (r : List Nat) := match r with
  | [] => false
  | k::tail => witness pairs tail (challenge l k)
def data := ((include_str "pairs26.txt").splitOn "\n").filterMap fun line =>
  (line.splitOn " ").mapM String.toNat?
theorem checked : targets.length = 573 ∧ witness targets data good = true := by native_decide
def Safe (l : Patch) (a : Nat → Bool) := ∀ i ∈ idx, ∀ j ∈ idx,
  a i = true → a j = true → ∀ k, clash l (i,j) k ≠ true
theorem agree {l : Patch} (hl : l ∈ layouts) (r : reflected l = true)
    {a : Nat → Bool} (form : Form a) (safe : Safe l a) :
    ∃ u ∈ V, ∀ i ∈ idx, a i = shifted u u i := by
  obtain ⟨u,hu,v,hv,f⟩ := form
  by_cases e : v = u
  · subst v
    exact ⟨u,hu,f⟩
  have pm : (u,v) ∈ pairs := List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨hv,by simp [e]⟩,rfl⟩⟩
  obtain ⟨s,hs⟩ := extract checked.2 _ (List.mem_filter.mpr ⟨hl,r⟩)
  cases s with
  | nil => contradiction
  | cons k t =>
    have w : witness pairs t (challenge l k) = true := hs
    obtain ⟨n,hn⟩ := extract w _ pm
    simp only [challenge,Bool.and_eq_true,List.contains_iff_mem] at hn
    obtain ⟨⟨⟨⟨i,j⟩,a1⟩,a2⟩,c⟩ := hn
    exact False.elim (safe _ i _ j ((f _ i).trans a1) ((f _ j).trans a2) k c)
#print axioms agree
end R26
