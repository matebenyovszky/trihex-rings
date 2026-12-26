import Hex20
import Data20
import Geometry14

/- Propagate a covered point along the protected cell tree.  It suffices
   to pass through the individual interface midpoints.  No assertion
   about regularity of the unknown tile boundary is needed. -/
namespace H20
open Set

private theorem eqOnTree (P : Cell → Prop) {C : List Cell}
    (tree : D20.tree C = true)
    (step : ∀ a ∈ C, ∀ b ∈ C, adj a b → (P a ↔ P b)) :
    ∀ a ∈ C, ∀ b ∈ C, P a ↔ P b := by
  induction C with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      rw [D20.tree, Bool.and_eq_true] at tree
      obtain ⟨d,hd,near⟩ := List.any_eq_true.mp tree.1
      have n : adj a d := by
        unfold D20.nbr at near
        exact List.contains_iff_mem.mp near
      have ad := step a (by simp) d (List.mem_cons_of_mem _ hd) n
      have tail := ih tree.2 (fun i hi j hj => step i (List.mem_cons_of_mem _ hi)
        j (List.mem_cons_of_mem _ hj))
      have all (i : Cell) (hi : i ∈ a::b::ys) : P i ↔ P d := by
        rcases List.mem_cons.mp hi with rfl|e
        · exact ad
        · exact tail _ e d hd
      exact fun i hi j hj => (all i hi).trans (all j hj).symm

theorem cluster {C : List Cell} {U : Set Pt}
    (tree : D20.tree C = true) (cl : IsClosed U)
    (loc : ∀ x ∈ U, (∀ z : Cell, x ∈ (fun u => castZ z + u) '' H → z ∈ C) → x ∈ interior U)
    (hit : ∃ z ∈ C, ∃ u ∈ J, castZ z + u ∈ U) :
    ∀ z ∈ C, ∀ u ∈ J, castZ z + u ∈ U := by
  let T (a : Cell) := (fun x => castZ a + x) '' J
  let P (a : Cell) := (T a ∩ U).Nonempty
  have full (a : Cell) (ha : a ∈ C) (h : P a) : T a ⊆ U := by
    refine TwoPoint.fill (connJ.image _ (continuous_const.add continuous_id).continuousOn) cl ?_ h
    rintro _ ⟨⟨x,hx,rfl⟩,hu⟩
    apply loc _ hu
    rintro z ⟨v,hv,e⟩
    change castZ z + v = castZ a + x at e
    have e' : castZ (a-z) + x = v := by
      rw [cast_sub,sub_add_eq_add_sub,← e]
      exact add_sub_cancel_left _ _
    have az := uniqueJ (z := a-z) hx (by rw [e'];exact hv)
    exact sub_eq_zero.mp az ▸ ha
  have step (a : Cell) (ha : a ∈ C) (b : Cell) (hb : b ∈ C) (h : adj a b) : P a ↔ P b := by
    obtain ⟨v,va,vb,excl⟩ := bridge h
    have mid : v ∈ U → v ∈ interior U := by
      intro hv
      apply loc _ hv
      intro c hc
      rcases excl c hc with rfl|rfl
      · exact ha
      · exact hb
    have pass (d : Cell) (hd : v ∈ closure (T d)) (cov : v ∈ interior U) : P d := by
      have e : v ∈ closure (interior U ∩ T d) := isOpen_interior.inter_closure ⟨cov,hd⟩
      have k : (interior U ∩ T d).Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn,closure_empty] at e
        exact e
      obtain ⟨y,yi,yt⟩ := k
      exact ⟨y,yt,interior_subset yi⟩
    exact ⟨fun u => pass b vb (mid (closure_minimal (full a ha u) cl va)),
      fun u => pass a va (mid (closure_minimal (full b hb u) cl vb))⟩
  obtain ⟨a,ha,x,hx,h⟩ := hit
  have k : P a := ⟨_,⟨x,hx,rfl⟩,h⟩
  intro z hz u hu
  exact full z hz ((eqOnTree P tree step a ha z hz).mp k) ⟨u,hu,rfl⟩

#print axioms cluster
end H20
