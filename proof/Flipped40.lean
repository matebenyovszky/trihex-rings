import Plane39
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39

theorem swapH {x : Pt} (h : x ∈ H) : swap x ∈ H := by
  simpa [orient,spin] using orientH 6 h
theorem swapB {x : Pt} (hx : x ∈ D30.baseTile) : swap x ∈ D30.baseTile := by
  obtain ⟨z,hz,a,ha,rfl⟩ := D30.in_tile.mp hx
  have act : ∀ i ∈ base, (i.2,i.1) ∈ base := by decide +kernel
  exact D30.in_tile.mpr ⟨_,act z hz,_,swapH ha,rfl⟩

theorem flip_law (s : Param) (x : Pt) :
    swap (flow s x) = swap x - dev s (swap x) := by
  ext <;> simp [flow,formula,swap,add_comm] <;> ring

theorem reflected_tip (s t : Param) (h : 0 < t.val+s.val) : swap (flow t tip) ∉ tile s := by
  rintro ⟨x,hx,e⟩
  let y := swap x
  have eq : flow t tip = y - dev s y := by
    change flow s x = swap (flow t tip) at e
    unfold y
    rw [←flip_law,e]
    rfl
  let d := (t.val + s.val) * speed
  have pos : 0 < d := mul_pos h positive
  have mov : flow t tip + dev s tip = (tip.1+d,tip.2) := by
    have ts := travel t
    have ss := travel s
    unfold flow at ts ss
    change tip + dev t tip + dev s tip = _
    rw [ts,show dev s tip = (tip.1 + s.val*speed,tip.2) - tip by rw [←ss]; abel]
    ext <;> simp [d] <;> ring
  have yb : y ∈ D30.baseTile := swapB hx
  have a := quarter_t s tip y
  have w := width (dev s tip) (dev s y)
  have ys : flow t tip + dev s y = y := by rw [eq,sub_add_cancel]
  have td : dist tip (flow t tip + dev s tip) = d := by
    rw [mov,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp [abs_of_pos pos,pos.le]
  have e1 : dist (flow t tip + dev s tip) y = dist (dev s tip) (dev s y) := by
    conv_lhs => rhs; rw [←ys]
    rw [dist_add_left]
  have tri := dist_triangle tip (flow t tip + dev s tip) y
  rw [td,e1] at tri
  have g : N tip + 2*d = N y + (N (dev s tip)-N (dev s y)) := by
    have k : N (flow t tip + dev s tip) = N tip + 2*d := by
      rw [mov]
      simp [N];ring
    rw [←k,eq]
    simp [N];ring
  linarith [maximal yb]

theorem flipped (s t : Param) (h : 0 < t.val) : swap (flow t tip) ∉ tile s :=
  reflected_tip s t (add_pos_of_pos_of_nonneg h s.property.1)

theorem clear (s t : Param) (h : s < t) : flow t tip ∉ tile s := by
  rintro ⟨x,hx,e⟩
  have a := separated s t h.le hx
  change flow s x = flow t tip at e
  rw [e,dist_self] at a
  have p := mul_pos (sub_pos.mpr (show s.val < t.val from h)) positive
  linarith
#print axioms flipped
#print axioms clear
end D40
end
