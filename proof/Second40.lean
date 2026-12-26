import Orbit40
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39

def back : Pt := (1+7/12,-1/6)
theorem back_mem : back ∈ D30.baseTile := by
  refine D30.in_tile.mpr ⟨(1,0),by decide,(7/12,-1/6),by norm_num [H,abs_le],?_⟩
  change castZ (1,0) + ((7/12,-1/6) : Pt) = back
  ext <;> norm_num [castZ,back]

theorem back_travel (s : Param) : flow s back = (back.1-s.val*speed,back.2) := by
  have neg (x : Pt) : flow s (-x) = -flow s x := by
    have rev (z : ℝ) : D30.f (-z) = - D30.f z := by simp [D30.f]
    ext <;> simp only [flow,formula,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,←neg_add,rev] <;> ring
  have h : back = castZ (3,0) + -tip := by ext <;> norm_num [castZ,back,tip]
  rw [h,period,neg,travel]
  ext <;> simp [castZ] <;> ring

theorem excluded {s t : Param} (h : t < s) : flow t back ∉ tile s := by
  rintro ⟨x,hx,e⟩
  change flow s x = flow t back at e
  let d := (s.val-t.val)*speed
  have pos : 0 < d := mul_pos (sub_pos.mpr (show t.val < s.val from h)) positive
  have a := quarter_t s x back
  have aux := dist_add_add_le (flow s x) (-(dev s x)) (flow s back) (-(dev s back))
  rw [dist_neg_neg,show flow s x + -dev s x = x by simp [flow],
    show flow s back + -dev s back = back by simp [flow],e] at aux
  have delta : dist (flow t back) (flow s back) = d := by
    rw [back_travel,back_travel,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_self,abs_zero,show back.1-t.val*speed-(back.1-s.val*speed)=d by
      unfold d;ring,abs_of_pos pos,max_eq_left pos.le]
  have changeN : N (flow s x) - N (flow s back) = 2*d := by
    rw [e,back_travel,back_travel]
    simp [N,d]; ring
  have add (y : Pt) : N (flow s y) = N y + N (dev s y) := by simp [N,flow];ring
  have m : N back = N tip := by norm_num [back,tip,N]
  rw [add,add] at changeN
  linarith [width (dev s x) (dev s back),maximal hx]
theorem distinct (s : Param) : (flow s tip).1 ≠ (flow s tip).2 := by
  rw [travel]
  simp only [tip]
  have z := mul_nonneg s.property.1 positive.le
  linarith
theorem symmetric_test {x y : Pt} (ne : y.1 ≠ y.2)
    (test : q (swap x) y = q x y) : swap x = x := by
  rw [axial,axial] at test
  change (x.2-y.1)^2+(x.2-y.1)*(x.1-y.2)+(x.1-y.2)^2 =
    (x.1-y.1)^2+(x.1-y.1)*(x.2-y.2)+(x.2-y.2)^2 at test
  have eq : (x.1-x.2)*(y.1-y.2) = 0 := by linear_combination test
  have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne))
  exact Prod.ext e.symm e
#print axioms excluded
#print axioms symmetric_test
end D40
end
