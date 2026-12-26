import Lift39
open D30 H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Metric
noncomputable section
namespace D39
def tip : Pt := (1+5/12,1/6)
def speed : ℝ := (√3 - 1)/2
def N (x : Pt) : ℝ := 2*x.1 + x.2

theorem positive : 0 < speed := by
  unfold speed
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
theorem tip_mem : tip ∈ baseTile := by
  refine in_tile.mpr ⟨(1,0),by decide,(5/12,1/6),by norm_num [H,abs_le],?_⟩
  change castZ (1,0) + ((5/12,1/6) : Pt) = tip
  ext <;> norm_num [castZ,tip]
theorem maximal {x : Pt} (hx : x ∈ baseTile) : N x ≤ N tip := by
  obtain ⟨z,hz,a,ha,rfl⟩ := in_tile.mp hx
  have d := (abs_le.mp ha.1).2
  change 2*(castZ z+a).1 + (castZ z+a).2 ≤ N tip
  simp [base] at hz
  rcases hz with rfl|rfl|rfl <;> simp [N,tip,castZ] <;> linarith
theorem travel (t : Param) : flow t tip = (tip.1 + t.val*speed,tip.2) := by
  have a : D30.f (5/12) = 1/2 := by
    rw [D30.f,show 2*π*(5/12)=π-π/6 by ring,sin_pi_sub,sin_pi_div_six]
  have b : D30.f (1/6) = √3 / 2 := by
    rw [D30.f,show 2*π*(1/6)=π/3 by ring,sin_pi_div_three]
  have c : D30.f (5/12 + 1/6) = -(1/2) := by
    rw [D30.f,show 2*π*(5/12+1/6)=π/6+π by ring,sin_add_pi,sin_pi_div_six]
  have h : tip = castZ (1,0) + ((5/12,1/6) : Pt) := by
    ext <;> simp [castZ,tip]
  rw [h,period]
  ext <;> simp only [flow,formula,speed,castZ,Prod.fst_add,Prod.snd_add,a,b,c,
    Int.cast_one,Int.cast_zero] <;> ring

theorem width (x y : Pt) : N x - N y ≤ 3*dist x y := by
  have h1 : |x.1-y.1| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h2 : |x.2-y.2| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  unfold N
  linarith [abs_le.mp h1,abs_le.mp h2]

theorem near_tip (s t : Param) (h : s ≤ t) :
    dist (flow t tip) (flow s tip) = (t.val-s.val)*speed := by
  have z : 0 ≤ (t.val-s.val)*speed := mul_nonneg (sub_nonneg.mpr h) positive.le
  rw [travel,travel,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [sub_self,abs_zero,show tip.1+t.val*speed-(tip.1+s.val*speed)=(t.val-s.val)*speed by ring,
    abs_of_nonneg z,max_eq_left z]

theorem separated (s t : Param) (h : s ≤ t) {x : Pt} (hx : x ∈ baseTile) :
    (t.val-s.val)*speed / 4 ≤ dist (flow t tip) (flow s x) := by
  have tri := dist_triangle (flow s tip) (flow t tip) (flow s x)
  rw [dist_comm (flow s tip) (flow t tip),near_tip s t h] at tri
  have aux := dist_add_add_le (flow s tip) (-(dev s tip)) (flow s x) (-(dev s x))
  rw [dist_neg_neg,show flow s tip + -dev s tip = tip by simp [flow],
    show flow s x + -dev s x = x by simp [flow]] at aux
  have a := quarter_t s tip x
  have w := width (dev s x) (dev s tip)
  rw [dist_comm] at w
  have r : N (flow t tip) = N (flow s tip) + 2*((t.val-s.val)*speed) := by
    rw [travel,travel]
    unfold N
    ring
  have add (y : Pt) : N (flow s y) = N y + N (dev s y) := by
    simp [N,flow];ring
  have g := width (flow t tip) (flow s x)
  rw [r,add,add] at g
  linarith [maximal hx]
theorem bounded_below (s t : Param) (h : s ≤ t) :
    (t.val-s.val)*speed / 4 ≤ hausdorffDist (tile t) (tile s) := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (nonempty t) (nonempty s) (compact t).isBounded (compact s).isBounded
  by_contra! less
  have m : flow t tip ∈ tile t := mem_image_of_mem (warp t) tip_mem
  obtain ⟨_,⟨x,hx,rfl⟩,d⟩ := exists_dist_lt_of_hausdorffDist_lt m less fin
  exact not_lt_of_ge (separated s t h hx) d

theorem time_bound (s t : Param) (x : Pt) :
    dist (flow t x) (flow s x) ≤ 2*|t.val-s.val| := by
  have b : ‖field x‖ ≤ 1/50 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (bound x).1 (bound x).2
  rw [flow,flow,dist_add_left,dev,dev,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100)]
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 100 * |t.val - s.val|)).trans
    (by linarith [abs_nonneg (t.val-s.val)])
theorem bounded_above (s t : Param) :
    hausdorffDist (tile t) (tile s) ≤ 2*|t.val-s.val| := by
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem (warp s) hx,time_bound s t x⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem (warp t) hx,by rw [dist_comm];exact time_bound s t x⟩

theorem quantitative (s t : Param) :
    |t.val-s.val| *speed/4 ≤ hausdorffDist (tile t) (tile s) ∧
    hausdorffDist (tile t) (tile s) ≤ 2*|t.val-s.val| := by
  refine ⟨?_,bounded_above s t⟩
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))]
    exact bounded_below s t h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from h)),hausdorffDist_comm]
    exact bounded_below t s h

theorem different : Function.Injective tile := by
  intro s t e
  have b := (quantitative s t).1
  rw [e] at b
  have k := bounded_above t t
  rw [sub_self,abs_zero] at k
  apply Subtype.ext
  by_contra h
  have p := mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))) positive
  linarith
theorem alternative (t : Param) (p : 0 < t.val) : Alternative (tile t) := by
  apply valid
  rw [←origin]
  exact fun e => (ne_of_gt p) (congrArg Subtype.val (different e))
#print axioms quantitative
#print axioms different
#print axioms alternative
end D39
end
