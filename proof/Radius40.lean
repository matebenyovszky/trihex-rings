import Plane39
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39
def c : Pt := (1/3,1/3)
def v : Pt := (-1/3,-1/3)
def q (x y : Pt) : ℝ := dist (eu x) (eu y) ^ 2
theorem axial (x y : Pt) :
    q x y = (x.1-y.1)^2+(x.1-y.1)*(x.2-y.2)+(x.2-y.2)^2 :=
  Ax30.sq _ _
theorem vH : v ∈ H := by norm_num [v,H,abs_le]
theorem fixed (t : Param) : dev t v = 0 := by
  have a : D30.f (-1/3 + -1/3) = - D30.f (-1/3) := by
    have h := D30.fperiod (1/3) (-1)
    rw [show -1/3 + -1/3 = ((-1:ℤ):ℝ)+ 1/3 by norm_num,h]
    simp [D30.f,show (-1:ℝ)/3 = -(1/3) by ring]
  ext <;> simp [formula,v,a]

theorem quadratic {a b : ℝ} (pos : 0 < a) (ub : a ≤ 7/5)
    (w : |b| ≤ 21/20) (small : |b| ≤ (16/3)*a) :
    3*a^2 - 8*a + b^2 < 0 := by
  by_cases e : a ≤ 2/3
  · have g := mul_le_mul small w (abs_nonneg _) (by positivity)
    rw [←pow_two, sq_abs] at g
    nlinarith
  · have g := (sq_le_sq₀ (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 21/20)).mpr w
    rw [sq_abs] at g
    nlinarith

theorem single (t : Param) {x : Pt} (hx : x ∈ H) (ne : x ≠ v) :
    q (flow t x) c < 4/3 := by
  let l := x.1+x.2+2/3
  have a := abs_le.mp hx.1
  have b := abs_le.mp hx.2.1
  have L : 0 < l := by
    by_contra! h
    apply ne
    unfold l at h
    ext <;> simp only [v] <;> linarith
  have side : |x.1-x.2| ≤ 3*l := by
    unfold l
    rw [abs_le]
    constructor <;> linarith
  have d : dist x v ≤ 2*l := by
    unfold l
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    simp only [v,abs_le]
    constructor <;> constructor <;> linarith
  have m := quarter_t t x v
  rw [fixed,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at m
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_le] at m
  have sum : |(dev t x).1+(dev t x).2| ≤ l/4 := by
    have e : (dev t x).1+(dev t x).2 = t.val*(D30.f x.2-D30.f x.1) := by
      rw [formula]
      ring
    rw [e,abs_mul,abs_of_nonneg t.property.1]
    have r := D30.fdist x.2 x.1
    rw [abs_sub_comm x.2 x.1] at r
    have k := mul_le_mul t.property.2 r (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)
    linarith
  have s := abs_le.mp sum
  have nx := abs_le.mp (D39.small t x).1
  have ny := abs_le.mp (D39.small t x).2
  have ll : l ≤ 4/3 := by unfold l; linarith
  let y := flow t x
  let u := y.1 + y.2 + 2/3
  have e : u = l + ((dev t x).1 + (dev t x).2) := by simp [u,l,y,flow];ring
  have U : 0 < u := by linarith
  have up : u ≤ 7/5 := by linarith
  have w : |y.1-y.2| ≤ 21/20 := by
    simp only [y,flow,Prod.fst_add,Prod.snd_add,abs_le]
    constructor <;> linarith [abs_le.mp hx.2.2]
  have z : |y.1-y.2| ≤ (16/3)*u := by
    simp only [y,flow,Prod.fst_add,Prod.snd_add,abs_le]
    constructor <;> linarith [abs_le.mp side]
  have result := quadratic U up w z
  change q y c < 4/3
  rw [axial]
  simp only [c]
  unfold u at result
  linarith
#print axioms single
end D40
end
