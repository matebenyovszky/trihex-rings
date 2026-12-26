import Motion20
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting
open H20 M20 D20 Real
noncomputable section
namespace D30
def f (t : ℝ) := sin (2 * π * t)
def field (x : Pt) : Pt :=
  ((f x.2 + f (x.1 + x.2))/100, -(f x.1 + f (x.1 + x.2))/100)
def flow (x : Pt) := x + field x
theorem fbound (a : ℝ) : |f a| ≤ 1 := Real.abs_sin_le_one _
theorem fperiod (a : ℝ) (i : ℤ) : f (i+a) = f a := by
  unfold f
  rw [show 2 * π * (i + a) = 2*π*a + i*(2*π) by ring,Real.sin_add_int_mul_two_pi]

theorem period (x : Pt) (z : Cell) : flow (castZ z + x) = castZ z + flow x := by
  have ff : field (castZ z + x) = field x := by
    simp only [field,castZ,Prod.fst_add,Prod.snd_add,fperiod]
    rw [show (z.1:ℝ)+x.1 + (z.2+x.2) = ((z.1+z.2:ℤ):ℝ)+(x.1+x.2) by push_cast;ring,
      fperiod]
  rw [flow,ff,add_assoc];rfl

theorem rotate (x : Pt) : flow (turn x) = turn (flow x) := by
  have neg : f (-x.2) = -f x.2 := by simp [f]
  have z : -x.2 + (x.1 + x.2) = x.1 := by ring
  ext <;> simp [flow,field,turn,z,neg] <;> ring

theorem bound (x : Pt) : |(field x).1| ≤ 1/50 ∧ |(field x).2| ≤ 1/50 := by
  have a := abs_le.mp (fbound x.1)
  have b := abs_le.mp (fbound x.2)
  have c := abs_le.mp (fbound (x.1+x.2))
  simp only [field,abs_le]
  constructor <;> constructor <;> linarith

theorem fdist (a b : ℝ) : |f a - f b| ≤ 8*|a-b| := by
  apply (Real.abs_sin_sub_sin_le _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem half (x y : Pt) : dist (field x) (field y) ≤ (1/2) * dist x y := by
  have h1 : |x.1-y.1| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h2 : |x.2-y.2| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  have s : |x.1+x.2-(y.1+y.2)| ≤ 2*dist x y := by
    rw [show x.1+x.2-(y.1+y.2)=(x.1-y.1)+(x.2-y.2) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have a := abs_le.mp (fdist x.1 y.1)
  have b := abs_le.mp (fdist x.2 y.2)
  have c := abs_le.mp (fdist (x.1+x.2) (y.1+y.2))
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  simp only [field,abs_le]
  constructor <;> constructor <;> linarith [dist_nonneg (x:=x) (y:=y)]

theorem lower (x y : Pt) : dist x y ≤ 2*dist (flow x) (flow y) := by
  have a := dist_add_add_le (flow x) (-(field x)) (flow y) (-(field y))
  rw [dist_neg_neg,show flow x + -field x = x by simp [flow],
    show flow y + -field y = y by simp [flow]] at a
  linarith [half x y]

theorem bij : Function.Bijective flow := by
  constructor
  · intro x y h
    have d := lower x y
    rw [h,dist_self] at d
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  · intro y
    let T := fun x => y - field x
    have contr : ContractingWith (1/2) T := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      simp only [T,dist_sub_left]
      simpa using half x z
    let p := ContractingWith.fixedPoint T contr
    have e : y - field p = p := contr.fixedPoint_isFixedPt
    exact ⟨p,(sub_eq_iff_eq_add.mp e).symm⟩

def warp : Pt ≃ₜ Pt :=
  let e := Equiv.ofBijective flow bij
  { toEquiv := e
    continuous_toFun := by
      change Continuous flow
      unfold flow field f
      fun_prop
    continuous_invFun := by
      have h : LipschitzWith 2 e.symm := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        have l : dist (e.symm x) (e.symm y) ≤ 2*dist (e (e.symm x)) (e (e.symm y)) :=
          lower _ _
        simpa using l
      exact h.continuous }

theorem commute (p : Pose) (hp : p.1 < 6) (x : Pt) :
    warp (mapP p x) = mapP p (warp x) := by
  have h (k : ℕ) : flow (spin k x) = spin k (flow x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change flow (turn (spin k x)) = turn (spin k (flow x))
      rw [rotate,ih]
  change flow (castZ p.2 + orient p.1 x) = castZ p.2 + orient p.1 (flow x)
  rw [period]
  simp [orient,show p.1 % 12 < 6 by omega,h]

theorem displaced : 3 < 2*(warp (1+5/12,1/6)).1 + (warp (1+5/12,1/6)).2 := by
  have a : f (5/12) = 1/2 := by
    rw [f,show 2*π*(5/12)=π-π/6 by ring,sin_pi_sub,sin_pi_div_six]
  have b : f (1/6) = √3 / 2 := by
    rw [f,show 2*π*(1/6)=π/3 by ring,sin_pi_div_three]
  have c : f (5/12 + 1/6) = -(1/2) := by
    rw [f,show 2*π*(5/12+1/6)=π/6+π by ring,sin_add_pi,sin_pi_div_six]
  have h : (1+5/12,1/6) = castZ (1,0) + ((5/12,1/6) : Pt) := by
    ext <;> simp [castZ]
  change 3 < 2*(flow _).1 + (flow _).2
  rw [h,period]
  simp only [flow,field,castZ,Prod.fst_add,Prod.snd_add,a,b,c,Int.cast_one,Int.cast_zero]
  have y : 1 < Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith
#print axioms warp
#print axioms commute
#print axioms displaced
end D30
end
