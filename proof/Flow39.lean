import Example30
import Mathlib.Topology.MetricSpace.HausdorffDistance
open D30 H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real
noncomputable section
namespace D39
abbrev Param := ↥(Set.Icc (0:ℝ) (1/100))
def dev (t : Param) (x : Pt) : Pt := (100*t.val) • field x
def flow (t : Param) (x : Pt) := x + dev t x
theorem coefficients (t : Param) : 0 ≤ 100*t.val ∧ 100*t.val ≤ 1 := by
  obtain ⟨a,b⟩ := t.property
  constructor <;> linarith
theorem formula (t : Param) (x : Pt) :
    dev t x = (t.val*(D30.f x.2 + D30.f (x.1+x.2)), -t.val*(D30.f x.1 + D30.f (x.1+x.2))) := by
  ext <;> simp [dev,field] <;> ring
theorem continuous_family : Continuous (fun p : Param × Pt => flow p.1 p.2) := by
  unfold flow dev field D30.f
  fun_prop
theorem period (t : Param) (x : Pt) (z : Cell) :
    flow t (castZ z + x) = castZ z + flow t x := by
  have p := D30.period x z
  unfold D30.flow at p
  rw [←add_assoc] at p
  have e := add_left_cancel p
  unfold flow dev
  rw [e,add_assoc]
theorem rotate (t : Param) (x : Pt) : flow t (turn x) = turn (flow t x) := by
  have neg : D30.f (-x.2) = -D30.f x.2 := by simp [D30.f]
  have z : -x.2 + (x.1 + x.2) = x.1 := by ring
  ext <;> simp [flow,formula,turn,z,neg] <;> ring
theorem small (t : Param) (x : Pt) : |(dev t x).1| ≤ 1/50 ∧ |(dev t x).2| ≤ 1/50 := by
  have c := coefficients t
  simp only [dev,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg c.1]
  constructor
  · exact (mul_le_of_le_one_left (abs_nonneg _) c.2).trans (bound x).1
  · exact (mul_le_of_le_one_left (abs_nonneg _) c.2).trans (bound x).2

theorem quarter (x y : Pt) : dist (field x) (field y) ≤ (1/4) * dist x y := by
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


theorem quarter_t (t : Param) (x y : Pt) : dist (dev t x) (dev t y) ≤ (1/4) * dist x y := by
  have c := coefficients t
  unfold dev
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg c.1,←dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg c.2).trans (quarter x y)
theorem lower (t : Param) (x y : Pt) : dist x y ≤ 2*dist (flow t x) (flow t y) := by
  have a := dist_add_add_le (flow t x) (-(dev t x)) (flow t y) (-(dev t y))
  rw [dist_neg_neg,show flow t x + -dev t x = x by simp [flow],
    show flow t y + -dev t y = y by simp [flow]] at a
  linarith [quarter_t t x y, dist_nonneg (x:=x) (y:=y)]

theorem bij (t : Param) : Function.Bijective (flow t) := by
  constructor
  · intro x y h
    have d := lower t x y
    rw [h,dist_self] at d
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  · intro y
    let T := fun x => y - dev t x
    have contr : ContractingWith (1/2) T := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      simp only [T,dist_sub_left]
      simpa using (show dist (dev t x) (dev t z) ≤ (1/2)*dist x z by linarith [quarter_t t x z,dist_nonneg (x:=x) (y:=z)])
    let p := ContractingWith.fixedPoint T contr
    have e : y - dev t p = p := contr.fixedPoint_isFixedPt
    exact ⟨p,(sub_eq_iff_eq_add.mp e).symm⟩

def warp (t : Param) : Pt ≃ₜ Pt :=
  let e := Equiv.ofBijective (flow t) (bij t)
  { toEquiv := e
    continuous_toFun := by
      change Continuous (flow t)
      unfold flow dev field D30.f
      fun_prop
    continuous_invFun := by
      have h : LipschitzWith 2 e.symm := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        have l : dist (e.symm x) (e.symm y) ≤ 2*dist (e (e.symm x)) (e (e.symm y)) :=
          lower t _ _
        simpa using l
      exact h.continuous }

theorem commute (t : Param) (p : Pose) (hp : p.1 < 6) (x : Pt) :
    warp t (mapP p x) = mapP p (warp t x) := by
  have h (k : ℕ) : flow t (spin k x) = spin k (flow t x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change flow t (turn (spin k x)) = turn (spin k (flow t x))
      rw [rotate,ih]
  change flow t (castZ p.2 + orient p.1 x) = castZ p.2 + orient p.1 (flow t x)
  rw [period]
  simp [orient,show p.1 % 12 < 6 by omega,h]


#print axioms continuous_family
#print axioms warp
#print axioms commute
end D39
end
