import Motion20
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
open H20 M20 D20
noncomputable section
namespace Ax30
def eu (x : Pt) : ℂ := ⟨x.1 + x.2 / 2, Real.sqrt 3 * x.2 / 2⟩
def ax (z : ℂ) : Pt := (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)
theorem pos : Real.sqrt 3 ≠ 0 := by positivity
theorem left (x : Pt) : ax (eu x) = x := by
  ext <;> simp only [ax,eu] <;> field_simp [pos]
  ring
theorem right (z : ℂ) : eu (ax z) = z := by
  apply Complex.ext <;> simp only [ax,eu] <;> field_simp [pos]
  ring
def homeo : Pt ≃ₜ ℂ where
  toFun := eu
  invFun := ax
  left_inv := left
  right_inv := right
  continuous_toFun := by
    have e : eu = fun x : Pt => ((x.1 + x.2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 3 * x.2 / 2 : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [eu]
    rw [e]; fun_prop
  continuous_invFun := by unfold ax; fun_prop

theorem sq (x y : Pt) :
    dist (eu x) (eu y) ^ 2 = (x.1-y.1)^2 + (x.1-y.1)*(x.2-y.2) + (x.2-y.2)^2 := by
  rw [dist_eq_norm,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,eu]
  linear_combination ((x.2-y.2)^2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem spin_dist (k : ℕ) (x y : Pt) :
    dist (eu (spin k x)) (eu (spin k y)) ^ 2 = dist (eu x) (eu y) ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, sq,sq]
    simp [spin,turn]
    ring

theorem preserve (p : Pose) (x y : Pt) :
    dist (eu (mapP p x)) (eu (mapP p y)) = dist (eu x) (eu y) := by
  have a : dist (eu (mapP p x)) (eu (mapP p y)) ^ 2 =
      dist (eu (orient p.1 x)) (eu (orient p.1 y)) ^ 2 := by
    change dist (eu (castZ p.2 + orient p.1 x)) (eu (castZ p.2 + orient p.1 y)) ^ 2 = _
    rw [sq,sq]
    simp
  have b : dist (eu (orient p.1 x)) (eu (orient p.1 y)) ^ 2 = dist (eu x) (eu y) ^ 2 := by
    simp only [orient,Homeomorph.trans_apply,spin_dist]
    split
    · rfl
    · rw [sq,sq]
      simp [swap]
      ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (a.trans b)

def motion (p : Pose) : ℂ ≃ᵢ ℂ where
  toEquiv := (homeo.symm.trans ((mapP p).trans homeo)).toEquiv
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (eu (mapP p (ax x))) (eu (mapP p (ax y))) = _
    rw [preserve,right,right]
theorem conjugates (p : Pose) (x : Pt) :
    motion p (eu x) = eu (mapP p x) := by
  change eu (mapP p (ax (eu x))) = _
  rw [left]
def sixth : ℂ := ⟨1/2,Real.sqrt 3/2⟩
theorem turn_formula (x : Pt) : eu (turn x) = sixth * eu x := by
  apply Complex.ext <;> simp [eu,turn,sixth]
  · linear_combination (x.2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring
theorem swap_formula (x : Pt) : eu (swap x) = sixth * star (eu x) := by
  apply Complex.ext <;> simp [eu,swap,sixth]
  · linear_combination (-x.2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring
#print axioms turn_formula
#print axioms swap_formula
#print axioms motion
#print axioms conjugates
end Ax30
end
