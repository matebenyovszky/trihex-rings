import Containment40
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Ax30 Topology
noncomputable section
namespace D41
open D39

/-- A continuous size function comparable to the norm and homogeneous under nonnegative scaling. -/
structure Gauge (g : Pt → ℝ) : Prop where
  cont : Continuous g
  scale : ∀ r : ℝ, 0 ≤ r → ∀ x, g (r • x) = r * g x
  bound : ∀ x, ‖x‖ ≤ 4 * g x

theorem Gauge.zero {g : Pt → ℝ} (h : Gauge g) : g 0 = 0 := by
  simpa using h.scale 0 le_rfl 0
theorem Gauge.pos {g : Pt → ℝ} (h : Gauge g) {x : Pt} (n : x ≠ 0) : 0 < g x := by
  linarith [h.bound x,norm_pos_iff.mpr n]
theorem Gauge.nonneg {g : Pt → ℝ} (h : Gauge g) (x : Pt) : 0 ≤ g x := by
  linarith [h.bound x,norm_nonneg x]

def radial (f g : Pt → ℝ) (x : Pt) : Pt := (f x / g x) • x
theorem size {f g : Pt → ℝ} (hf : Gauge f) (hg : Gauge g) (x : Pt) : g (radial f g x) = f x := by
  rw [radial,hg.scale _ (div_nonneg (hf.nonneg x) (hg.nonneg x))]
  by_cases h : x = 0
  · subst x; rw [hf.zero,hg.zero]; simp
  · exact div_mul_cancel₀ _ (hg.pos h).ne'
theorem undo {f g : Pt → ℝ} (hf : Gauge f) (hg : Gauge g) (x : Pt) :
    radial g f (radial f g x) = x := by
  by_cases h : x = 0
  · subst x; simp [radial]
  · have a := (hf.pos h).ne'
    have b := (hg.pos h).ne'
    have e : f (radial f g x) = f x / g x * f x :=
      hf.scale _ (div_nonneg (hf.nonneg x) (hg.nonneg x)) x
    rw [radial,size hf hg,e,radial,smul_smul]
    have : f x / (f x / g x * f x) * (f x / g x) = 1 := by field_simp
    rw [this,one_smul]
theorem radial_cont {f g : Pt → ℝ} (hf : Gauge f) (hg : Gauge g) : Continuous (radial f g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    have z : radial f g 0 = 0 := by simp [radial]
    rw [ContinuousAt,z]
    apply squeeze_zero_norm (a := fun y => 4 * f y)
    · intro y
      simpa only [size hf hg] using hg.bound (radial f g y)
    · have c : Continuous (fun y => 4 * f y) := continuous_const.mul hf.cont
      simpa [hf.zero] using c.tendsto 0
  · exact (hf.cont.continuousAt.div hg.cont.continuousAt (hg.pos h).ne').smul continuousAt_id
def rescale {f g : Pt → ℝ} (hf : Gauge f) (hg : Gauge g) : Pt ≃ₜ Pt where
  toFun := radial f g
  invFun := radial g f
  left_inv := undo hf hg
  right_inv := undo hg hf
  continuous_toFun := radial_cont hf hg
  continuous_invFun := radial_cont hg hf

def wedge (p q r : ℝ) := max (max (-p/2) (q/2)) (max (max p (-q)) |r|)
/-- Size function of the trihex seen from the common vertex of its three cells. -/
def tri (x : Pt) : ℝ :=
  min (wedge (2*x.1+x.2) (-(x.1+2*x.2)) (x.2-x.1))
    (min (wedge (-(x.1+2*x.2)) (x.2-x.1) (2*x.1+x.2))
      (wedge (x.2-x.1) (2*x.1+x.2) (-(x.1+2*x.2))))
theorem wedge_scale (s p q r : ℝ) (h : 0 ≤ s) : wedge (s*p) (s*q) (s*r) = s * wedge p q r := by
  unfold wedge
  rw [mul_max_of_nonneg _ _ h,mul_max_of_nonneg _ _ h,mul_max_of_nonneg _ _ h,
    mul_max_of_nonneg _ _ h,abs_mul,abs_of_nonneg h]
  congr 2 <;> ring_nf
theorem wedge_le (p q r a : ℝ) : wedge p q r ≤ a ↔
    -p/2 ≤ a ∧ q/2 ≤ a ∧ p ≤ a ∧ -q ≤ a ∧ -a ≤ r ∧ r ≤ a := by
  simp only [wedge,max_le_iff,abs_le]; tauto

theorem tri_gauge : Gauge tri := by
  refine ⟨by unfold tri wedge; fun_prop,?_,?_⟩
  · intro r hr x
    unfold tri
    rw [mul_min_of_nonneg _ _ hr,mul_min_of_nonneg _ _ hr,←wedge_scale _ _ _ _ hr,
      ←wedge_scale _ _ _ _ hr,←wedge_scale _ _ _ _ hr]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    congr 1
    · congr 1 <;> ring
    · congr 1 <;> congr 1 <;> ring
  · intro x
    have key : ∀ a, tri x ≤ a → ‖x‖ ≤ 4*a := by
      intro a h
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
      unfold tri at h
      rcases min_le_iff.mp h with h|h
      · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (wedge_le _ _ _ _).mp h
        constructor <;> constructor <;> linarith
      rcases min_le_iff.mp h with h|h
      all_goals
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (wedge_le _ _ _ _).mp h
        constructor <;> constructor <;> linarith
    exact key _ le_rfl

theorem disk_gauge : Gauge (fun x => ‖eu x‖) := by
  have z : eu 0 = 0 := by apply Complex.ext <;> simp [eu]
  refine ⟨homeo.continuous.norm,?_,?_⟩
  · intro r hr x
    have e : eu (r • x) = (r:ℂ) * eu x := by
      apply Complex.ext <;> simp [eu] <;> ring
    change ‖eu (r • x)‖ = r * ‖eu x‖
    rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  · intro x
    have h := (compare x 0).1
    rw [z,dist_zero_right,dist_zero_right] at h
    change ‖x‖ ≤ 4*‖eu x‖
    linarith [norm_nonneg (eu x)]

set_option maxHeartbeats 4000000 in
theorem in_tri (x : Pt) : x ∈ D30.baseTile ↔ tri (x - D40.c) ≤ 1 := by
  have m (z : Cell) : x ∈ cell z H ↔ x - castZ z ∈ H := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      change castZ z + a - castZ z ∈ H
      rwa [add_sub_cancel_left]
    · intro h
      exact ⟨_,h,by change castZ z + (x - castZ z) = x; abel⟩
  have e : x ∈ D30.baseTile ↔ x - castZ (0,0) ∈ H ∨ x - castZ (1,0) ∈ H ∨ x - castZ (0,1) ∈ H := by
    rw [D30.in_tile]
    simp only [Enum20.base,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,m]
  rw [e]
  simp only [tri,min_le_iff,wedge_le,H,mem_ofPred_eq,abs_le,castZ,D40.c,Prod.fst_sub,Prod.snd_sub]
  push_cast
  constructor
  · rintro (⟨⟨a,b⟩,⟨c,d⟩,f,g⟩|⟨⟨a,b⟩,⟨c,d⟩,f,g⟩|⟨⟨a,b⟩,⟨c,d⟩,f,g⟩)
    · left; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · right; right; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · right; left; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · intro h
    rcases le_total (2*x.1+x.2) 1 with p|p <;> rcases le_total (x.1+2*x.2) 1 with q|q <;>
      rcases le_total x.1 x.2 with r|r <;> rcases h with h|h|h <;> obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h <;>
      first
      | (left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
      | (right; left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
      | (right; right; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)

/-- Each member of the family is a closed topological disk, by a homeomorphism of the plane. -/
theorem disk (t : Param) :
    ∃ e : ℂ ≃ₜ ℂ, e '' (path t : Set ℂ) = Metric.closedBall 0 1 := by
  let s : Pt ≃ₜ Pt := (Homeomorph.addRight (-D40.c)).trans (rescale tri_gauge disk_gauge)
  have hs (x : Pt) : ‖eu (s x)‖ = tri (x - D40.c) := by
    have h := size tri_gauge disk_gauge (x - D40.c)
    rw [sub_eq_add_neg] at h ⊢
    exact h
  refine ⟨(homeo.symm.trans (warp t).symm).trans (s.trans homeo),?_⟩
  have im : (path t : Set ℂ) = ((warp t).trans homeo) '' D30.baseTile := by
    change eu '' (warp t '' D30.baseTile) = _
    rw [image_image]; rfl
  rw [im,image_image]
  have simp1 (x : Pt) : ((homeo.symm.trans (warp t).symm).trans (s.trans homeo))
      (((warp t).trans homeo) x) = eu (s x) := by
    change eu (s ((warp t).symm (homeo.symm (homeo (warp t x))))) = _
    rw [homeo.symm_apply_apply,(warp t).symm_apply_apply]
  simp only [simp1]
  ext z
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hs]; exact (in_tri x).mp hx
  · intro hz
    have r : eu (s (s.symm (ax z))) = z := by rw [s.apply_symm_apply,Ax30.right]
    exact ⟨s.symm (ax z),(in_tri _).mpr (by rw [←hs,r]; exact hz),r⟩
#print axioms disk
end D41
end
