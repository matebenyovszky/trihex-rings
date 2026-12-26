import Separation39
import Euclid30
import Mathlib.Topology.MetricSpace.Closeds
open H20 D20 D30 P20 M20 Ax30 Set Real Metric TopologicalSpace
noncomputable section
namespace D39
/-- Uniform comparison between the Euclidean metric and the auxiliary axial sup metric. -/
theorem compare (x y : Pt) :
    dist x y ≤ 2*dist (eu x) (eu y) ∧ dist (eu x) (eu y) ≤ 2*dist x y := by
  have E := Ax30.sq x y
  have ex := dist_nonneg (x:=eu x) (y:=eu y)
  have dn := dist_nonneg (x:=x) (y:=y)
  have h1 : |x.1-y.1| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h2 : |x.2-y.2| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  constructor
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    constructor
    · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg ((x.1-y.1)+2*(x.2-y.2)),sq_nonneg (x.1-y.1)]
    · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (2*(x.1-y.1)+(x.2-y.2)),sq_nonneg (x.2-y.2)]
  · have i := (sq_le_sq₀ (abs_nonneg _) dn).mpr h1
    have j := (sq_le_sq₀ (abs_nonneg _) dn).mpr h2
    rw [sq_abs] at i j
    apply (sq_le_sq₀ ex (by positivity)).mp
    nlinarith [sq_nonneg ((x.1-y.1)-(x.2-y.2))]

def path (t : Param) : NonemptyCompacts ℂ :=
  ⟨⟨eu '' tile t,(compact t).image homeo.continuous⟩,(nonempty t).image eu⟩

theorem upper (s t : Param) : dist (path t) (path s) ≤ 4*|t.val-s.val| := by
  change hausdorffDist (eu '' tile t) (eu '' tile s) ≤ _
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,mem_image_of_mem eu (mem_image_of_mem (warp s) hx),?_⟩
    change dist (eu (flow t x)) (eu (flow s x)) ≤ _
    linarith [(compare (flow t x) (flow s x)).2,time_bound s t x]
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,mem_image_of_mem eu (mem_image_of_mem (warp t) hx),?_⟩
    change dist (eu (flow s x)) (eu (flow t x)) ≤ _
    rw [dist_comm]
    linarith [(compare (flow t x) (flow s x)).2,time_bound s t x]
theorem lower_plane (s t : Param) (h : s ≤ t) :
    (t.val-s.val)*speed/8 ≤ dist (path t) (path s) := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (path t).nonempty (path s).nonempty (path t).isCompact.isBounded (path s).isCompact.isBounded
  by_contra! less
  have m : eu (flow t tip) ∈ (path t : Set ℂ) :=
    mem_image_of_mem eu (mem_image_of_mem (warp t) tip_mem)
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,d⟩ :=
    exists_dist_lt_of_hausdorffDist_lt m less fin
  change dist (eu (flow t tip)) (eu (flow s x)) < _ at d
  linarith [separated s t h hx,(compare (flow t tip) (flow s x)).1]

theorem euclidean (s t : Param) :
    |t.val-s.val| * speed/8 ≤ dist (path t) (path s) ∧ dist (path t) (path s) ≤ 4*|t.val-s.val| := by
  refine ⟨?_,upper s t⟩
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))]
    exact lower_plane s t h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from h)),dist_comm]
    exact lower_plane t s h

theorem embedded : Continuous path ∧ Function.Injective path := by
  constructor
  · have l : LipschitzWith 4 path := by
      apply LipschitzWith.of_dist_le_mul
      intro t s
      change dist (path t) (path s) ≤ _ * dist t.val s.val
      rw [Real.dist_eq]
      simpa using upper s t
    exact l.continuous
  · intro s t e
    have h := (euclidean s t).1
    rw [e,dist_self] at h
    apply Subtype.ext
    by_contra n
    have p := mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm n))) positive
    linarith

theorem family113 :
    Continuous path ∧ Function.Injective path ∧ rotations.length = 113 ∧
    ∀ t : Param, 0 < t.val → Alternative (tile t) ∧ ∀ l ∈ rotations, Realizes (tile t) l :=
  ⟨embedded.1,embedded.2,D30.finite.1,fun t ht => ⟨alternative t ht,(family t).2⟩⟩

#print axioms euclidean
#print axioms embedded
#print axioms family113
end D39
end
