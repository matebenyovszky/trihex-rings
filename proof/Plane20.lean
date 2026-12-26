import Motion20
import Geometry14
open H20 D20 Set TwoPoint M20
noncomputable section
namespace P20
abbrev Period := {z : Z // phase z = 0}
def translates (S : Set Pt) (v : Period) := cell v.val S
def Support (S : Set Pt) := ∀ y ∈ S, ∃ w ∈ W, y ∈ cell w H
def points (S : Set Pt) (L : List Pose) : Set Pt :=
  ⋃ p ∈ (L.toFinset : Set Pose), mapP p '' S
def packing (S : Set Pt) (P : List Pose) :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior (mapP p '' S)) (interior (mapP q '' S))
def Realizes (S : Set Pt) (l : Patch) :=
  packing S (allP l) ∧ points S l.1 ⊆ interior (points S (allP l))
def Forces (l : Patch) := ∀ S : Set Pt, IsCompact S → (interior S).Nonempty →
  Support S → Realizes S l → Tiling (translates S)
theorem point {S : Set Pt} {L : List Pose} {x : Pt} :
    x ∈ points S L ↔ ∃ p ∈ L, x ∈ mapP p '' S := by
  simp [points]
theorem cl {S : Set Pt} (K : IsCompact S) (L : List Pose) : IsClosed (points S L) :=
  (L.toFinset.finite_toSet).isClosed_biUnion (fun p _ => (K.image (mapP p).continuous).isClosed)
theorem lf {S : Set Pt} (K : IsCompact S) : LocallyFinite (translates S) := by
  intro x
  let B := Metric.closedBall x 1
  refine ⟨B,Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1),?_⟩
  have E : Topology.IsClosedEmbedding castZ :=
    Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
  have h : IsCompact ((fun p : Pt × Pt => p.1-p.2) '' (B ×ˢ S)) :=
    ((isCompact_closedBall x 1).prod K).image (continuous_fst.sub continuous_snd)
  have f := (E.isCompact_preimage h).finite ⟨by infer_instance⟩
  apply (f.preimage (injOn_subtype_val (p := fun z : Z => phase z = 0))).subset
  intro z hz
  obtain ⟨y,⟨a,ha,eq⟩,hb⟩ := hz
  change castZ z.val + a = y at eq
  exact ⟨(y,a),⟨hb,ha⟩,by change y-a=castZ z.val; rw [← eq,add_sub_cancel_right]⟩
open scoped Classical in
def bits (S : Set Pt) (x : Pt) (j : Nat) := decide (mapP (col j) x ∈ S)
theorem bit {S : Set Pt} {x : Pt} {j : Nat} : bits S x j = true ↔ mapP (col j) x ∈ S := by
  classical
  simp [bits]
theorem tr {j : Nat} (h : (col j).1=0) (x : Pt) :
    mapP (col j) x = castZ (col j).2 + x := by
  change castZ (col j).2 + orient (col j).1 x = _
  rw [h]; rfl
theorem phaseRow {t : Cert19.Table} (h : phaseOK t = true) (z : Z) :
    ∃ r ∈ t.phases, (∀ j ∈ r, (col j).1 = 0 ∧ phase (col j).2 = phase z) ∧
     ∀ w ∈ W, phase w = phase z → ∃ j ∈ r, col j = (0,w) := by
  have a : phase z ∈ ([0,1,2] : List Int) := by simp [phase]; omega
  obtain ⟨r,hr,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ a)
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨r,hr,?_,?_⟩
  · intro j hj
    simpa using List.all_eq_true.mp c j hj
  · intro w hw e
    simpa [e] using List.all_eq_true.mp d w hw
theorem one {S : Set Pt} {t : Cert19.Table} {x : Pt} (hx : x ∈ J)
    (env : Support S) (h : phaseOK t = true) (c : Cert19.conclusion t)
    (a : Cert19.legal t (bits S x)) (z : Z) :
    ∃! v, castZ z + x ∈ translates S v := by
  obtain ⟨r,hr,g,b⟩ := phaseRow h z
  obtain ⟨⟨i,hi,bi⟩,am⟩ := c (bits S x) a r hr
  have hw := (g i hi).2
  have hz : phase (z-(col i).2) = 0 := by
    simp only [phase,Prod.fst_sub,Prod.snd_sub] at hw ⊢
    omega
  refine ⟨⟨_,hz⟩,?_,?_⟩
  · have u := bit.mp bi
    rw [tr (g i hi).1] at u
    refine ⟨_,u,?_⟩
    change castZ (z-(col i).2) + (castZ (col i).2+x) = _
    rw [cast_sub,← add_assoc,sub_add_cancel]
  · rintro ⟨v,hv⟩ ⟨y,hy,eq⟩
    change castZ v + y = castZ z + x at eq
    have e : castZ (z-v) + x = y := by
      rw [cast_sub,sub_eq_neg_add,add_assoc,← eq,neg_add_cancel_left]
    obtain ⟨w,ww,mem⟩ := env y hy
    have ew : z-v = w := M20.unique hx (e.symm ▸ mem)
    subst w
    have ph : phase (z-v) = phase z := by
      simp only [phase,Prod.fst_sub,Prod.snd_sub] at hv ⊢
      omega
    obtain ⟨j,hj,ej⟩ := b _ ww ph
    have bj : bits S x j = true := by
      apply bit.mpr
      rw [tr (g j hj).1,ej]
      exact e.symm ▸ hy
    have ij : i = j := by
      rcases lt_trichotomy i j with l|l|l
      · exact False.elim (Bool.noConfusion (bj.symm.trans (am i hi j hj l bi)))
      · exact l
      · exact False.elim (Bool.noConfusion (bi.symm.trans (am j hj i hi l bj)))
    apply Subtype.ext
    change v = z-(col i).2
    rw [ij,ej]
    exact (sub_sub_cancel z v).symm

def avoidance (S : Set Pt) (t : Cert19.Table) : Set Pt :=
  ⋂ i : ↥((t.clashes.map Prod.fst ++ t.clashes.map Prod.snd).toFinset),
    (frontier (mapP (col i.val) ⁻¹' S))ᶜ
theorem finish {S : Set Pt} {t : Cert19.Table}
    (K : IsCompact S) (env : Support S) (h : phaseOK t = true) (c : Cert19.conclusion t)
    (law : ∀ x ∈ J, x ∈ avoidance S t → Cert19.legal t (bits S x)) : Tiling (translates S) := by
  have dense : Dense (avoidance S t) :=
    TwoPoint.avoid _ (fun i => K.isClosed.preimage (mapP (col i.val)).continuous)
  let G := ⋃ z : Cell, (fun x => castZ z + x) '' (J ∩ avoidance S t)
  have dg : Dense G := by
    intro x
    apply closure_minimal _ isClosed_closure (denseJ x)
    intro y hy
    obtain ⟨z,u,hu,rfl⟩ := mem_iUnion.mp hy
    have k : u ∈ closure (J ∩ avoidance S t) := openJ.inter_closure ⟨hu,dense u⟩
    exact closure_mono (subset_iUnion (fun z : Cell => (fun a => castZ z + a) '' (J ∩ avoidance S t)) z)
      (image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨u,k,rfl⟩)
  apply TwoPoint.globalize dg (lf K) (fun v => (K.image (shift v.val).continuous).isClosed)
  intro x hx
  obtain ⟨z,u,⟨hu,hg⟩,rfl⟩ := mem_iUnion.mp hx
  exact one hu env h c (law u hu hg) z
end P20
