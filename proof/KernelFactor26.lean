import KernelRigidity26
open R26Kernel H20 D20 Set P20 M20 Enum20 TwoPoint
namespace R26
noncomputable section

def motif (S : Set Pt) (q : Pt) : Prop := ∀ z : Cell, castZ z + q ∈ interior S ↔ z ∈ B

def seed (S : Set Pt) := {q : Pt | motif S q ∧ motif S (turn q) ∧
  motif S (turn (turn q)) ∧ motif S (turn (turn (turn q))) ∧
  motif S (turn (turn (turn (turn q)))) ∧ motif S (turn (turn (turn (turn (turn q)))))}

theorem cycle (q : Pt) : turn (turn (turn (turn (turn (turn q))))) = q := by
  ext <;> simp [turn]

theorem turn_seed (S : Set Pt) : turn '' seed S = seed S := by
  ext q
  have mem : q ∈ turn '' seed S ↔ turn.symm q ∈ seed S := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro h
      exact ⟨_,h,turn.apply_symm_apply q⟩
  rw [mem]
  have h : turn.symm q = turn (turn (turn (turn (turn q)))) :=
    turn.injective ((turn.apply_symm_apply q).trans (cycle q).symm)
  simp only [seed,mem_ofPred_eq,turn.apply_symm_apply]
  rw [h]
  tauto

theorem seed_dense {l : Patch} {S : Set Pt} (prof : Profiles l S) : Wall23.many (seed S) := by
  obtain ⟨X,d,_,hs⟩ := prof
  intro x
  apply closure_mono _ (d x)
  intro y hy
  obtain ⟨z,a,ha,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨u,_,v,_,_,law⟩ := hs a ha
  have m : castZ u + a ∈ seed S :=
    ⟨law 0 (by decide),law 1 (by decide),law 2 (by decide),law 3 (by decide),
      law 4 (by decide),law 5 (by decide)⟩
  exact mem_iUnion.mpr ⟨z-u,_,m,by simp [cast_sub,←add_assoc]⟩

theorem seed_hit {S : Set Pt} {b : Cell} (hb : b ∈ B) :
    cell b (closure (seed S)) ⊆ closure (interior S) := by
  apply Subset.trans (image_closure_subset_closure_image (shift b).continuous)
  exact closure_mono (image_subset_iff.mpr (fun _ h => (h.1 b).mpr hb))

theorem seed_miss {S : Set Pt} {v : Pt} (hv : v ∈ closure (seed S)) {b : Cell}
    (m : castZ b + v ∈ interior S) : b ∈ B := by
  have op : IsOpen ((shift b) ⁻¹' interior S) := isOpen_interior.preimage (shift b).continuous
  obtain ⟨x,hx,hs⟩ := mem_closure_iff.mp hv _ op (show v ∈ (shift b) ⁻¹' interior S from m)
  exact (hs.1 b).mp hx

theorem seed_lf {F : Set Pt} (K : IsCompact F) : LocallyFinite (fun z : Cell => cell z F) := by
  intro x
  let A := Metric.closedBall x 1
  refine ⟨A,Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1),?_⟩
  have E : Topology.IsClosedEmbedding castZ :=
    Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
  have h : IsCompact ((fun p : Pt × Pt => p.1-p.2) '' (A ×ˢ F)) :=
    ((isCompact_closedBall x 1).prod K).image (continuous_fst.sub continuous_snd)
  apply ((E.isCompact_preimage h).finite ⟨by infer_instance⟩).subset
  intro z hz
  obtain ⟨y,⟨a,ha,eq⟩,hb⟩ := hz
  change castZ z + a = y at eq
  exact ⟨(y,a),⟨hb,ha⟩,by change y-a=castZ z; rw [← eq,add_sub_cancel_right]⟩

theorem shift_bound {v : Cell} (h : ∀ b ∈ B, b + v ∈ B) : v = 0 := by
  obtain ⟨a,b⟩ := v
  have h0 := h (0,0) (by simp [B,base])
  have h1 := h (1,0) (by simp [B,base])
  have h2 := h (0,1) (by simp [B,base])
  simp [B,base,Prod.mk_add_mk] at h0 h1 h2
  ext <;> simp <;> omega

theorem factor {l : Patch} {S : Set Pt} (prof : Profiles l S) (K : IsCompact S) :
    ∃ F : Set Pt, IsCompact F ∧ turn '' F = F ∧ Tiling (fun z : Cell => cell z F) ∧
      closure (interior S) = ⋃ b ∈ B, cell b F := by
  let F := closure (seed S)
  have fin : B.Finite := List.finite_toSet Enum20.base
  have d := seed_dense prof
  have cf : IsCompact F := by
    refine K.of_isClosed_subset isClosed_closure (closure_minimal ?_ K.isClosed)
    intro q hq
    have m := (hq.1 0).mpr (show (0:Cell) ∈ B from List.mem_cons_self)
    exact interior_subset (by simpa using m)
  have cl (z : Cell) : IsClosed (cell z F) := (shift z).isClosedMap _ isClosed_closure
  refine ⟨F,cf,?_,?_,?_⟩
  · exact (turn.image_closure (seed S)).trans (congrArg closure (turn_seed S))
  · apply TwoPoint.globalize d (seed_lf cf) cl
    intro x hx
    obtain ⟨z,q,hq,rfl⟩ := mem_iUnion.mp hx
    refine ⟨z,⟨q,subset_closure hq,rfl⟩,?_⟩
    rintro w ⟨u,hu,eq⟩
    change castZ w + u = castZ z + q at eq
    apply sub_eq_zero.mp
    apply shift_bound
    intro b hb
    apply seed_miss hu
    change castZ (b + (w - z)) + u ∈ interior S
    rw [cast_add,cast_sub,add_assoc,sub_eq_neg_add,add_assoc,eq,neg_add_cancel_left]
    exact (hq.1 b).mpr hb
  · apply Subset.antisymm
    · apply TwoPoint.sector isOpen_interior d (fin.isClosed_biUnion (fun b _ => cl b))
      rintro x ⟨hi,hx⟩
      obtain ⟨z,q,hq,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨z,(hq.1 z).mp hi,q,subset_closure hq,rfl⟩
    · intro x hx
      obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
      exact seed_hit hb hx
#print axioms factor
end
end R26
namespace Declarative
open R26
theorem factorization {l₁ l₂ l₃ : Patch}
    (h₁ : ring root l₁) (h₂ : ring l₁ l₂) (h₃ : ring l₂ l₃)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l₃) :
    ∃ F : Set Pt, IsCompact F ∧ turn '' F = F ∧ Tiling (fun z : Cell => cell z F) ∧
      closure (interior S) = ⋃ b ∈ B, cell b F :=
  factor (profiles h₁ h₂ h₃ S K non support physical) K
#print axioms factorization
end Declarative


