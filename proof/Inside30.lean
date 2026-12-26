import Local30
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set
namespace D30
noncomputable section

theorem protected_interior (x : Pt) (meet : ∀ z : Cell, x ∈ cell z H → z ∈ base) :
    x ∈ interior baseTile := by
  let T (a : Cell) := if a ∈ base then (∅ : Set Pt) else cell a H
  have lf : LocallyFinite T := by
    apply (R26.seed_lf compactH).subset
    intro i
    unfold T
    split <;> simp
  have cl : IsClosed (⋃ a, T a) := lf.isClosed_iUnion (fun i => by
    unfold T
    split
    · exact isClosed_empty
    · exact (shift i).isClosedMap _ closedH)
  have inside : (⋂ a, (T a)ᶜ) ⊆ baseTile := by
    intro y hy
    obtain ⟨a,ha⟩ := coverH y
    have mem : y ∈ cell a H := ⟨_,ha,by change castZ a + (y-castZ a) = y; abel⟩
    by_cases inl : a ∈ base
    · exact in_tile.mpr ⟨_,inl,mem⟩
    · exact False.elim ((mem_iInter.mp hy a) (by simpa [T,inl] using mem))
  rw [← compl_iUnion] at inside
  apply interior_maximal inside cl.isOpen_compl
  intro contact
  obtain ⟨a,ha⟩ := mem_iUnion.mp contact
  by_cases inl : a ∈ base
  · simp [T,inl] at ha
  exact inl (meet a (by simpa [T,inl] using ha))

theorem openCell {z : Cell} (hz : z ∈ base) : cell z J ⊆ interior baseTile :=
  interior_maximal (by
    rintro y ⟨x,hx,rfl⟩
    exact in_tile.mpr ⟨z,hz,x,JH hx,rfl⟩) ((shift z).isOpenMap _ openJ)

theorem regular : closure (interior baseTile) = baseTile := by
  apply Subset.antisymm (closure_minimal interior_subset compactBase.isClosed)
  intro x hx
  obtain ⟨z,hz,a,ha,rfl⟩ := in_tile.mp hx
  exact closure_mono (openCell hz) (translateClosure z ha)
theorem nonempty : (interior baseTile).Nonempty :=
  ⟨_,openCell (z:=(0,0)) (by decide) (mem_image_of_mem _ zeroJ)⟩

theorem hit {U : Set Pt} (o : IsOpen U) (n : (interior baseTile ∩ U).Nonempty) :
    ∃ z ∈ base, ∃ u ∈ J, castZ z + u ∈ interior baseTile ∩ U := by
  obtain ⟨x,hx,h⟩ := denseJ.inter_open_nonempty _ (isOpen_interior.inter o) n
  obtain ⟨z,u,hj,eq⟩ := mem_iUnion.mp h
  change castZ z + u = x at eq
  subst x
  obtain ⟨w,hw,hc⟩ := in_tile.mp (interior_subset hx.1)
  exact ⟨z,(M20.unique hj hc).symm ▸ hw,u,hj,hx⟩

theorem connected : IsPreconnected (interior baseTile) := by
  intro U V u v cov hu hv
  by_contra fail
  let C := closure (interior baseTile ∩ U)
  have dis : ∀ x ∈ C, x ∉ V := by
    intro x hx hV
    obtain ⟨a,av,ai,au⟩ := mem_closure_iff.mp hx V v hV
    exact fail ⟨a,ai,au,av⟩
  have fill : ∀ z ∈ base, ∀ t ∈ J, castZ z + t ∈ C := by
    apply H20.cluster (by decide +kernel) isClosed_closure
    · intro x hx hm
      have xi := protected_interior x hm
      have xu := (cov xi).resolve_right (dis x hx)
      exact interior_maximal subset_closure (isOpen_interior.inter u) ⟨xi,xu⟩
    · obtain ⟨z,hz,t,ht,h⟩ := hit u hu
      exact ⟨z,hz,t,ht,subset_closure h⟩
  obtain ⟨z,hz,t,ht,h⟩ := hit v hv
  exact dis _ (fill z hz t ht) h.2
#print axioms regular
#print axioms connected
end
end D30
