import Rigid23
open H20 M20 Set
namespace Wall23
noncomputable section
/-- Each sample x has a common offset u before reflecting it. The reflected
occupancy tests use the same u. No assertion about tiling is assumed. -/
def samples (S : Set Pt) (B : Set Cell) (x : Pt) (u : Cell) :=
  ∀ n : Cell, K n n = 2 → ∀ z : Cell,
  castZ z + mirror n (castZ u + x) ∈ interior S ↔ z ∈ B

theorem linked {S G : Set Pt} {B : Set Cell} (fin : B.Finite) (ne : B.Nonempty)
    (conn : IsPreconnected (interior S)) (d : many G) (f : Pt → Cell)
    (test : ∀ x ∈ G, samples S B x (f x))
    (base : ∀ x ∈ G, ∀ z : Cell, castZ z + (castZ (f x) + x) ∈ interior S ↔ z ∈ B) :
    closure (interior S) = hexUnion B := by
  let F := (fun x => castZ (f x) + x) '' G
  have pat : pattern S B F := by
    rintro _ ⟨x,hx,rfl⟩
    exact base x hx
  have dense : many F := by
    intro x
    apply closure_mono _ (d x)
    intro y hy
    obtain ⟨z,u,hu,rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨z-f u,_,⟨u,hu,rfl⟩,by simp [cast_sub,←add_assoc]⟩
  let E := {q : Pt | ∀ z : Cell, castZ z + q ∈ interior S ↔ z ∈ B}
  have fe : F ⊆ E := fun q h => pat q h
  have universal : ∀ n : Cell, K n n = 2 → ∀ q ∈ F, mirror n q ∈ E := by
    rintro n hn _ ⟨x,hx,rfl⟩
    exact test x hx n hn
  -- For each direction use a separate two-element orbit.
  have fj : F ⊆ J := by
    intro q hq
    have one (n : Cell) (hn : K n n = 2) : |L (castZ n) q| < 1 := by
      let F' := F ∪ (mirror n '' F)
      have dd : many F' := by
        intro x
        apply closure_mono _ (dense x)
        intro y hy
        obtain ⟨z,u,hu,rfl⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨z,u,Or.inl hu,rfl⟩
      have pp : pattern S B F' := by
        rintro p (hp|⟨v,hv,rfl⟩)
        · exact fe hp
        · exact universal n hn v hv
      have sym : ∀ p ∈ F', mirror n p ∈ F' := by
        rintro p (hp|⟨v,hv,rfl⟩)
        · exact Or.inr ⟨p,hp,rfl⟩
        · have e : mirror n (mirror n v) = v := by
            rw [mirror,flip n hn,neg_smul,sub_neg_eq_add]
            exact sub_add_cancel _ _
          exact e.symm ▸ Or.inl hv
      obtain ⟨b,hb,top⟩ := Set.exists_max_image B (K n) fin ne
      exact bound conn dd pp n b hn hb top sym q (Or.inl hq)
    refine ⟨?_,?_,?_⟩
    · simpa [L,castZ] using one (1,0) (by decide)
    · simpa [L,castZ] using one (0,1) (by decide)
    · have h := one (1,-1) (by decide)
      norm_num [L,castZ] at h
      convert h using 2; ring
  exact from_open fin dense pat fj

#print axioms linked
end
end Wall23
