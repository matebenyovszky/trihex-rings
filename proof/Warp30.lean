import Local30
import Deform30
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set
namespace D30
noncomputable section
def S : Set Pt := warp '' baseTile
theorem supported : Support S := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,a,ha,rfl⟩ := in_tile.mp hx
  change ∃ w ∈ W, flow (castZ z + a) ∈ cell w H
  rw [period]
  obtain ⟨v,hv⟩ := coverH (flow a)
  have m : flow a ∈ cell v H :=
    ⟨_,hv,by change castZ v + (flow a - castZ v) = flow a; abel⟩
  have n := near ha (bound a) m
  have cover : ∀ i ∈ base, ∀ j ∈ V, i+j ∈ W := by decide +kernel
  refine ⟨z+v,cover z hz v n,_,hv,?_⟩
  change castZ (z+v) + (flow a - castZ v) = castZ z + flow a
  rw [cast_add]; abel

theorem different : S ≠ baseTile := by
  have e : (1+5/12,1/6) ∈ baseTile := by
    refine in_tile.mpr ⟨(1,0),by decide,(5/12,1/6),by norm_num [H,abs_le],?_⟩
    change castZ (1,0) + ((5/12,1/6) : Pt) = _
    ext <;> norm_num [castZ]
  have upper (x : Pt) (hx : x ∈ baseTile) : 2*x.1+x.2 ≤ 3 := by
    obtain ⟨z,hz,a,ha,rfl⟩ := in_tile.mp hx
    have d := (abs_le.mp ha.1).2
    change 2*(castZ z+a).1 + (castZ z+a).2 ≤ 3
    simp [base] at hz
    rcases hz with rfl|rfl|rfl <;> simp [castZ] <;> linarith
  intro eq
  have m : warp (1+5/12,1/6) ∈ S := mem_image_of_mem _ e
  exact not_lt_of_ge (upper _ (eq ▸ m)) displaced

theorem piece (p : Pose) (hp : p.1 < 6) : mapP p '' S = warp '' (mapP p '' baseTile) := by
  rw [S,image_image,image_image]
  exact image_congr (fun x _ => (commute p hp x).symm)
theorem pointwise (L : List Pose) (hL : ∀ p ∈ L, p.1 < 6) :
    points S L = warp '' points baseTile L := by
  ext x
  constructor
  · intro mx
    obtain ⟨p,hp,m⟩ := point.mp mx
    rw [piece p (hL p hp)] at m
    obtain ⟨y,hy,rfl⟩ := m
    exact ⟨y,point.mpr ⟨p,hp,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,m⟩ := point.mp hy
    exact point.mpr ⟨p,hp,by rw [piece p (hL p hp)];exact mem_image_of_mem _ m⟩

theorem physical {l : Patch} (h : ∀ p ∈ allP l, p.1 < 6) (old : Realizes baseTile l) :
    Realizes S l := by
  constructor
  · intro p pm q qm pq
    rw [piece p (h p pm),piece q (h q qm),←warp.image_interior,←warp.image_interior]
    exact (old.1 _ pm _ qm pq).image warp.injective.injOn (subset_univ _) (subset_univ _)
  · rw [pointwise _ (fun p hp => h p (List.mem_append_left _ hp)),pointwise _ h,
      ←warp.image_interior]
    exact image_mono old.2
#print axioms supported
#print axioms different
#print axioms physical
end
end D30
