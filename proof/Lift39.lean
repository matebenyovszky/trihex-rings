import Flow39
open D30 H20 D20 M20 P20 R26 R26Kernel Enum20 Set
noncomputable section
namespace D39
def tile (t : Param) : Set Pt := warp t '' baseTile
def start : Param := ⟨0,by norm_num⟩
def finish : Param := ⟨1/100,by norm_num⟩
theorem origin : tile start = baseTile := by
  have id0 : ⇑(warp start) = id := by
    funext x
    change flow start x = x
    simp [flow,dev,start]
  simp [tile,id0]
theorem endpoint : tile finish = D30.S := by
  have id1 : ⇑(warp finish) = ⇑D30.warp := by
    funext x
    change flow finish x = D30.flow x
    norm_num [flow,dev,finish,D30.flow]
  rw [tile,id1];rfl

theorem support (t : Param) : Support (tile t) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,a,ha,rfl⟩ := in_tile.mp hx
  change ∃ w ∈ W, flow t (castZ z + a) ∈ cell w H
  rw [period]
  obtain ⟨v,hv⟩ := coverH (flow t a)
  have m : flow t a ∈ cell v H :=
    ⟨_,hv,by change castZ v + (flow t a - castZ v) = flow t a; abel⟩
  have n := near ha (small t a) m
  have cover : ∀ i ∈ base, ∀ j ∈ V, i+j ∈ W := by decide +kernel
  refine ⟨z+v,cover z hz v n,_,hv,?_⟩
  change castZ (z+v) + (flow t a - castZ v) = castZ z + flow t a
  rw [cast_add]; abel

theorem piece (t : Param) (p : Pose) (hp : p.1 < 6) :
    mapP p '' tile t = warp t '' (mapP p '' baseTile) := by
  rw [tile,image_image,image_image]
  exact image_congr (fun x _ => (commute t p hp x).symm)
theorem pointwise (t : Param) (L : List Pose) (hL : ∀ p ∈ L, p.1 < 6) :
    points (tile t) L = warp t '' points baseTile L := by
  ext x
  constructor
  · intro mx
    obtain ⟨p,hp,m⟩ := point.mp mx
    rw [piece t p (hL p hp)] at m
    obtain ⟨y,hy,rfl⟩ := m
    exact ⟨y,point.mpr ⟨p,hp,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,m⟩ := point.mp hy
    exact point.mpr ⟨p,hp,by rw [piece t p (hL p hp)];exact mem_image_of_mem _ m⟩

theorem physical (t : Param) {l : Patch} (h : ∀ p ∈ allP l, p.1 < 6)
    (old : Realizes baseTile l) : Realizes (tile t) l := by
  constructor
  · intro p pm q qm pq
    rw [piece t p (h p pm),piece t q (h q qm),← (warp t).image_interior,← (warp t).image_interior]
    exact (old.1 _ pm _ qm pq).image (warp t).injective.injOn (subset_univ _) (subset_univ _)
  · rw [pointwise t _ (fun p hp => h p (List.mem_append_left _ hp)),pointwise t _ h,
      ← (warp t).image_interior]
    exact image_mono old.2
theorem family (t : Param) : rotations.length = 113 ∧ ∀ l ∈ rotations, Realizes (tile t) l := by
  refine ⟨D30.finite.1,fun l hl => ?_⟩
  obtain ⟨h,old⟩ := realize (List.all_eq_true.mp D30.finite.2 l hl)
  exact physical t h old
theorem compact (t : Param) : IsCompact (tile t) := compactBase.image (warp t).continuous
theorem nonempty (t : Param) : (tile t).Nonempty :=
  (D30.nonempty.mono interior_subset).image _
theorem valid (t : Param) (ne : tile t ≠ baseTile) : Alternative (tile t) := by
  have inside : interior (tile t) = warp t '' (interior baseTile) :=
    ((warp t).image_interior _).symm
  refine ⟨compact t,?_,support t,?_,?_,ne⟩
  · rw [inside]
    exact D30.nonempty.image _
  · rw [inside]
    exact connected.image _ (warp t).continuous.continuousOn
  · rw [inside,← (warp t).image_closure,regular]
    rfl
#print axioms support
#print axioms physical
#print axioms family
#print axioms valid
end D39
end
