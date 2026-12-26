import List30
import Local30
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set
namespace D30
noncomputable section

theorem inverseH (g : Nat) (hg : g < 6) {x : Pt} (hx : x ∈ H) :
    ∃ a ∈ H, orient g a = x := by
  refine ⟨_,orientH ((6-g)%6) hx,?_⟩
  interval_cases g <;> ext <;> norm_num [orient,spin,turn]

theorem placed (p : Pose) (hp : p.1 < 6) : mapP p '' baseTile = patch (solid p) := by
  ext x
  rw [in_patch]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,u,hu,e⟩ := in_tile.mp hy
    change castZ z + u = y at e
    refine ⟨mv p z,List.mem_map_of_mem hz,_,orientH p.1 hu,?_⟩
    rw [←e]
    exact (onCell p z u).symm
  · rintro ⟨w,hw,u,hu,e⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,ha,eq⟩ := inverseH _ hp hu
    exact ⟨castZ z+a,in_tile.mpr ⟨z,hz,a,ha,rfl⟩,by rw [onCell,eq];exact e⟩

theorem cells (L : List Pose) (hL : ∀ p ∈ L, p.1 < 6) :
    points baseTile L = patch (occupied L) := by
  ext x
  rw [point,in_patch]
  constructor
  · rintro ⟨p,hp,m⟩
    rw [placed p (hL p hp)] at m
    obtain ⟨z,hz,h⟩ := in_patch.mp m
    exact ⟨z,List.mem_flatMap.mpr ⟨p,hp,hz⟩,h⟩
  · rintro ⟨z,hz,m⟩
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hz
    exact ⟨p,hp,by rw [placed p (hL p hp)];exact in_patch.mpr ⟨z,h,m⟩⟩

theorem no_overlap (a b : List Cell) (h : ∀ z ∈ a, z ∉ b) :
    Disjoint (interior (patch a)) (interior (patch b)) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  obtain ⟨y,⟨ma,mb⟩,hy⟩ := denseJ.inter_open_nonempty _
    (isOpen_interior.inter isOpen_interior) ⟨x,ha,hb⟩
  obtain ⟨z,u,hj,eq⟩ := mem_iUnion.mp hy
  obtain ⟨j,aj,mj⟩ := in_patch.mp (interior_subset ma)
  obtain ⟨k,bk,mk⟩ := in_patch.mp (interior_subset mb)
  change castZ z + u = y at eq
  subst y
  have ez := M20.unique hj mj
  have ek := M20.unique hj mk
  exact h j aj (ez ▸ ek.symm ▸ bk)

theorem realize {l : Patch} (h : check l = true) :
    (∀ p ∈ allP l, p.1 < 6) ∧ Realizes baseTile l := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq,Bool.not_eq_true',List.contains_iff_mem] at h
  obtain ⟨⟨hp,sep⟩,neigh⟩ := h
  refine ⟨hp,?_,?_⟩
  · intro p pm q qm pq
    rw [placed p (hp p pm),placed q (hp q qm)]
    apply no_overlap
    intro z hz hq
    have e := (sep p pm q qm).resolve_left pq z hz
    simp [hq] at e
  · rw [cells _ (fun p h => hp p (List.mem_append_left _ h)),cells _ hp]
    intro x hx
    obtain ⟨z,hz,hx⟩ := in_patch.mp hx
    exact surrounded (fun v hv => neigh z hz v hv) hx
#print axioms realize
end
end D30
