import Plane20
import Cluster20
open P20 H20 D20 Set TwoPoint M20
namespace Link20

theorem protectedArea {S : Set Pt} {l : Patch} {C : List Z}
    (K : IsCompact S) (non : (interior S).Nonempty) (env : Support S)
    (phys : Realizes S l) (hp : protect l C = true) :
    ∀ z ∈ C, ∀ u ∈ J, castZ z + u ∈ points S (allP l) := by
  have prot : tree C = true ∧ (∀ p ∈ l.2, ∀ w ∈ W, mv p w ∉ C) ∧
      (∀ w ∈ W, ∃ p ∈ allP l, mv p w ∈ C) := by
    simpa [protect,and_assoc] using hp
  apply H20.cluster prot.1 (P20.cl K _)
  · intro x hu loc
    obtain ⟨p,hp,y,hy,rfl⟩ := P20.point.mp hu
    rcases List.mem_append.mp hp with hi|ho
    · exact phys.2 (P20.point.mpr ⟨p,hi,y,hy,rfl⟩)
    obtain ⟨w,hw,u,hu,eq⟩ := env y hy
    change castZ w + u = y at eq
    exact False.elim (prot.2.1 p ho w hw (loc _ ⟨orient p.1 u,orientH p.1 hu,
      by rw [←eq]; exact (onCell p w u).symm⟩))
  · obtain ⟨y,yi,hg⟩ := denseJ.inter_open_nonempty _ isOpen_interior non
    obtain ⟨z,u,hu,eu⟩ := mem_iUnion.mp hg
    change castZ z + u = y at eu
    have ys := interior_subset yi
    obtain ⟨w,hw,zz⟩ := env y ys
    have e : z=w := M20.unique hu (eu.symm ▸ zz)
    subst z
    obtain ⟨p,pm,inC⟩ := prot.2.2 w hw
    exact ⟨_,inC,orient p.1 u,orientJ p.1 hu, P20.point.mpr ⟨p,pm,y,ys,
      by rw [←eu];exact onCell p w u⟩⟩

theorem getPair {l : Patch} {c : Nat × Nat} {n : Nat} (h : clash l c n = true) :
    ∃ p ∈ allP l, ∃ q ∈ allP l, p ≠ q ∧ comp p (col c.1) = comp q (col c.2) := by
  simp only [clash,List.getElem?_toArray] at h
  split at h
  · next p q a b =>
      exact ⟨p,List.mem_of_getElem? a,q,List.mem_of_getElem? b,by simpa using h⟩
  · contradiction

theorem generic {S : Set Pt} {t : Cert19.Table} {x : Pt} {i : Nat}
    (hxg : x ∈ avoidance S t)
    (hi : i ∈ t.clashes.map Prod.fst ++ t.clashes.map Prod.snd)
    (hb : bits S x i = true) (p : Pose) :
    mapP p (mapP (col i) x) ∈ interior (mapP p '' S) := by
  have nf := mem_iInter.mp hxg (⟨i,by simpa using hi⟩ :
    ↥((t.clashes.map Prod.fst ++ t.clashes.map Prod.snd).toFinset))
  have hxi : x ∈ interior (mapP (col i) ⁻¹' S) := by
    by_contra hn
    exact nf ⟨subset_closure (bit.mp hb),hn⟩
  rw [← (mapP p).image_interior]
  apply mem_image_of_mem
  apply interior_maximal (image_subset_iff.mpr (interior_subset :
    interior (mapP (col i) ⁻¹' S) ⊆ mapP (col i) ⁻¹' S))
    ((mapP (col i)).isOpenMap _ isOpen_interior)
  exact mem_image_of_mem _ hxi

theorem patch {t : Cert19.Table} {r : Rec} (h : ok t r = true)
    (ph : phaseOK t = true) (con : Cert19.conclusion t) : Forces r.patch := by
  intro S K non env phys
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨hp,rows⟩,conf⟩ := h
  have full := protectedArea K non env phys hp
  apply P20.finish K env ph con
  intro x hx hxg
  constructor
  · intro R hR
    obtain ⟨z,hz⟩ := D20.extract rows R hR
    have hz : z.2 ∈ r.C ∧ ∀ p ∈ allP r.patch,
        (∀ w ∈ W, mv p w ≠ z.2) ∨ ∃ j ∈ R, comp p (col j) = frame z := by
      simpa [D20.row] using hz
    have hz' : mapP z x ∈ points S (allP r.patch) := full _ hz.1 _ (orientJ z.1 hx)
    obtain ⟨p,pm,y,hy,eq⟩ := point.mp hz'
    obtain ⟨w,hw,u,hu,eu⟩ := env y hy
    change castZ w + u = y at eu
    have a : z.2 = mv p w := by
      apply M20.unique (orientJ z.1 hx)
      exact ⟨orient p.1 u,orientH p.1 hu,(onCell p w u).symm.trans (by rw [eu,eq];rfl)⟩
    obtain ⟨j,hj,b⟩ := (hz.2 p pm).resolve_left (fun bad => bad w hw a.symm)
    refine ⟨j,hj,bit.mpr ?_⟩
    have f := (mapP p).injective (show mapP p (mapP (col j) x) = mapP p y by
      rw [product,b,←affine,eq])
    rwa [f]
  · intro c hc bi
    obtain ⟨n,hn⟩ := D20.extract conf c hc
    obtain ⟨p,pm,q,qm,pq,e⟩ := getPair hn
    cases b : bits S x c.2 with
    | false => rfl
    | true =>
      have a1 := generic hxg (List.mem_append_left _ (List.mem_map_of_mem hc)) bi p
      have a2 := generic hxg (List.mem_append_right _ (List.mem_map_of_mem hc)) b q
      rw [product,e,←product] at a1
      exact False.elim (Set.disjoint_left.mp (phys.1 p pm q qm pq) a1 a2)
#print axioms patch
end Link20
