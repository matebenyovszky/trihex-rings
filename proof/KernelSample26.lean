import Pairs26
import Link20
import Profile23
open P20 H20 D20 Set TwoPoint M20 Link20 Enum20
namespace R26Kernel
open R26
set_option maxHeartbeats 4000000
noncomputable section
theorem incidence {t : Cert19.Table} {r : Rec} (h : ok t r = true)
    {S : Set Pt} (K : IsCompact S) (non : (interior S).Nonempty)
    (env : Support S) (phys : Realizes S r.patch)
    (x : Pt) (hx : x ∈ J) (hxg : x ∈ avoidance S t) : Cert19.legal t (bits S x) := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨hp,rows⟩,conf⟩ := h
  have full := protectedArea K non env phys hp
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

def extra (t : Cert19.Table) : Cert19.Table :=
  {t with clashes := (idx.map fun i => (i,i)) ++ t.clashes}
def G (S : Set Pt) (t : Cert19.Table) := J ∩ avoidance S (extra t)
theorem denseG {S : Set Pt} (K : IsCompact S) (t : Cert19.Table) : Wall23.many (G S t) := by
  have dense : Dense (avoidance S (extra t)) :=
    TwoPoint.avoid _ (fun i => K.isClosed.preimage (mapP (col i.val)).continuous)
  intro x
  apply closure_minimal _ isClosed_closure (denseJ x)
  intro y hy
  obtain ⟨z,u,hu,rfl⟩ := mem_iUnion.mp hy
  have k : u ∈ closure (G S t) := openJ.inter_closure ⟨hu,dense u⟩
  exact closure_mono (subset_iUnion (fun z : Cell => (fun a => castZ z + a) '' G S t) z)
    (image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨u,k,rfl⟩)
theorem old {S : Set Pt} {t : Cert19.Table} {x : Pt} (h : x ∈ G S t) :
    x ∈ avoidance S t := by
  apply mem_iInter.mpr
  intro i
  have a : i.val ∈ ((extra t).clashes.map Prod.fst ++ (extra t).clashes.map Prod.snd).toFinset := by
    have m := i.property
    simp only [List.mem_toFinset,List.mem_append] at m
    simp only [List.mem_toFinset,List.mem_append,extra,List.map_append]
    rcases m with m|m
    · exact Or.inl (Or.inr m)
    · exact Or.inr (Or.inr m)
  exact mem_iInter.mp h.2 ⟨i.val,a⟩
theorem interior_bit {S : Set Pt} {t : Cert19.Table} {x : Pt} (h : x ∈ G S t)
    {i : Nat} (hi : i ∈ idx) (b : bits S x i = true) : mapP (col i) x ∈ interior S := by
  have m : i ∈ (extra t).clashes.map Prod.fst ++ (extra t).clashes.map Prod.snd := by
    exact List.mem_append_left _ (List.mem_map_of_mem (a := (i,i))
      (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have a := generic h.2 m b (0,0,0)
  rw [← (mapP _).image_interior] at a
  exact (mapP _).injective.mem_set_image.mp a
theorem safe {S : Set Pt} {t : Cert19.Table} {x : Pt} {l : Patch}
    (phys : Realizes S l) (h : x ∈ G S t) : Safe l (bits S x) := by
  intro i hi j hj bi bj k hit
  obtain ⟨p,pm,q,qm,pq,e⟩ := getPair hit
  have p1 := mem_image_of_mem (mapP p) (interior_bit h hi bi)
  have p2 := mem_image_of_mem (mapP q) (interior_bit h hj bj)
  rw [(mapP p).image_interior,product,e,←product] at p1
  rw [(mapP q).image_interior] at p2
  exact Set.disjoint_left.mp (phys.1 p pm q qm pq) p1 p2
def B : Set Cell := {z | z ∈ Enum20.base}
def spins := List.range 12
theorem find_col (g : Nat) (hg : g ∈ spins) (w : Cell) (hw : w ∈ W) :
    ∃ i ∈ idx, col i = (g,w) := by
  have H : ∀ a ∈ spins, ∀ b ∈ W, ∃ i ∈ idx, col i = (a,b) := by decide +kernel
  exact H _ hg _ hw
theorem padding {g : Nat} (hg : g ∈ spins) {z : Cell} (hz : z ∈ B) {u : Cell}
    (hu : u ∈ V) : z + D20.mul g u ∈ W := by
  have H : ∀ a ∈ spins, ∀ b ∈ Enum20.base, ∀ c ∈ V, b + D20.mul a c ∈ W := by decide +kernel
  exact H _ hg _ hz _ hu
theorem decode {S : Set Pt} {t : Cert19.Table} {x : Pt} (h : x ∈ G S t)
    (env : Support S) {u v : Z} (hu : u ∈ V) (hv : v ∈ V)
    (law : ∀ i ∈ idx, bits S x i = shifted u v i)
    (g : Nat) (hg : g ∈ spins) (z : Cell) :
    castZ z + orient g (castZ (if g < 6 then u else v) + x) ∈ interior S ↔ z ∈ B := by
  let d := if g < 6 then u else v
  let w := z + D20.mul g d
  have e : castZ z + orient g (castZ d + x) = castZ w + orient g x := by
    have H := onCell (g,0,0) d x
    change castZ (0,0) + orient g (castZ d + x) = castZ (mv (g,0,0) d) + orient g x at H
    rw [show (0,0) = (0 : Cell) by rfl,cast_zero,zero_add] at H
    rw [H,← add_assoc,←cast_add]
    simp [w,mv]
  rw [e]
  have local_law (hw : w ∈ W) : castZ w + orient g x ∈ interior S ↔ z ∈ B := by
    obtain ⟨i,hi,ci⟩ := find_col g hg w hw
    have a : bits S x i = true ↔ z ∈ B := by
      rw [law i hi]
      simp only [shifted,ci,List.contains_iff_mem]
      change delta (D20.mul g d) w ∈ Enum20.base ↔ z ∈ Enum20.base
      simp [delta,w]
    have eq : mapP (col i) x = castZ w + orient g x := by rw [ci]; rfl
    rw [←eq,←a]
    exact ⟨fun y => bit.mpr (interior_subset y),interior_bit h hi⟩
  constructor
  · intro y
    obtain ⟨w',hw',h'⟩ := env _ (interior_subset y)
    exact (local_law ((M20.unique (orientJ g h.1) h').symm ▸ hw')).mp y
  · intro hz
    exact (local_law (padding hg hz (show d ∈ V by unfold d; split <;> assumption))).mpr hz
#print axioms decode
end
end R26Kernel

