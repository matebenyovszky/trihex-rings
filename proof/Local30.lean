import KernelFactor26
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set
namespace D30
noncomputable section

def baseTile := Wall23.hexUnion B
def patch (Z : List Cell) : Set Pt := ⋃ z ∈ (Z.toFinset : Set Cell), cell z H

theorem in_tile {x : Pt} : x ∈ baseTile ↔ ∃ z ∈ base, x ∈ cell z H := by
  simp [baseTile,Wall23.hexUnion,B]
theorem in_patch {x : Pt} {l : List Cell} : x ∈ patch l ↔ ∃ z ∈ l, x ∈ cell z H := by
  simp [patch]
theorem coords {x : Pt} (hx : x ∈ H) :
    |x.1| ≤ 2/3 ∧ |x.2| ≤ 2/3 ∧ |x.1+x.2| ≤ 2/3 := by
  have a := abs_le.mp hx.1
  have b := abs_le.mp hx.2.1
  have c := abs_le.mp hx.2.2
  simp only [abs_le]
  exact ⟨by constructor <;> linarith, by constructor <;> linarith, by constructor <;> linarith⟩

theorem compactH : IsCompact H := by
  apply (isCompact_Icc (a:=((-1,-1):Pt)) (b:=((1,1):Pt))).of_isClosed_subset closedH
  intro x hx
  obtain ⟨h1,h2,_⟩ := coords hx
  obtain ⟨a,b⟩ := abs_le.mp h1
  obtain ⟨c,d⟩ := abs_le.mp h2
  exact ⟨⟨by change -1 ≤ x.1; linarith,by change -1 ≤ x.2; linarith⟩,
    ⟨by change x.1 ≤ 1; linarith,by change x.2 ≤ 1; linarith⟩⟩

theorem compactBase : IsCompact baseTile :=
  (show B.Finite from List.finite_toSet Enum20.base).isCompact_biUnion
    (fun z _ => compactH.image (shift z).continuous)

theorem boundZ {a : ℤ} {x u y : ℝ} (hx : |x| ≤ 2/3) (hu : |u| ≤ 1/25)
    (hy : |y| ≤ 2/3) (e : x+u = a+y) : -1 ≤ a ∧ a ≤ 1 := by
  have low : -2 < a := by
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith [abs_le.mp hx,abs_le.mp hu,abs_le.mp hy]
  have high : a < 2 := by
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith [abs_le.mp hx,abs_le.mp hu,abs_le.mp hy]
  omega

theorem near {x u : Pt} {v : Cell} (hx : x ∈ H)
    (hu : |u.1| ≤ 1/50 ∧ |u.2| ≤ 1/50) (hv : x+u ∈ cell v H) : v ∈ V := by
  obtain ⟨y,hy,eq⟩ := hv
  change castZ v + y = x + u at eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [castZ,Prod.fst_add,Prod.snd_add] at a b
  have p := coords hx
  have q := coords hy
  have m := boundZ p.1 (by linarith [hu.1] : |u.1| ≤ 1/25) q.1 a.symm
  have n := boundZ p.2.1 (by linarith [hu.2] : |u.2| ≤ 1/25) q.2.1 b.symm
  have t := boundZ (a:=v.1+v.2) p.2.2
    ((abs_add_le u.1 u.2).trans (by linarith [hu.1,hu.2])) q.2.2 (by push_cast;linarith)
  simp [R26.V,Prod.ext_iff]
  omega

theorem surrounded {l : List Cell} {z : Cell}
    (h : ∀ v ∈ V, z+v ∈ l) : cell z H ⊆ interior (patch l) := by
  let T (a : Cell) := if a ∈ l then (∅ : Set Pt) else cell a H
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
  have inside : (⋃ a, T a)ᶜ ⊆ patch l := by
    intro x hx
    obtain ⟨a,ha⟩ := coverH x
    have mem : x ∈ cell a H := ⟨_,ha,by change castZ a + (x-castZ a) = x; abel⟩
    by_cases inl : a ∈ l
    · exact in_patch.mpr ⟨_,inl,mem⟩
    · exact False.elim (hx (mem_iUnion.mpr ⟨a,by simpa [T,inl] using mem⟩))
  rintro _ ⟨x,hx,rfl⟩
  apply interior_maximal inside cl.isOpen_compl
  intro meet
  obtain ⟨a,ha⟩ := mem_iUnion.mp meet
  by_cases inl : a ∈ l
  · simp [T,inl] at ha
  have ma : shift z x ∈ cell a H := by simpa [T,inl] using ha
  obtain ⟨y,hy,eq⟩ := ma
  change castZ a + y = castZ z + x at eq
  have mem : x+0 ∈ cell (a-z) H := by
    refine ⟨_,hy,?_⟩
    change castZ (a-z) + y = x + 0
    rw [cast_sub,sub_eq_neg_add,add_assoc,eq,neg_add_cancel_left,add_zero]
  have mc := near hx (by norm_num) mem
  apply inl
  simpa using h _ mc
#print axioms surrounded
end
end D30
