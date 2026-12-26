import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Axial coordinates with a 60-degree basis. No facts about the tiling or
the boundary of the unknown tile are used in this library. -/
namespace H20
open Set
abbrev Pt := ℝ × ℝ
abbrev Cell := ℤ × ℤ
noncomputable def castZ (z : Cell) : Pt := (z.1,z.2)

def H : Set Pt := {x | |2*x.1 + x.2| ≤ 1 ∧ |x.1 + 2*x.2| ≤ 1 ∧ |x.1 - x.2| ≤ 1}
def J : Set Pt := {x | |2*x.1 + x.2| < 1 ∧ |x.1 + 2*x.2| < 1 ∧ |x.1 - x.2| < 1}
def adj (a b : Cell) : Prop :=
  b-a ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Cell)

@[simp] theorem cast_add (a b : Cell) : castZ (a+b) = castZ a + castZ b := by
  ext <;> simp [castZ]
@[simp] theorem cast_sub (a b : Cell) : castZ (a-b) = castZ a - castZ b := by
  ext <;> simp [castZ]
@[simp] theorem cast_zero : castZ 0 = 0 := by ext <;> simp [castZ]

theorem openJ : IsOpen J := by
  have a : Continuous (fun x : Pt => |2*x.1 + x.2|) :=
    ((continuous_const.mul continuous_fst).add continuous_snd).abs
  have b : Continuous (fun x : Pt => |x.1 + 2*x.2|) :=
    (continuous_fst.add (continuous_const.mul continuous_snd)).abs
  have c : Continuous (fun x : Pt => |x.1 - x.2|) :=
    (continuous_fst.sub continuous_snd).abs
  exact (isOpen_lt a continuous_const).inter
    ((isOpen_lt b continuous_const).inter (isOpen_lt c continuous_const))

theorem closedH : IsClosed H := by
  have a : Continuous (fun x : Pt => |2*x.1 + x.2|) :=
    ((continuous_const.mul continuous_fst).add continuous_snd).abs
  have b : Continuous (fun x : Pt => |x.1 + 2*x.2|) :=
    (continuous_fst.add (continuous_const.mul continuous_snd)).abs
  have c : Continuous (fun x : Pt => |x.1 - x.2|) :=
    (continuous_fst.sub continuous_snd).abs
  exact (isClosed_le a continuous_const).inter
    ((isClosed_le b continuous_const).inter (isClosed_le c continuous_const))

theorem zeroJ : (0 : Pt) ∈ J := by norm_num [J]
theorem JH : J ⊆ H := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem shrink {x : Pt} (h : x ∈ H) {t : ℝ} (ht : 0 ≤ t) (u : t < 1) :
    t • x ∈ J := by
  have one (a : ℝ) (ha : |a| ≤ 1) : |t*a| < 1 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht ha) u
  change |2 * (t*x.1) + t*x.2| < 1 ∧ |t*x.1 + 2 * (t*x.2)| < 1 ∧
    |t*x.1 - t*x.2| < 1
  rw [show 2 * (t*x.1) + t*x.2 = t*(2*x.1 + x.2) by ring,
      show t*x.1 + 2 * (t*x.2) = t*(x.1 + 2*x.2) by ring, ← mul_sub]
  exact ⟨one _ h.1,one _ h.2.1,one _ h.2.2⟩

theorem connJ : IsPreconnected J := by
  have star : StarConvex ℝ (0 : Pt) J := by
    intro x h a b ha hb eq
    rw [smul_zero,zero_add]
    rcases (show b ≤ 1 by linarith).eq_or_lt with he|hl
    · simpa only [he,one_smul] using h
    · exact shrink (JH h) hb hl
  exact (star.isPathConnected zeroJ).isConnected.isPreconnected

theorem closureJ : closure J = H := by
  refine Set.Subset.antisymm (closure_minimal JH closedH) ?_
  intro x h
  have c : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have e : (1 : ℝ) ∈ closure (Ioo 0 1 : Set ℝ) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have sub : (fun t : ℝ => t • x) '' Ioo 0 1 ⊆ J := by
    rintro _ ⟨t,⟨a,b⟩,rfl⟩
    exact shrink h a.le b
  exact closure_mono sub (image_closure_subset_closure_image c ⟨1,e,one_smul ℝ x⟩)

/-- The three barycentric weights in a unit triangle determine a nearest
lattice point. Choosing any maximum handles all ties on edges. -/
private theorem lower {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : x+y ≤ 1) :
    (x,y) ∈ H ∨ (x-1,y) ∈ H ∨ (x,y-1) ∈ H := by
  by_cases u : x ≤ 1-x-y
  · by_cases v : y ≤ 1-x-y
    · left; simp only [H,mem_ofPred_eq,abs_le]; repeat' first | constructor | linarith
    · right; right; simp only [H,mem_ofPred_eq,abs_le]; repeat' first | constructor | linarith
  · rcases le_total y x with h|h
    · right; left; simp only [H,mem_ofPred_eq,abs_le]; repeat' first | constructor | linarith
    · right; right; simp only [H,mem_ofPred_eq,abs_le]; repeat' first | constructor | linarith

theorem uniqueJ {x : Pt} {z : Cell} (hx : x ∈ J) (h : castZ z+x ∈ H) : z = 0 := by
  simp only [H, J, mem_ofPred_eq,castZ,Prod.fst_add,Prod.snd_add,abs_le,abs_lt] at h hx
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := h
  obtain ⟨⟨u,v⟩,⟨w,t⟩,p,q⟩ := hx
  have h1 : -2 < 2*z.1+z.2 ∧ 2*z.1+z.2 < 2 := by
    constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> push_cast <;> linarith
  have h2 : -2 < z.1+2*z.2 ∧ z.1+2*z.2 < 2 := by
    constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> push_cast <;> linarith
  have h3 : -2 < z.1-z.2 ∧ z.1-z.2 < 2 := by
    constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> push_cast <;> linarith
  apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega

theorem negH {x : Pt} (h : x ∈ H) : -x ∈ H := by
  have f (a b : ℝ) : 2 * -a + -b = -(2*a+b) := by ring
  have g (a b : ℝ) : -a + 2 * -b = -(a+2*b) := by ring
  have t (a b : ℝ) : -a - -b = -(a-b) := by ring
  simpa only [H,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,f,g,t,abs_neg] using h

private theorem square {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : x ≤ 1) (d : y ≤ 1) :
    (x,y) ∈ H ∨ (x-1,y) ∈ H ∨ (x,y-1) ∈ H ∨ (x-1,y-1) ∈ H := by
  rcases le_total (x+y) 1 with h|h
  · rcases lower a b h with u|u|u
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr (.inl u))
  · rcases lower (sub_nonneg.mpr c) (sub_nonneg.mpr d) (by linarith) with u|u|u
    · right; right; right
      rw [show (x-1,y-1) = -((1-x,1-y) : Pt) by ext <;> simp]
      exact negH u
    · right; right; left
      rw [show (x,y-1) = -((1-x-1,1-y) : Pt) by ext <;> simp]
      exact negH u
    · right; left
      rw [show (x-1,y) = -((1-x,1-y-1) : Pt) by ext <;> simp]
      exact negH u

theorem coverH (p : Pt) : ∃ z : Cell, p - castZ z ∈ H := by
  obtain ⟨x,y⟩ := p
  let i := ⌊x⌋
  let j := ⌊y⌋
  have a : 0 ≤ x-i := sub_nonneg.mpr (Int.floor_le x)
  have b : 0 ≤ y-j := sub_nonneg.mpr (Int.floor_le y)
  have c : x-i ≤ 1 := by linarith [show x < (i:ℝ)+1 from Int.lt_floor_add_one x]
  have d : y-j ≤ 1 := by linarith [show y < (j:ℝ)+1 from Int.lt_floor_add_one y]
  rcases square a b c d with u|u|u|u
  · exact ⟨(i,j),u⟩
  · refine ⟨(i+1,j),?_⟩
    rw [show (x,y)-castZ (i+1,j) = (x-i-1,y-j) by ext <;> simp [castZ]; ring]
    exact u
  · refine ⟨(i,j+1),?_⟩
    rw [show (x,y)-castZ (i,j+1) = (x-i,y-j-1) by ext <;> simp [castZ]; ring]
    exact u
  · refine ⟨(i+1,j+1),?_⟩
    rw [show (x,y)-castZ (i+1,j+1) = (x-i-1,y-j-1) by ext <;> simp [castZ] <;> ring]
    exact u

theorem translateClosure (z : Cell) {u : Pt} (h : u ∈ H) :
    castZ z + u ∈ closure ((fun x => castZ z + x) '' J) :=
  image_closure_subset_closure_image (continuous_const.add continuous_id)
    ⟨u,by rw [closureJ];exact h,rfl⟩

theorem denseJ : Dense (⋃ z : Cell, (fun x => castZ z + x) '' J) := by
  intro x
  obtain ⟨z,h⟩ := coverH x
  have f := translateClosure z h
  rw [add_sub_cancel] at f
  exact closure_mono (subset_iUnion (fun i => (fun t => castZ i + t) '' J) z) f


noncomputable def halfStep (d : Cell) : Pt := ((d.1:ℝ)/2,(d.2:ℝ)/2)

theorem halfIn {a b : Cell} (h : adj a b) : halfStep (b-a) ∈ H := by
  unfold adj at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e <;> rw [e] <;> norm_num [H,halfStep,abs_le]

private theorem twice {i j : ℤ} {s : ℝ} (h : |s| ≤ 1) (e : 2*s = (i:ℝ)*2 + j) :
    -2 ≤ 2*i+j ∧ 2*i+j ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith

set_option maxHeartbeats 600000 in
theorem halfOnly {a b u : Cell} (h : adj a b) (w : castZ u + halfStep (b-a) ∈ H) :
    u = 0 ∨ u = -(b-a) := by
  generalize he : b-a = d at *
  have f := twice (i := 2*u.1+u.2) (j := 2*d.1+d.2) w.1 (by
    simp only [castZ,halfStep,Prod.fst_add,Prod.snd_add]
    push_cast
    ring)
  have g := twice (i := u.1+2*u.2) (j := d.1+2*d.2) w.2.1 (by
    simp only [castZ,halfStep,Prod.fst_add,Prod.snd_add]
    push_cast
    ring)
  have k := twice (i := u.1-u.2) (j := d.1-d.2) w.2.2 (by
    simp only [castZ,halfStep,Prod.fst_add,Prod.snd_add]
    push_cast
    ring)
  unfold adj at h
  rw [he] at h
  clear w he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg] at * <;> omega

theorem bridge {a b : Cell} (h : adj a b) :
    ∃ v : Pt, v ∈ closure ((fun x => castZ a + x) '' J) ∧
      v ∈ closure ((fun x => castZ b + x) '' J) ∧
        ∀ c : Cell, v ∈ (fun x => castZ c + x) '' H → c=a ∨ c=b := by
  have hi := halfIn h
  have eq : castZ a + halfStep (b-a) = castZ b + -halfStep (b-a) := by
    ext <;> simp [castZ,halfStep] <;> ring
  refine ⟨_,translateClosure a hi,eq.symm ▸ translateClosure b (negH hi),?_⟩
  rintro c ⟨x,hx,e⟩
  have val : castZ (a-c) + halfStep (b-a) = x := by
    rw [cast_sub,sub_add_eq_add_sub,← e]
    exact add_sub_cancel_left _ _
  have hm := halfOnly (u := a-c) h (by rw [val];exact hx)
  rcases hm with he|he
  · exact Or.inl (sub_eq_zero.mp he).symm
  · rw [neg_sub] at he
    exact Or.inr (by simpa only [sub_eq_add_neg,add_right_inj,neg_inj] using he)

#print axioms openJ
#print axioms connJ
#print axioms zeroJ
#print axioms closedH
#print axioms closureJ
#print axioms bridge
#print axioms uniqueJ
#print axioms denseJ
end H20

