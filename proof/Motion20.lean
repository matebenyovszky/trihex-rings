import Hex20
import Data20
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Group.Basic
open H20 D20 Set
noncomputable section
namespace M20
def turn : Pt ≃ₜ Pt where
  toFun x := (-x.2,x.1+x.2)
  invFun x := (x.1+x.2,-x.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  continuous_toFun := continuous_snd.neg.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_fst.neg
def swap : Pt ≃ₜ Pt := Homeomorph.prodComm ℝ ℝ
def spin : Nat → Pt ≃ₜ Pt
  | 0 => Homeomorph.refl _
  | n+1 => (spin n).trans turn
def orient (g : Nat) : Pt ≃ₜ Pt :=
  (if g%12 < 6 then Homeomorph.refl _ else swap).trans (spin (g%6))
def shift (z : Cell) : Pt ≃ₜ Pt := Homeomorph.addLeft (castZ z)
def mapP (p : Pose) := (orient p.1).trans (shift p.2)
def cell (z : Cell) (A : Set Pt) := shift z '' A
theorem turnJ (x : Pt) (h : x ∈ J) : turn x ∈ J := by
  change |2*(-x.2)+(x.1+x.2)| < 1 ∧ |-x.2+2*(x.1+x.2)| < 1 ∧ |-x.2-(x.1+x.2)| < 1
  rw [show 2*(-x.2)+(x.1+x.2) = x.1-x.2 by ring,
      show -x.2+2*(x.1+x.2) = 2*x.1+x.2 by ring,
      show -x.2-(x.1+x.2) = -(x.1+2*x.2) by ring, abs_neg]
  exact ⟨h.2.2,h.1,h.2.1⟩
theorem orientJ (g : Nat) {x : Pt} (h : x ∈ J) : orient g x ∈ J := by
  have rot (k : Nat) (y : Pt) (hy : y ∈ J) : spin k y ∈ J := by
    induction k with
    | zero => exact hy
    | succ k ih => exact turnJ _ ih
  apply rot
  split
  · exact h
  · change |2*x.2+x.1| < 1 ∧ |x.2+2*x.1| < 1 ∧ |x.2-x.1| < 1
    rw [add_comm _ x.1,add_comm x.2,abs_sub_comm]
    exact ⟨h.2.1,h.1,h.2.2⟩
theorem orientH (g : Nat) {x : Pt} (h : x ∈ H) : orient g x ∈ H := by
  rw [← closureJ] at h ⊢
  exact closure_mono (image_subset_iff.mpr (fun _ hx => orientJ g hx) :
    orient g '' J ⊆ J) (image_closure_subset_closure_image (orient g).continuous ⟨x,h,rfl⟩)
def applyFrame (p : Frame) (x : Pt) : Pt :=
  castZ p.1 + (p.2.1.1*x.1+p.2.2.1*x.2,p.2.1.2*x.1+p.2.2.2*x.2)
theorem lin (g : Nat) (x : Pt) :
    orient g x = ((e g).1*x.1+(f g).1*x.2,(e g).2*x.1+(f g).2*x.2) := by
  have h : g%6 = (g%12)%6 := by omega
  have a : e g = e (g%12) := by
    unfold e dir
    rw [Nat.mod_mod,show (g+(if g%12 < 6 then 0 else 1))%6 =
      (g%12+(if g%12 < 6 then 0 else 1))%6 by split <;> omega]
  have b : f g = f (g%12) := by
    unfold f dir
    rw [Nat.mod_mod,show (g+(if g%12 < 6 then 1 else 0))%6 =
      (g%12+(if g%12 < 6 then 1 else 0))%6 by split <;> omega]
  unfold orient
  rw [a,b,h]
  have lim := Nat.mod_lt g (by decide : 0 < 12)
  generalize g%12 = n at *
  interval_cases n <;> ext <;>
    norm_num [spin,turn,swap,e,f,dir] <;> ring
theorem affine (p : Pose) (x : Pt) : mapP p x = applyFrame (frame p) x := by
  change castZ p.2 + orient p.1 x = _
  rw [lin]; rfl
theorem product (p q : Pose) (x : Pt) :
    mapP p (mapP q x) = applyFrame (comp p q) x := by
  rw [affine,affine]
  ext <;> simp [applyFrame,frame,comp,castZ,mv,D20.mul] <;> ring
theorem onCell (p : Pose) (z : Z) (x : Pt) :
    mapP p (castZ z + x) = castZ (mv p z) + orient p.1 x := by
  rw [affine,lin]
  ext <;> simp [applyFrame,frame,castZ,mv,D20.mul] <;> ring
theorem unique {x : Pt} {a b : Z} (hx : x ∈ J) (h : castZ a + x ∈ cell b H) : a = b := by
  obtain ⟨y,hy,e⟩ := h
  change castZ b + y = castZ a + x at e
  have hh : castZ (a-b) + x = y := by rw [cast_sub,sub_eq_neg_add,add_assoc,← e,neg_add_cancel_left]
  exact sub_eq_zero.mp (uniqueJ hx (hh.symm ▸ hy))
end M20
