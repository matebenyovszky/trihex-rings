import Motion20
import Mathlib.Topology.Order.IntermediateValue
open H20 M20 Set
namespace Wall23
noncomputable section

def many (F : Set Pt) := Dense (⋃ z : Cell, (fun x => castZ z + x) '' F)
def pattern (S : Set Pt) (B : Set Cell) (F : Set Pt) :=
  ∀ q ∈ F, ∀ z : Cell, castZ z + q ∈ interior S ↔ z ∈ B

def L (n x : Pt) : ℝ := (2*n.1+n.2)*x.1 + (n.1+2*n.2)*x.2
def K (n z : Cell) : ℤ := (2*n.1+n.2)*z.1 + (n.1+2*n.2)*z.2
def mirror (n : Cell) (x : Pt) : Pt := x - L (castZ n) x • castZ n
def wall (n : Cell) (m : ℤ) (x : Pt) : Pt :=
  x + ((m:ℝ)+1-L (castZ n) x) • castZ n
theorem lin (n z : Cell) (q : Pt) :
    L (castZ n) (castZ z + q) = (K n z:ℝ) + L (castZ n) q := by
  simp [L,K,castZ];ring
theorem flip (n : Cell) (u : K n n = 2) (q : Pt) :
    L (castZ n) (mirror n q) = -L (castZ n) q := by
  have a : L (castZ n) (castZ n) = 2 := by
    simpa [L,u] using lin n n 0
  have h : L (castZ n) (mirror n q) =
      L (castZ n) q - L (castZ n) q * L (castZ n) (castZ n) := by
    simp [mirror,L];ring
  rw [h,a];ring

theorem bound {S F : Set Pt} {B : Set Cell} (conn : IsPreconnected (interior S))
    (d : many F) (pat : pattern S B F) (n b : Cell) (unit : K n n = 2) (hb : b ∈ B)
    (top : ∀ z ∈ B, K n z ≤ K n b) (symm : ∀ q ∈ F, mirror n q ∈ F) :
    ∀ q ∈ F, |L (castZ n) q| < 1 := by
  let m := K n b
  have cont : Continuous (L (castZ n)) := by unfold L; fun_prop
  have cw : Continuous (wall n m) := by unfold wall; fun_prop
  have miss : ∀ x ∈ interior S, L (castZ n) x ≠ (m:ℝ)+1 := by
    intro x hx ex
    have fx : wall n m x = x := by simp [wall,ex]
    obtain ⟨y,⟨hu,hv⟩,hy⟩ := Dense.inter_open_nonempty d _
      (isOpen_interior.inter (isOpen_interior.preimage cw))
      ⟨x,hx,show wall n m x ∈ interior S from fx.symm ▸ hx⟩
    obtain ⟨z,q,hq,rfl⟩ := mem_iUnion.mp hy
    have zlo : K n z ≤ m := top z ((pat q hq z).mp hu)
    let w : Cell := z + (m+1-K n z) • n
    have move : wall n m (castZ z + q) = castZ w + mirror n q := by
      unfold wall
      rw [lin]
      ext <;> simp [mirror,w,castZ,L] <;> ring
    change wall n m (castZ z + q) ∈ interior S at hv
    rw [move] at hv
    have whi : K n w ≤ m := top w ((pat _ (symm q hq) w).mp hv)
    have calcK : K n w = K n z + (m+1-K n z)*K n n := by
      simp [K,w];ring
    rw [calcK,unit] at whi
    omega
  have ub : ∀ q ∈ F, L (castZ n) q < 1 := by
    intro q hq
    by_contra! h
    obtain ⟨x,hx,ex⟩ := conn.intermediate_value
      ((pat _ (symm q hq) b).mpr hb) ((pat q hq b).mpr hb) cont.continuousOn
      (show (m:ℝ)+1 ∈ Icc _ _ from by
        rw [mem_Icc,lin,lin,flip n unit];unfold m;constructor <;> linarith)
    exact miss x hx ex
  intro q hq
  have lo := ub _ (symm q hq)
  rw [flip n unit] at lo
  exact abs_lt.mpr ⟨by linarith,ub q hq⟩
#print axioms bound
end
end Wall23
