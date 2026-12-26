import Wall23
import Mathlib.Data.Set.Finite.Lemmas
open H20 M20 Set
namespace Wall23
noncomputable section
def symmetric (F : Set Pt) := ∀ n : Cell, K n n = 2 → ∀ q ∈ F, mirror n q ∈ F

theorem standard {S F : Set Pt} {B : Set Cell} (fin : B.Finite) (ne : B.Nonempty)
    (conn : IsPreconnected (interior S)) (d : many F) (pat : pattern S B F)
    (sym : symmetric F) : F ⊆ J := by
  intro q hq
  have one (n : Cell) (hn : K n n = 2) : |L (castZ n) q| < 1 := by
    obtain ⟨b,hb,top⟩ := Set.exists_max_image B (K n) fin ne
    exact bound conn d pat n b hn hb top (sym n hn) q hq
  refine ⟨?_,?_,?_⟩
  · simpa [L,castZ] using one (1,0) (by decide)
  · simpa [L,castZ] using one (0,1) (by decide)
  · have h := one (1,-1) (by decide)
    norm_num [L,castZ] at h
    convert h using 2; ring

def hexUnion (B : Set Cell) := ⋃ z ∈ B, cell z H

theorem from_open {S F : Set Pt} {B : Set Cell} (fin : B.Finite)
    (d : many F) (pat : pattern S B F) (fj : F ⊆ J) : closure (interior S) = hexUnion B := by
  let G := ⋃ z : Cell, (fun x => castZ z + x) '' F
  have agree : ∀ y ∈ G, y ∈ interior S ↔ y ∈ hexUnion B := by
    intro y hy
    obtain ⟨z,x,hx,rfl⟩ := mem_iUnion.mp hy
    rw [pat x hx z]
    constructor
    · intro hz
      exact mem_iUnion₂.mpr ⟨z,hz,x,JH (fj hx),rfl⟩
    · intro ha
      obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp ha
      exact (M20.unique (fj hx) h).symm ▸ hw
  apply Subset.antisymm
  · have cl : IsClosed (hexUnion B) :=
      fin.isClosed_biUnion (fun z _ => (shift z).isClosedMap _ closedH)
    apply closure_minimal _ cl
    intro x hx
    have mem : x ∈ closure (interior S ∩ G) := isOpen_interior.inter_closure ⟨hx,d x⟩
    exact closure_minimal (fun y h => (agree y h.2).mp h.1) cl mem
  · intro y hy
    obtain ⟨z,hz,x,hx,rfl⟩ := mem_iUnion₂.mp hy
    apply closure_minimal _ isClosed_closure (translateClosure z hx)
    intro w hw
    have op : IsOpen (cell z J) := (shift z).isOpenMap _ openJ
    have e : w ∈ closure (cell z J ∩ G) := op.inter_closure ⟨hw,d w⟩
    apply closure_mono _ e
    intro v hv
    obtain ⟨u,hu,eq⟩ := hv.1
    exact (agree v hv.2).mpr (mem_iUnion₂.mpr ⟨z,hz,u,JH hu,eq⟩)

theorem rigidity {S F : Set Pt} {B : Set Cell} (fin : B.Finite) (ne : B.Nonempty)
    (conn : IsPreconnected (interior S)) (d : many F) (pat : pattern S B F)
    (sym : symmetric F) : closure (interior S) = hexUnion B :=
  from_open fin d pat (standard fin ne conn d pat sym)
#print axioms rigidity
end
end Wall23
