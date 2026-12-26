import Congruence40
import Second40
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39

def preserves (f : Pt → Pt) := ∀ x y, q (f x) (f y) = q x y
def rot3 (g : Pt → Pt) := g = id ∨ g = R ∨ g = R ∘ R

theorem normalized {s t : Param} (pos : 0 < t.val + s.val) {g : Pt → Pt}
    (isoG : preserves g) (gc : g c = c) (gv : g v = v)
    (im : ∀ x ∈ tile t, g x ∈ tile s) : g = id := by
  have two (x : Pt) : g x = x ∨ g x = swap x := two_distances
    (by simpa only [gc] using isoG x c) (by simpa only [gv] using isoG x v)
  have fixed_tip : g (flow t tip) = flow t tip := by
    refine (two _).resolve_right (fun h => reflected_tip s t pos ?_)
    rw [←h]
    exact im _ (mem_image_of_mem (warp t) tip_mem)
  funext x
  rcases two x with e|e
  · exact e
  · have a := isoG x (flow t tip)
    rw [fixed_tip,e] at a
    exact e.trans (symmetric_test (distinct t) a)

theorem reduce {s t : Param} (pos : 0 < t.val + s.val) {g : Pt → Pt}
    (isoG : preserves g) (surj : Function.Surjective g)
    (im : ∀ x ∈ tile t, g x ∈ tile s) : rot3 g ∧ tile t ⊆ tile s := by
  obtain ⟨z,hz⟩ := surj c
  have hit {y : Pt} (h : y ∈ tile t) : q y z ≤ 4/3 := by
    rw [← isoG,hz]
    exact enclosed (im y h)
  have f := unique_center z (hit (anchor t)) (hit (rotS (anchor t))) (hit (rotS (rotS (anchor t))))
  have gc : g c = c := by rwa [f] at hz
  have a : q (g v) c = 4/3 := by simpa only [gc,vq] using isoG v c
  have d : Ends (g v) := (radial (im _ (anchor t))).resolve_left (by rw [a];exact lt_irrefl _)
  rcases d with d|d|d
  · have e := normalized pos isoG gc d im
    exact ⟨Or.inl e,fun x h => by simpa only [e,id] using im x h⟩
  · have e : (fun x => R (R (g x))) = id := normalized pos
      (fun x y => by rw [iso,iso,isoG]) (by rw [gc,center,center])
      (by rw [d,three]) (fun x h => rotS (rotS (im x h)))
    have eq (x : Pt) : R (R (g x)) = x := congrFun e x
    have form : g = R := by
      funext x
      exact (three (g x)).symm.trans (congrArg R (eq x))
    exact ⟨Or.inr (Or.inl form),fun x h => (eq x) ▸ rotS (rotS (im x h))⟩
  · have e : (fun x => R (g x)) = id := normalized pos
      (fun x y => by rw [iso,isoG]) (by rw [gc,center])
      (by rw [d,three]) (fun x h => rotS (im x h))
    have eq (x : Pt) : R (g x) = x := congrFun e x
    have form : g = R ∘ R := by
      funext x
      exact (three (g x)).symm.trans (congrArg (fun y => R (R y)) (eq x))
    exact ⟨Or.inr (Or.inr form),fun x h => (eq x) ▸ rotS (im x h)⟩

theorem no_inclusion {s t : Param} (im : tile t ⊆ tile s) : t = s := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (clear s t h (im (mem_image_of_mem (warp t) tip_mem)))
  · exact h.symm
  · exact False.elim (excluded h (im (mem_image_of_mem (warp t) back_mem)))

def lift (e : ℂ ≃ᵢ ℂ) (x : Pt) := ax (e (eu x))
theorem characterization {s t : Param} (pos : 0 < t.val + s.val) (e : ℂ ≃ᵢ ℂ) :
    e '' (path t : Set ℂ) ⊆ (path s : Set ℂ) ↔ t = s ∧ rot3 (lift e) := by
  constructor
  · intro sub
    have surj : Function.Surjective (lift e) := by
      intro x
      exact ⟨ax (e.symm (eu x)),by simp only [lift,Ax30.right,e.apply_symm_apply,Ax30.left]⟩
    have h : preserves (lift e) := by
      intro x y
      simp only [q,lift,Ax30.right,e.dist_eq]
    have im : ∀ x ∈ tile t, lift e x ∈ tile s := by
      intro x hx
      have m : e (eu x) ∈ eu '' tile s := sub (mem_image_of_mem e (mem_image_of_mem eu hx))
      obtain ⟨y,hy,eq⟩ := m
      rwa [lift,←eq,Ax30.left]
    obtain ⟨r,k⟩ := reduce pos h surj im
    exact ⟨no_inclusion k,r⟩
  · rintro ⟨rfl,h⟩
    change e '' (eu '' tile t) ⊆ eu '' tile t
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨lift e x,?_,Ax30.right _⟩
    rcases h with a|a|a
    · rw [a];exact hx
    · rw [a];exact rotS hx
    · rw [a];exact rotS (rotS hx)

theorem containment {s t : Param} (e : ℂ ≃ᵢ ℂ)
    (sub : e '' (path t : Set ℂ) ⊆ (path s : Set ℂ)) : t = s := by
  by_cases pos : 0 < t.val+s.val
  · exact ((characterization pos e).mp sub).1
  apply Subtype.ext
  linarith [s.property.1,t.property.1]
#print axioms characterization
#print axioms containment
end D40
end
