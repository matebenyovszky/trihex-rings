import Orbit40
import Flipped40
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39

theorem two_distances {x y : Pt} (a : q y c = q x c) (b : q y v = q x v) :
    y = x ∨ y = swap x := by
  simp only [axial,c,v] at a b
  have sum : y.1 + y.2 = x.1 + x.2 := by linarith
  have e : y.2 = x.1+x.2-y.1 := by linarith
  have p : (y.1-x.1)*(y.1-x.2) = 0 := by
    rw [e] at a
    linear_combination a
  rcases mul_eq_zero.mp p with h|h
  · exact Or.inl (Prod.ext (by linarith) (by linarith))
  · exact Or.inr (Prod.ext (by change y.1=x.2;linarith) (by change y.2=x.1;linarith))

theorem normalize {s : Param} {x y b : Pt}
    (mem : y ∈ tile s) (ends : Ends b) (a : q y c = q x c)
    (e : q y b = q x v) : x ∈ tile s ∨ swap x ∈ tile s := by
  have pair : ∃ z ∈ tile s, q z c = q x c ∧ q z v = q x v := by
    rcases ends with rfl|rfl|rfl
    · exact ⟨y,mem,a,e⟩
    · refine ⟨_,rotS (rotS mem),by rwa [Rq,Rq],?_⟩
      have m := iso (R y) (R (R v))
      rw [three,iso] at m
      exact m.trans e
    · refine ⟨_,rotS mem,by rwa [Rq],?_⟩
      have m := iso y (R (R v))
      rw [three] at m
      exact m.trans e
  obtain ⟨z,hz,hc,hv⟩ := pair
  rcases two_distances hc hv with eq|eq
  · exact Or.inl (eq ▸ hz)
  · exact Or.inr (eq ▸ hz)

/-- Even the image of the whole tile under a distance-preserving map cannot
equal the earlier member. No orientation convention on the map is assumed. -/
theorem ordered {s t : Param} (h : s < t)
    (g : Pt → Pt) (isoG : ∀ x y, q (g x) (g y) = q x y)
    (im : g '' tile t = tile s) : False := by
  have hit {y : Pt} (hy : y ∈ tile s) : q y (g c) ≤ 4/3 := by
    rw [←im] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [isoG]
    exact enclosed hx
  have fix := unique_center (g c) (hit (anchor s)) (hit (rotS (anchor s)))
    (hit (rotS (rotS (anchor s))))
  have maps {x : Pt} (hx : x ∈ tile t) : g x ∈ tile s := by
    rw [←im]; exact mem_image_of_mem _ hx
  have eq (x : Pt) : q (g x) c = q x c := by simpa only [fix] using isoG x c
  have edge : Ends (g v) := (radial (maps (anchor t))).resolve_left (by rw [eq,vq]; exact lt_irrefl _)
  have m : flow t tip ∈ tile t := mem_image_of_mem (warp t) tip_mem
  have d := normalize (maps m) edge (eq _) (isoG (flow t tip) v)
  have ht : 0 < t.val := lt_of_le_of_lt s.property.1 (show s.val < t.val from h)
  exact (flipped s t ht) (d.resolve_left (clear s t h))

theorem pullback {s t : Param} (e : ℂ ≃ᵢ ℂ)
    (im : e '' (path t : Set ℂ) = (path s : Set ℂ)) : ¬ s < t := by
  intro h
  let g : Pt → Pt := fun x => ax (e (eu x))
  refine ordered h g ?_ ?_
  · intro x y
    simp only [q,g,Ax30.right,e.dist_eq]
  · change e '' (eu '' tile t) = eu '' tile s at im
    have d := congrArg (fun A : Set ℂ => ax '' A) im
    simpa only [image_image,Ax30.left,image_id',g] using d

/-- Pairwise non-congruence for the whole interval including the undeformed endpoint. -/
theorem noncongruent {s t : Param} (e : ℂ ≃ᵢ ℂ)
    (im : e '' (path t : Set ℂ) = (path s : Set ℂ)) : t = s := by
  have inv : e.symm '' (path s : Set ℂ) = (path t : Set ℂ) := by
    rw [←im,image_image]
    simp
  exact le_antisymm (le_of_not_gt (pullback e im)) (le_of_not_gt (pullback e.symm inv))

theorem iff_congruent (s t : Param) :
    (∃ e : ℂ ≃ᵢ ℂ, e '' (path t : Set ℂ) = (path s : Set ℂ)) ↔ t = s := by
  constructor
  · rintro ⟨e,im⟩
    exact noncongruent e im
  · rintro rfl
    exact ⟨IsometryEquiv.refl _,Set.image_id _⟩
#print axioms ordered
#print axioms noncongruent
#print axioms iff_congruent
end D40
end
