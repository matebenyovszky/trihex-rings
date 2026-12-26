import Radius40
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set Real Ax30
noncomputable section
namespace D40
open D39
def R (x : Pt) : Pt := (1-x.1-x.2,x.1)
theorem three (x : Pt) : R (R (R x)) = x := by ext <;> simp [R] <;> ring
theorem center : R c = c := by ext <;> norm_num [R,c]
theorem iso (x y : Pt) : q (R x) (R y) = q x y := by
  rw [axial,axial];simp [R];ring
theorem Rq (x : Pt) : q (R x) c = q x c := by
  simpa only [center] using iso x c
theorem Rform (x : Pt) : R x = castZ (1,0) + turn (turn x) := by
  ext <;> simp [R,castZ,turn] <;> ring
theorem Rmap (t : Param) (x : Pt) : flow t (R x) = R (flow t x) := by
  rw [Rform,D39.period,D39.rotate,D39.rotate,←Rform]
def Rc (z : Cell) : Cell := (1-z.1-z.2,z.1)
theorem Rcell (z : Cell) (x : Pt) :
    R (castZ z + x) = castZ (Rc z) + turn (turn x) := by
  ext <;> simp [R,Rc,castZ,turn] <;> ring
theorem rotH {x : Pt} (hx : x ∈ H) : turn (turn x) ∈ H := by
  simpa [orient,spin] using orientH 2 hx
theorem rotB {x : Pt} (hx : x ∈ D30.baseTile) : R x ∈ D30.baseTile := by
  obtain ⟨z,hz,a,ha,rfl⟩ := D30.in_tile.mp hx
  have act : ∀ i ∈ base, Rc i ∈ base := by decide +kernel
  exact D30.in_tile.mpr ⟨_,act z hz,_,rotH ha,(Rcell z a).symm⟩
theorem rotS {t : Param} {x : Pt} (h : x ∈ tile t) : R x ∈ tile t := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,rotB ha,Rmap t a⟩
theorem vq : q v c = 4/3 := by rw [axial]; norm_num [v,c]
theorem anchor (t : Param) : v ∈ tile t := by
  have m : v ∈ D30.baseTile := D30.in_tile.mpr ⟨(0,0),by decide,v,vH,by
    change castZ (0,0)+v = v
    ext <;> simp [castZ]⟩
  exact ⟨v,m,by change flow t v = _;rw [flow,fixed,add_zero]⟩

def Ends (x : Pt) : Prop := x = v ∨ x = R v ∨ x = R (R v)
def Radial (x : Pt) : Prop := q x c < 4/3 ∨ Ends x

theorem turnRadial {x : Pt} (h : Radial (R x)) : Radial x := by
  rcases h with low|e|e|e
  · exact Or.inl (by rwa [Rq] at low)
  · exact Or.inr (Or.inr (Or.inr ((three x).symm.trans (congrArg (fun y => R (R y)) e))))
  · exact Or.inr (Or.inl (by rw [←three x,e,three]))
  · exact Or.inr (Or.inr (Or.inl (by rw [←three x,e,three])))

theorem one (t : Param) {x : Pt} (hx : x ∈ H) : Radial (flow t x) := by
  by_cases e : x = v
  · subst x
    exact Or.inr (Or.inl (by rw [flow,fixed,add_zero]))
  · exact Or.inl (single t hx e)

theorem radial {t : Param} {x : Pt} (h : x ∈ tile t) : Radial x := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨z,hz,b,hb,rfl⟩ := D30.in_tile.mp ha
  change Radial (flow t (castZ z+b))
  have zero (u : Pt) : castZ (0,0) + u = u := by ext <;> simp [castZ]
  simp [base] at hz
  rcases hz with rfl|rfl|rfl
  · rw [zero];exact one t hb
  · apply turnRadial
    apply turnRadial
    rw [←Rmap,←Rmap,Rcell,Rcell,show Rc (Rc (1,0)) = (0,0) by decide,zero]
    exact one t (rotH (rotH hb))
  · apply turnRadial
    rw [←Rmap,Rcell,show Rc (0,1) = (0,0) by decide,zero]
    exact one t (rotH hb)
theorem enclosed {t : Param} {x : Pt} (h : x ∈ tile t) : q x c ≤ 4/3 := by
  rcases radial h with low|rfl|rfl|rfl
  · exact low.le
  · exact vq.le
  · rw [Rq,vq]
  · rw [Rq,Rq,vq]

theorem unique_center (y : Pt) (a : q v y ≤ 4/3) (b : q (R v) y ≤ 4/3)
    (d : q (R (R v)) y ≤ 4/3) : y = c := by
  have mass : q v y + q (R v) y + q (R (R v)) y = 4 + 3*q y c := by
    simp only [axial,R,v,c]
    ring
  have z : q y c = 0 := by
    have e : 0 ≤ q y c := sq_nonneg _
    linarith
  exact homeo.injective (dist_eq_zero.mp (sq_eq_zero_iff.mp z))
#print axioms radial
#print axioms unique_center
end D40
end
