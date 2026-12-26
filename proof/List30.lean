import Pairs26
open D20 R26 Enum20
namespace D30
def occupied (P : List Pose) := P.flatMap solid
def check (l : Patch) :=
  let L := allP l
  let Z := occupied L
  L.all (fun p => p.1 < 6) &&
  L.all (fun p => L.all (fun q => p == q ||
    (solid p).all (fun a => !(solid q).contains a))) &&
  (occupied l.1).all (fun a => V.all (fun v =>
    Z.contains (a.1+v.1,a.2+v.2)))
def rotations := All20.layouts.filter (fun l => !reflected l)
theorem finite : rotations.length = 113 ∧ rotations.all check = true := by native_decide
theorem checked {l : Patch} (h : l ∈ generated) (r : reflected l = false) : check l = true :=
  List.all_eq_true.mp finite.2 _ (List.mem_filter.mpr ⟨certified l h,by simp [r]⟩)
#print axioms checked
end D30
