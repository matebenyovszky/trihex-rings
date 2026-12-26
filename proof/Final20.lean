import Link20
import Layout20
open D20 All20 P20
namespace Final20
def Good (w : String) := ∀ l ∈ group w, Forces l
theorem block {s w : String} {n : Nat} (a : applied s w n) : Good w := by
  obtain ⟨t,rs,_,h,_,ph,con,all⟩ := a
  intro l hl
  rw [group,h,Option.getD_some] at hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact Link20.patch (all r hr) ph con
theorem cons {w : String} {L : List String} (f : Good w) (g : ∀ a ∈ L, Good a) :
    ∀ a ∈ w :: L, Good a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact f
  · exact g a ha
theorem collect {L : List String} (a : ∀ w ∈ L, Good w) :
    ∀ l ∈ L.flatMap group, Forces l := by
  intro l hl
  obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hl
  exact a w hw l hm
theorem threeRings : ∀ l ∈ layouts, Forces l := by
  unfold layouts
  apply collect
  refine cons (block checked0) ?_
  refine cons (block checked1) ?_
  refine cons (block checked2) ?_
  refine cons (block checked3) ?_
  refine cons (block checked4) ?_
  refine cons (block checked5) ?_
  refine cons (block checked6) ?_
  refine cons (block checked7) ?_
  refine cons (block checked8) ?_
  refine cons (block checked9) ?_
  refine cons (block checked10) ?_
  refine cons (block checked11) ?_
  refine cons (block checked12) ?_
  refine cons (block checked13) ?_
  refine cons (block checked14) ?_
  simp
#print axioms threeRings
end Final20
