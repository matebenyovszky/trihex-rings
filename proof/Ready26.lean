import Tables26
open D20 All20 Groups19
namespace R26
def Ready (l : Patch) := ∃ r : Rec, ∃ t : Cert19.Table,
  r.patch = l ∧ ok t r = true ∧ ∀ a, Cert19.legal t a → Form a
def Good (w : String) := ∀ l ∈ group w, Ready l
theorem block {s w : String} {n : Nat} (a : applied s w n)
    (b : passes26 s = true) : Good w := by
  obtain ⟨t,rs,ht,h,_,_,_,all⟩ := a
  intro l hl
  rw [group,h,Option.getD_some] at hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact ⟨r,t,rfl,all r hr,classify ht b⟩
theorem cons {w : String} {L : List String} (f : Good w) (g : ∀ a ∈ L, Good a) :
    ∀ a ∈ w :: L, Good a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact f
  · exact g a ha
theorem collect {L : List String} (a : ∀ w ∈ L, Good w) :
    ∀ l ∈ L.flatMap group, Ready l := by
  intro l hl
  obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hl
  exact a w hw l hm
theorem ready : ∀ l ∈ layouts, Ready l := by
  unfold layouts
  apply collect
  refine cons (block checked0 cert0) ?_
  refine cons (block checked1 cert1) ?_
  refine cons (block checked2 cert2) ?_
  refine cons (block checked3 cert3) ?_
  refine cons (block checked4 cert4) ?_
  refine cons (block checked5 cert5) ?_
  refine cons (block checked6 cert6) ?_
  refine cons (block checked7 cert7) ?_
  refine cons (block checked8 cert8) ?_
  refine cons (block checked9 cert9) ?_
  refine cons (block checked10 cert10) ?_
  refine cons (block checked11 cert11) ?_
  refine cons (block checked12 cert12) ?_
  refine cons (block checked13 cert13) ?_
  refine cons (block checked14 cert14) ?_
  simp
#print axioms ready
end R26
