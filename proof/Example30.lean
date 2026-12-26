import Warp30
import Base30
import Inside30
open H20 D20 M20 P20 R26 R26Kernel Enum20 Set
namespace D30
noncomputable section

/-- All input hypotheses for the unmarked tile itself, including connectedness
and regular closedness, plus strict difference from the standard trihex. -/
def Alternative (A : Set Pt) : Prop :=
  IsCompact A ∧ (interior A).Nonempty ∧ Support A ∧
  IsPreconnected (interior A) ∧ closure (interior A) = A ∧ A ≠ baseTile

theorem valid : Alternative S := by
  have inside : interior S = warp '' (interior baseTile) := (warp.image_interior _).symm
  refine ⟨compactBase.image warp.continuous,?_,supported,?_,?_,different⟩
  · rw [inside]
    exact nonempty.image _
  · rw [inside]
    exact connected.image _ warp.continuous.continuousOn
  · rw [inside,←warp.image_closure,regular]
    rfl

/-- This version takes just the finite local contact checks. -/
theorem conditional {l : Patch} (h : check l = true) : Alternative S ∧ Realizes S l :=
  ⟨valid,physical (realize h).1 (realize h).2⟩

/-- The same nonstandard tile works for every rotation-only entry. -/
theorem witness :
    ∃ A : Set Pt, Alternative A ∧ rotations.length = 113 ∧ ∀ l ∈ rotations, Realizes A l :=
  ⟨S,valid,finite.1,fun _ hl => (conditional (List.all_eq_true.mp finite.2 _ hl)).2⟩

/-- An equivalence on the checked corpus itself, with no converse assumption
about extraction of declarative witnesses from the enumeration. -/
theorem classified {l : Patch} (hl : l ∈ All20.layouts) :
    (∃ A, Alternative A ∧ Realizes A l) ↔ reflected l = false := by
  constructor
  · rintro ⟨A,⟨K,non,env,conn,reg,ne⟩,phys⟩
    cases r : reflected l with
    | false => rfl
    | true =>
      have e := R26.consequence (R26.on_patch hl K non env phys) r conn
      exact False.elim (ne (reg.symm.trans e))
  · intro r
    have m : l ∈ rotations := List.mem_filter.mpr ⟨hl,by simp [r]⟩
    exact ⟨S,conditional (List.all_eq_true.mp finite.2 _ m)⟩

/-- In particular, this applies to arbitrary declarative choices of the three rings. -/
theorem rotation_only {l₁ l₂ l₃ : Patch}
    (h₁ : Declarative.ring root l₁) (h₂ : Declarative.ring l₁ l₂)
    (h₃ : Declarative.ring l₂ l₃) (r : reflected l₃ = false) :
    Alternative S ∧ Realizes S l₃ :=
  conditional (checked (List.mem_flatMap.mpr ⟨l₂,List.mem_flatMap.mpr
    ⟨l₁,Declarative.listed h₁,Declarative.listed h₂⟩,Declarative.listed h₃⟩) r)

/-- For a declarative triple, the reflection test exactly distinguishes rigidity. -/
theorem dichotomy {l₁ l₂ l₃ : Patch}
    (h₁ : Declarative.ring root l₁) (h₂ : Declarative.ring l₁ l₂)
    (h₃ : Declarative.ring l₂ l₃) :
    (∃ A, Alternative A ∧ Realizes A l₃) ↔ reflected l₃ = false := by
  constructor
  · rintro ⟨A,⟨K,non,env,conn,reg,ne⟩,phys⟩
    cases r : reflected l₃ with
    | false => rfl
    | true => exact False.elim (ne (Declarative.regular_rigidity h₁ h₂ h₃ r A K non env phys conn reg))
  · exact fun r => ⟨S,rotation_only h₁ h₂ h₃ r⟩
#print axioms classified
#print axioms valid
#print axioms conditional
#print axioms witness
#print axioms rotation_only
#print axioms dichotomy
end
end D30
