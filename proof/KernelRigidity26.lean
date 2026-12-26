import Ready26
import KernelSample26
import Admissible20
open R26Kernel H20 D20 Set P20 M20 Enum20
namespace R26
noncomputable section
/-- Profiles with one offset per parity. In a reflected patch the offsets agree. -/
def Profiles (l : Patch) (S : Set Pt) := ∃ X : Set Pt, Wall23.many X ∧ X ⊆ J ∧
  ∀ x ∈ X, ∃ u ∈ V, ∃ v ∈ V, (reflected l = true → u = v) ∧
    ∀ g ∈ spins, ∀ z : Cell, castZ z + orient g (castZ (if g < 6 then u else v) + x)
      ∈ interior S ↔ z ∈ B

theorem on_patch {l : Patch} (hl : l ∈ All20.layouts) {S : Set Pt}
    (K : IsCompact S) (non : (interior S).Nonempty)
    (env : Support S) (phys : Realizes S l) : Profiles l S := by
  obtain ⟨r,t,rfl,h,law⟩ := ready l hl
  refine ⟨G S t,denseG K _,fun _ hx => hx.1,fun x hx => ?_⟩
  have f := law _ (incidence h K non env phys x hx.1 (old hx))
  by_cases e : reflected r.patch = true
  · obtain ⟨u,hu,lev⟩ := agree hl e f (safe phys hx)
    exact ⟨u,hu,u,hu,fun _ => rfl,decode hx env hu hu lev⟩
  · obtain ⟨u,hu,v,hv,lev⟩ := f
    exact ⟨u,hu,v,hv,fun a => False.elim (e a),decode hx env hu hv lev⟩

theorem reflects (n : Cell) (hn : Wall23.K n n = 2) :
    ∃ g ∈ spins, ∀ y : Pt, Wall23.mirror n y = orient g y := by
  obtain ⟨a,b⟩ := n
  simp only [Wall23.K] at hn
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    have h : 3*a^2 ≤ 4 := by nlinarith [sq_nonneg (a+2*b)]
    constructor <;> by_contra! h' <;> nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    have h : 3*b^2 ≤ 4 := by nlinarith [sq_nonneg (2*a+b)]
    constructor <;> by_contra! h' <;> nlinarith
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  refine ⟨(if a = 0 then 10 else if b = 0 then 8 else 6),?_,?_⟩
  · split
    · decide
    · split <;> decide
  intro y
  rw [M20.lin]
  interval_cases a <;> interval_cases b <;> norm_num at hn
  all_goals ext <;> norm_num [Wall23.mirror,Wall23.L,castZ,e,f,dir] <;> ring

theorem consequence {l : Patch} {S : Set Pt} (profiles : Profiles l S)
    (mirror : reflected l = true) (conn : IsPreconnected (interior S)) :
    closure (interior S) = Wall23.hexUnion B := by
  obtain ⟨X,d,_,hs⟩ := profiles
  have both : ∀ x ∈ X, ∃ u : Cell, ∀ g ∈ spins, ∀ z : Cell,
      castZ z + orient g (castZ u + x) ∈ interior S ↔ z ∈ B := by
    intro x hx
    obtain ⟨u,_,v,_,eq,m⟩ := hs x hx
    have e := eq mirror
    subst v
    exact ⟨u,by simpa only [ite_self] using m⟩
  have total : ∀ x : Pt, ∃ u : Cell, x ∈ X → ∀ g ∈ spins, ∀ z : Cell,
      castZ z + orient g (castZ u + x) ∈ interior S ↔ z ∈ B := by
    intro x
    by_cases h : x ∈ X
    · obtain ⟨u,a⟩ := both x h
      exact ⟨u,fun _ => a⟩
    · exact ⟨0,fun m => False.elim (h m)⟩
  choose offset law using total
  have fin : B.Finite := List.finite_toSet Enum20.base
  have ne : B.Nonempty := ⟨(0,0),List.mem_cons_self⟩
  apply Wall23.linked fin ne conn d offset
  · intro x hx n hn z
    obtain ⟨g,hg,e⟩ := reflects n hn
    rw [e]
    exact law x hx g hg z
  · intro x hx z
    exact law x hx 0 (by decide) z
#print axioms consequence
end
end R26
namespace Declarative
open R26
theorem profiles {l₁ l₂ l₃ : Patch}
    (h₁ : ring root l₁) (h₂ : ring l₁ l₂) (h₃ : ring l₂ l₃)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l₃) : Profiles l₃ S :=
  on_patch (Enum20.certified _ (List.mem_flatMap.mpr ⟨l₂,
    List.mem_flatMap.mpr ⟨l₁,listed h₁,listed h₂⟩,listed h₃⟩)) K non support physical

theorem rigidity {l₁ l₂ l₃ : Patch}
    (h₁ : ring root l₁) (h₂ : ring l₁ l₂) (h₃ : ring l₂ l₃)
    (mirror : reflected l₃ = true)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l₃)
    (conn : IsPreconnected (interior S)) :
    closure (interior S) = Wall23.hexUnion B :=
  consequence (profiles h₁ h₂ h₃ S K non support physical) mirror conn

theorem regular_rigidity {l₁ l₂ l₃ : Patch}
    (h₁ : ring root l₁) (h₂ : ring l₁ l₂) (h₃ : ring l₂ l₃)
    (mirror : reflected l₃ = true)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l₃)
    (conn : IsPreconnected (interior S)) (regular : closure (interior S) = S) :
    S = Wall23.hexUnion B :=
  regular.symm.trans (rigidity h₁ h₂ h₃ mirror S K non support physical conn)
#print axioms profiles
#print axioms regular_rigidity
end Declarative

