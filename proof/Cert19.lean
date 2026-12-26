import Std.Tactic.BVDecide.LRAT
namespace Cert19
open Std.Sat Std.Tactic.BVDecide
abbrev Row := List (Nat × Bool)
structure Table where
  rows : List (List Nat)
  clashes : List (Nat × Nat)
  phases : List (List Nat)
deriving Inhabited
def read (s : String) : Option Table := do
  let mut t : Table := default
  for line in s.splitOn "\n" do
    if line.isEmpty then continue
    let l ← (line.splitOn " ").mapM String.toNat?
    match l with
    | 1::r => t := {t with rows := r::t.rows}
    | [2,i,j] => t := {t with clashes := (i,j)::t.clashes}
    | 3::r => t := {t with phases := r::t.phases}
    | _ => return ← none
  return ⟨t.rows.reverse,t.clashes.reverse,t.phases.reverse⟩
def violations (r : List Nat) : List Row :=
  (r.map (fun i => (i,false))) :: r.flatMap (fun i =>
    (r.filter (fun j => decide (i < j))).map (fun j => [(i,true),(j,true)]))
def events (t : Table) := t.phases.flatMap violations
def clauses (t : Table) : List Row :=
  let v := events t
  t.rows.map (fun r => r.map (fun i => (2*i,true))) ++
  t.clashes.map (fun p => [(2*p.1,false),(2*p.2,false)]) ++
  [(List.range v.length).map (fun j => (2*j+1,true))] ++
  (List.range v.length).flatMap (fun j =>
     (v[j]?.getD []).map (fun p => [(2*j+1,false),(2*p.1,p.2)]))
def encode (t : Table) : CNF Nat := ⟨(clauses t).toArray⟩
def legal (t : Table) (f : Nat → Bool) : Prop :=
  (∀ r ∈ t.rows, ∃ i ∈ r, f i = true) ∧
  (∀ p ∈ t.clashes, f p.1=true → f p.2=false)
def conclusion (t : Table) := ∀ f, legal t f → ∀ r ∈ t.phases,
  (∃ i ∈ r, f i = true) ∧ (∀ i ∈ r, ∀ j ∈ r, i < j → f i=true → f j=false)
def assignment (f : Nat → Bool) (k n : Nat) :=
  if n%2=0 then f (n/2) else decide (n/2=k)
@[simp] theorem even (f k i) : assignment f k (2*i) = f i := by
  simp [assignment]
@[simp] theorem odd (f k i) : assignment f k (2*i+1) = decide (i=k) := by
  unfold assignment
  rw [show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]
  simp
theorem sound {t : Table} (h : (encode t).Unsat) : conclusion t := by
  intro f hf r hr
  have no : ∀ a ∈ violations r, (∀ p ∈ a, f p.1 = p.2) → False := by
    intro a ha z
    obtain ⟨k,hk⟩ := List.mem_iff_getElem.mp (show a ∈ events t from
      List.mem_flatMap.mpr ⟨r,hr,ha⟩)
    obtain ⟨hk,e⟩ := hk
    have yes : (encode t).eval (assignment f k) = true := by
      suffices H : ∀ row ∈ clauses t, row.any (fun p => assignment f k p.1 == p.2) = true from
        Array.all_eq_true.mpr (fun x hx => H _ (List.mem_toArray.mp
          (Array.mem_iff_getElem.mpr ⟨x,hx,rfl⟩)))
      intro row hy
      simp only [clauses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
        List.mem_map,List.mem_flatMap] at hy
      rcases hy with (((⟨u,hu,rfl⟩ | ⟨p,hp,rfl⟩) | rfl) | ⟨j,_,p,hp,rfl⟩)
      · obtain ⟨i,hi,v⟩ := hf.1 u hu
        exact List.any_eq_true.mpr ⟨(2*i,true),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [v]⟩
      · cases q : f p.1
        · simp [q]
        · simp [q,hf.2 p hp q]
      · exact List.any_eq_true.mpr ⟨(2*k+1,true),List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,by simp⟩
      · by_cases eq : j=k
        · subst j
          rw [List.getElem?_eq_getElem hk,e] at hp
          simp [z p hp]
        · simp [eq]
    exact Bool.noConfusion (yes.symm.trans (h _))
  constructor
  · apply Classical.byContradiction
    intro q
    apply no (r.map fun i => (i,false)) (by simp [violations])
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    cases e : f i
    · rfl
    · exact False.elim (q ⟨i,hi,e⟩)
  · intro i hi j hj lt fi
    cases e : f j
    · rfl
    · exfalso
      apply no [(i,true),(j,true)]
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr
          ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true lt⟩,rfl⟩⟩)
      · intro p hp
        simp at hp
        rcases hp with rfl|rfl <;> simp [fi,e]
def valid (s p : String) : Bool :=
  match read s, LRAT.parseLRATProof p.toUTF8 with
  | some t,.ok a => LRAT.check a (encode t)
  | _,_ => false
theorem checked (s p : String) (h : valid s p = true) :
    ∃ t, read s = some t ∧ conclusion t := by
  unfold valid at h
  split at h
  · exact ⟨_,by assumption,sound (LRAT.check_sound _ _ h)⟩
  · contradiction
#print axioms checked
end Cert19
