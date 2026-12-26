import Enum20

/- A trace-free bound on the executable search. Contains no native checks. -/
namespace Enum20

def smallest (row : List Nat) (rest : List (List Nat)) :=
  rest.foldl (fun u v => if v.length < u.length then v else u) row

theorem smallest_mem (row : List Nat) (rest : List (List Nat)) :
    smallest row rest ∈ row :: rest := by
  induction rest generalizing row with
  | nil => exact List.mem_cons_self
  | cons a r ih =>
    let z := if a.length < row.length then a else row
    change smallest z r ∈ row :: a :: r
    rcases List.mem_cons.mp (ih z) with e|e
    · rw [e]
      unfold z
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem one_less (bad : Array (List Nat)) (rows : List (List Nat)) (i : Nat)
    (h : ∃ r ∈ rows, i ∈ r) :
    (reduceRows bad rows i).length < rows.length := by
  unfold reduceRows
  induction rows with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.filterMap_cons,List.length_cons]
    split
    · simp
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    · rename_i hn
      obtain ⟨r,hr,hi⟩ := h
      rcases List.mem_cons.mp hr with e|e
      · subst r
        simp [hi] at hn
      · simpa using ih ⟨r,e,hi⟩

theorem decreasing (bad : Array (List Nat)) (row : List Nat) (rest : List (List Nat))
    (i : Nat) (hi : i ∈ smallest row rest) :
    (reduceRows bad (row :: rest) i).length ≤ rest.length :=
  Nat.le_of_lt_succ (one_less bad (row::rest) i ⟨_,smallest_mem row rest,hi⟩)

private theorem flatEq {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem enough (bad : Array (List Nat)) (k j : Nat) (rows : List (List Nat))
    (h : rows.length ≤ k) (g : rows.length ≤ j) :
    exactRows bad k rows = exactRows bad j rows := by
  induction k generalizing rows j with
  | zero =>
    have : rows = [] := by simpa using h
    subst rows
    cases j <;> rfl
  | succ k ih =>
    cases rows with
    | nil => cases j <;> rfl
    | cons row rest =>
      cases j with
      | zero => simp at g
      | succ j =>
        rw [List.length_cons] at h g
        rw [exactRows,exactRows]
        refine flatEq fun i hi => ?_
        have e := decreasing bad row rest i hi
        exact congrArg (List.map (i :: ·)) (ih _ _ (Nat.le_trans e (Nat.le_of_succ_le_succ h))
          (Nat.le_trans e (Nat.le_of_succ_le_succ g)))

/-- An exact selection covers every row, with no superfluous choices.
The conflict test must hold in either direction between distinct choices. -/
structure Selection (bad : Array (List Nat)) (rows : List (List Nat)) (S : Nat → Prop) : Prop where
  covers : ∀ r ∈ rows, ∃ i ∈ r, S i
  unique : ∀ r ∈ rows, ∀ i ∈ r, ∀ j ∈ r, S i → S j → i = j
  relevant : ∀ i, S i → ∃ r ∈ rows, i ∈ r
  compatible : ∀ i j, S i → S j → j ≠ i → j ∉ bad[i]!

private theorem kept {bad : Array (List Nat)} {rows : List (List Nat)}
    {i : Nat} {S : Nat → Prop} (h : Selection bad rows S) (hi : S i) :
    Selection bad (reduceRows bad rows i) (fun j => j ≠ i ∧ S j) := by
  have desc (r : List Nat) (hr : r ∈ reduceRows bad rows i) :
      ∃ u ∈ rows, i ∉ u ∧ r = u.filter (!bad[i]!.contains ·) := by
    obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp hr
    refine ⟨u,hu,?_⟩
    by_cases e : i ∈ u
    · simp [e] at eq
    · exact ⟨e,by simpa only [if_neg (show ¬ (u.contains i = true) by simpa),Option.some.injEq] using eq.symm⟩
  constructor
  · intro r hr
    obtain ⟨u,hu,no,rfl⟩ := desc r hr
    obtain ⟨j,hj,hS⟩ := h.covers u hu
    have ne : j ≠ i := fun e => no (e ▸ hj)
    exact ⟨j,List.mem_filter.mpr ⟨hj,by simp [h.compatible i j hi hS ne]⟩,ne,hS⟩
  · intro r hr j hj k hk sj sk
    obtain ⟨u,hu,_,rfl⟩ := desc r hr
    exact h.unique u hu j (List.mem_filter.mp hj).1 k (List.mem_filter.mp hk).1 sj.2 sk.2
  · rintro j ⟨ne,sj⟩
    obtain ⟨u,hu,hj⟩ := h.relevant j sj
    have no : i ∉ u := fun hit => ne (h.unique u hu j hj i hit sj hi)
    refine ⟨u.filter (!bad[i]!.contains ·),List.mem_filterMap.mpr ⟨u,hu,?_⟩,?_⟩
    · simp [no]
    · exact List.mem_filter.mpr ⟨hj,by simp [h.compatible i j hi sj ne]⟩
  · intro j k sj sk ne
    exact h.compatible j k sj.2 sk.2 ne

theorem exhaustive (bad : Array (List Nat)) (k : Nat) (rows : List (List Nat))
    (S : Nat → Prop) (h : Selection bad rows S) (fuel : rows.length ≤ k) :
    ∃ sol ∈ exactRows bad k rows, sol.Nodup ∧ ∀ i, i ∈ sol ↔ S i := by
  induction k generalizing rows S with
  | zero =>
    have z : rows = [] := by simpa using fuel
    subst rows
    exact ⟨[],List.mem_cons_self,.nil,fun i => ⟨by simp,fun si => by simpa using h.relevant i si⟩⟩
  | succ k ih =>
    cases rows with
    | nil =>
      exact ⟨[],List.mem_cons_self,.nil,fun i => ⟨by simp,fun si => by simpa using h.relevant i si⟩⟩
    | cons row rest =>
      obtain ⟨i,hi,si⟩ := h.covers _ (smallest_mem row rest)
      obtain ⟨sol,m,nd,cover⟩ := ih _ _ (kept h si)
        (Nat.le_trans (decreasing bad row rest i hi) (Nat.le_of_succ_le_succ fuel))
      rw [exactRows]
      refine ⟨i::sol,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨sol,m,rfl⟩⟩,
        List.nodup_cons.mpr ⟨fun e => ((cover i).mp e).1 rfl,nd⟩,?_⟩
      intro j
      rw [List.mem_cons,cover]
      by_cases ji : j = i
      · simp [ji,si]
      · simp [ji]

#print axioms exhaustive
#print axioms decreasing
#print axioms enough
end Enum20
