import Example30
open D20 Enum20
namespace D41
open Declarative

def selects (bad : Array (List Nat)) (rows : List (List Nat)) (ids : List Nat) : Bool :=
  decide ids.Nodup &&
  rows.all (fun r => ids.any r.contains && ids.all (fun i => ids.all (fun j =>
    !(r.contains i) || !(r.contains j) || i == j))) &&
  ids.all (fun i => rows.any (·.contains i)) &&
  ids.all (fun i => ids.all (fun j => j == i || !(bad[i]!.contains j)))
theorem selected {bad : Array (List Nat)} {rows : List (List Nat)} {ids : List Nat}
    (h : selects bad rows ids = true) : ids.Nodup ∧ Selection bad rows (· ∈ ids) := by
  simp only [selects,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨nd,cov⟩,rel⟩,com⟩ := h
  refine ⟨nd,⟨?_,?_,?_,?_⟩⟩
  · intro r hr
    obtain ⟨i,hi,m⟩ := (cov r hr).1
    exact ⟨i,m,hi⟩
  · intro r hr i ir j jr hi hj
    rcases (cov r hr).2 i hi j hj with (a|a)|a
    · simp [ir] at a
    · simp [jr] at a
    · exact a
  · exact rel
  · intro i j hi hj ne m
    rcases com i hi j hj with a|a
    · exact ne a
    · simp [m] at a

/-- Every solution returned by the search for the next ring satisfies the declarative conditions. -/
def sound (l : Patch) : Bool :=
  let fixed := (allP l).map piece
  let used := fixed.flatMap Piece.inside
  let frontier := (fixed.flatMap Piece.rim).eraseDups.filter (!used.contains ·)
  let candidates := (l.2.flatMap fun p => dictionary.map (compose p)).eraseDups
  let pieces := (candidates.map piece).filter fun q =>
    q.inside.any frontier.contains && fixed.all (compatible q)
  let ar := pieces.toArray
  let indices := List.range ar.size
  let bad := ar.map fun p => indices.filter fun i => !(compatible p ar[i]!)
  let rows := frontier.map fun z => indices.filter fun i => ar[i]!.inside.contains z
  (exactRows bad rows.length rows).all (selects bad rows)
theorem converse {l k : Patch} (s : sound l = true) (h : k ∈ extend l) : ring l k := by
  obtain ⟨ids,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨nd,sel⟩ := selected (List.all_eq_true.mp s ids m)
  exact ⟨ids,nd,sel,rfl⟩

theorem all_sound : (root :: (first ++ second)).all sound = true := by native_decide
theorem iff_listed {l k : Patch} (h : l ∈ root :: (first ++ second)) : ring l k ↔ k ∈ extend l :=
  ⟨listed,converse (List.all_eq_true.mp all_sound l h)⟩

def One (k : Patch) := ring root k
def Two (k : Patch) := ∃ l, One l ∧ ring l k
def Three (k : Patch) := ∃ l, Two l ∧ ring l k
theorem one_iff {k : Patch} : One k ↔ k ∈ first := iff_listed List.mem_cons_self
theorem two_iff {k : Patch} : Two k ↔ k ∈ second := by
  constructor
  · rintro ⟨l,a,b⟩
    exact List.mem_flatMap.mpr ⟨l,one_iff.mp a,listed b⟩
  · intro h
    obtain ⟨l,a,b⟩ := List.mem_flatMap.mp h
    exact ⟨l,one_iff.mpr a,(iff_listed (List.mem_cons_of_mem _ (List.mem_append_left _ a))).mpr b⟩
theorem three_iff {k : Patch} : Three k ↔ k ∈ generated := by
  constructor
  · rintro ⟨l,a,b⟩
    exact List.mem_flatMap.mpr ⟨l,two_iff.mp a,listed b⟩
  · intro h
    obtain ⟨l,a,b⟩ := List.mem_flatMap.mp h
    exact ⟨l,two_iff.mpr a,(iff_listed (List.mem_cons_of_mem _ (List.mem_append_right _ a))).mpr b⟩

def completions (a : Patch) := (extend a).flatMap extend
def tallies := ((first.map (fun a => (completions a).length)).filter (· != 0)).mergeSort
def lists : Bool :=
  decide first.Nodup && decide second.Nodup && decide generated.Nodup &&
  first.length == 58 && second.length == 436 && generated.length == 686 &&
  (generated.filter R26.reflected).length == 573 &&
  (generated.filter (fun l => !R26.reflected l)).length == 113 &&
  first.all (fun a => decide (completions a).Nodup) &&
  tallies == [1,3,5,6,8,12,12,22,28,32,36,50,106,176,189]
theorem listed_counts : lists = true := by native_decide

theorem card {L : List Patch} (nd : L.Nodup) {P : Patch → Prop} (h : ∀ k, P k ↔ k ∈ L) :
    {k | P k}.ncard = L.length := by
  have e : {k | P k} = (L.toFinset : Set Patch) := by ext k; simp [h]
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]

/-- The numbers of rooted arrangements with one, two and three rings, and the split by reflections. -/
theorem counts : {k | One k}.ncard = 58 ∧ {k | Two k}.ncard = 436 ∧ {k | Three k}.ncard = 686 ∧
    {k | Three k ∧ R26.reflected k = true}.ncard = 573 ∧
    {k | Three k ∧ R26.reflected k = false}.ncard = 113 := by
  have h := listed_counts
  simp only [lists,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n1,n2⟩,n3⟩,c1⟩,c2⟩,c3⟩,c4⟩,c5⟩,_⟩,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [card n1 (fun _ => one_iff),c1]
  · rw [card n2 (fun _ => two_iff),c2]
  · rw [card n3 (fun _ => three_iff),c3]
  · rw [card (n3.filter _) (fun k => by rw [three_iff,List.mem_filter]),c4]
  · rw [card (n3.filter (fun l => !R26.reflected l)) (fun k => by rw [three_iff,List.mem_filter]; simp),c5]

/-- For each first ring the number of three-ring arrangements that begin with it, and the
sorted list of the nonzero numbers. It has fifteen entries. -/
theorem continuations :
    (∀ a, One a → {k | ∃ l, ring a l ∧ ring l k}.ncard = (completions a).length) ∧
    tallies = [1,3,5,6,8,12,12,22,28,32,36,50,106,176,189] := by
  have h := listed_counts
  simp only [lists,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨?_,h.2⟩
  intro a ha
  have m := one_iff.mp ha
  have nd := List.all_eq_true.mp h.1.2 a m
  refine card (of_decide_eq_true nd) (fun k => ?_)
  constructor
  · rintro ⟨l,p,q⟩
    exact List.mem_flatMap.mpr ⟨l,listed p,listed q⟩
  · intro hk
    obtain ⟨l,p,q⟩ := List.mem_flatMap.mp hk
    have ml : l ∈ second := List.mem_flatMap.mpr ⟨a,m,p⟩
    exact ⟨l,(iff_listed (List.mem_cons_of_mem _ (List.mem_append_left _ m))).mpr p,
      (iff_listed (List.mem_cons_of_mem _ (List.mem_append_right _ ml))).mpr q⟩
#print axioms counts
#print axioms continuations
end D41
