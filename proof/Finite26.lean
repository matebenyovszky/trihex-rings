import Enum20Fuel
open Enum20 D20 Cert19
namespace R26
def idx := List.range 144
def V : List Z := [(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0)]
def shifted (u v : Z) (i : Nat) : Bool :=
  let c := col i
  base.contains (delta (D20.mul c.1 (if c.1 < 6 then u else v)) c.2)
def adj (t : Table) := (idx.map (fun i =>
  t.clashes.flatMap (fun p => if p.1 == i then [p.2] else if p.2 == i then [p.1] else []))).toArray
def clique (t : Table) :=
  let A := adj t
  idx.all (fun i => t.rows.any (·.contains i)) &&
  t.rows.all (fun r => r.all (fun i => idx.contains i &&
    r.all (fun j => (i == j) || A[i]!.contains j)))
def sol (t : Table) := exactRows (adj t) t.rows.length t.rows
def profiles (t : Table) := (sol t).all fun l => V.any fun u => V.any fun v =>
  idx.all fun i => l.contains i == shifted u v i
def passes26 (s : String) : Bool :=
  match Cert19.read s with
  | none => false
  | some t => clique t && profiles t
end R26

namespace R26
theorem incompatible {t : Table} {a : Nat → Bool} (ha : legal t a)
    {i j : Nat} (hi : i ∈ idx) (ai : a i = true) (aj : a j = true) :
    j ∉ (adj t)[i]! := by
  intro hit
  have bi : i < idx.length := by simpa [idx] using hi
  have lim : i < (adj t).size := by simpa [adj]
  rw [getElem!_pos (adj t) i lim] at hit
  simp only [adj,idx,List.getElem_toArray,List.getElem_map,List.getElem_range] at hit
  obtain ⟨⟨k,l⟩,hp,h⟩ := List.mem_flatMap.mp hit
  by_cases e : k = i
  · subst k
    have e' : j = l := by simpa using h
    subst l
    exact Bool.noConfusion (aj.symm.trans (ha.2 _ hp ai))
  · by_cases d : l = i
    · subst l
      have e' : j = k := by simpa [e] using h
      subst k
      exact Bool.noConfusion (ai.symm.trans (ha.2 _ hp aj))
    · simp [e,d] at h

def Form (a : Nat → Bool) := ∃ u ∈ V, ∃ v ∈ V, ∀ i ∈ idx, a i = shifted u v i
theorem classify {s : String} {t : Table} (ht : Cert19.read s = some t)
    (p : passes26 s = true) (a : Nat → Bool) (ha : legal t a) : Form a := by
  simp only [passes26,ht,clique,profiles,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq] at p
  obtain ⟨⟨occ,clq⟩,pr⟩ := p
  have sel : Selection (adj t) t.rows (fun i => i ∈ idx ∧ a i = true) := by
    constructor
    · intro r hr
      obtain ⟨i,hi,ai⟩ := ha.1 r hr
      exact ⟨i,hi,(clq r hr i hi).1,ai⟩
    · intro r hr i hi j hj si sj
      exact ((clq r hr i hi).2 j hj).resolve_right (incompatible ha si.1 si.2 sj.2)
    · intro i si
      exact occ i si.1
    · intro i j si sj _
      exact incompatible ha si.1 si.2 sj.2
  obtain ⟨l,m,_,law⟩ := exhaustive _ _ t.rows _ sel (Nat.le_refl _)
  obtain ⟨u,hu,v,hv,agree⟩ := pr l m
  refine ⟨u,hu,v,hv,fun i hi => ?_⟩
  rw [← agree i hi]
  exact Bool.eq_iff_iff.mpr (by simp [law,hi])
#print axioms classify
end R26
