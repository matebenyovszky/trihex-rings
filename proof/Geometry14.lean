import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyFinite

/- Topological and semantic reduction for finite contact data.
   The chart tables and the concrete CNF encoding are separate obligations. -/
namespace TwoPoint
open Set
variable {X I A R P : Type} [TopologicalSpace X]

theorem fill {T S : Set X} (conn : IsPreconnected T) (closed : IsClosed S)
    (inner : T ∩ S ⊆ interior S) (hit : (T ∩ S).Nonempty) : T ⊆ S := by
  intro x hx
  by_contra hn
  obtain ⟨y, hy, ys⟩ := hit
  have cov : T ⊆ interior S ∪ Sᶜ := by
    intro z hz
    by_cases h : z ∈ S
    · exact Or.inl (inner ⟨hz,h⟩)
    · exact Or.inr h
  obtain ⟨z, _, h, g⟩ := conn _ _ isOpen_interior closed.isOpen_compl cov
    ⟨y,hy,inner ⟨hy,ys⟩⟩ ⟨x,hx,hn⟩
  exact g (interior_subset h)

theorem avoid [Finite A] (C : A → Set X) (cl : ∀ a, IsClosed (C a)) :
    Dense (⋂ a, (frontier (C a))ᶜ) := by
  classical
  have aux (F : Finset A) : Dense (⋂ a ∈ F, (frontier (C a))ᶜ) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F _ ih =>
      have h := Dense.inter_of_isOpen_left (interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (cl a))) ih isClosed_frontier.isOpen_compl
      apply h.mono
      intro x hx
      apply mem_iInter.mpr
      intro b
      apply mem_iInter.mpr
      intro hb
      rcases Finset.mem_insert.mp hb with rfl | hF
      · exact hx.1
      · exact mem_iInter.mp (mem_iInter.mp hx.2 b) hF
  let _ := Fintype.ofFinite A
  simpa using aux Finset.univ

theorem sector {T G S : Set X} (op : IsOpen T) (d : Dense G)
    (cl : IsClosed S) (active : T ∩ G ⊆ S) : closure T ⊆ S := by
  apply closure_minimal _ cl
  intro x h
  exact closure_minimal active cl (op.inter_closure ⟨h, d x⟩)

def One (r : Set A) (f : A → Prop) : Prop := ∃! a, a ∈ r ∧ f a

def Tiling (D : I → Set X) : Prop :=
  (∀ x, ∃ i, x ∈ D i) ∧ ∀ i j, i ≠ j → Disjoint (interior (D i)) (interior (D j))

theorem globalize {D : I → Set X} {G : Set X} (d : Dense G)
    (lf : LocallyFinite D) (cl : ∀ i, IsClosed (D i))
    (one : ∀ x ∈ G, ∃! i, x ∈ D i) : Tiling D := by
  constructor
  · intro x
    have h : G ⊆ ⋃ i, D i := fun y hy => mem_iUnion.mpr (one y hy).exists
    exact mem_iUnion.mp (closure_minimal h (lf.isClosed_iUnion cl) (d x))
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x h k
    obtain ⟨y,⟨a,b⟩,g⟩ := d.inter_open_nonempty _
      (isOpen_interior.inter isOpen_interior) ⟨x,h,k⟩
    exact ne ((one y g).unique (interior_subset a) (interior_subset b))

/-- The active bit may use a different vertex ordering or a different point. -/
theorem row_transfer {T S : Set X} (conn : IsPreconnected T) (cl : IsClosed S)
    (inner : T ∩ S ⊆ interior S) (C : A → Set X) (r : Set A) (block : A → I)
    (reg : ∀ a b, a ∈ r → block a = block b → (T ∩ C b).Nonempty → (T ∩ S).Nonempty)
    (readout : ∀ x ∈ T, x ∈ S → ∃ a ∈ r, x ∈ C a)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T)
    {a b : A} (ha : a ∈ r) (same : block a = block b) (bit : y ∈ C b) :
    ∃ c ∈ r, x ∈ C c :=
  readout x hx (fill conn cl inner (reg a b ha same ⟨y,hy,bit⟩) hx)

def Compatible (rows : R → Set A) (inside : Set R) (block : A → I)
    (f g : A → Prop) : Prop :=
  (∀ r a b, a ∈ rows r → b ∈ rows r → f a → f b → a = b) ∧
  ∀ r ∈ inside, ∀ a ∈ rows r, ∀ b, block a = block b → (f b ∨ g b) →
    ∃ c ∈ rows r, f c

def MaskAllowed (forbid : I → I → Prop) (need : I → Set I → Prop) (m : I → Prop) : Prop :=
  (∃ i, m i) ∧ (∀ i j, forbid i j → m i → ¬ m j) ∧
  (∀ i r, need i r → m i → ∃ j ∈ r, m j)

theorem compatible_of_charts (T : Set X) (conn : IsPreconnected T)
    (U : Set X) (u : U ⊆ T) (C : A → Set X) (S : R → Set X)
    (rows : R → Set A) (inside : Set R) (block : A → I)
    (disj : ∀ r a b, a ∈ rows r → b ∈ rows r → a ≠ b → Disjoint (U ∩ C a) (U ∩ C b))
    (cl : ∀ r, IsClosed (S r)) (inner : ∀ r ∈ inside, T ∩ S r ⊆ interior (S r))
    (reg : ∀ r a b, a ∈ rows r → block a = block b → (T ∩ C b).Nonempty → (T ∩ S r).Nonempty)
    (readout : ∀ r x, x ∈ T → x ∈ S r → ∃ a ∈ rows r, x ∈ C a)
    (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) :
    Compatible rows inside block (fun a => x ∈ C a) (fun a => y ∈ C a) := by
  constructor
  · intro r a b ha hb h k
    by_contra ne
    exact Set.disjoint_left.mp (disj r a b ha hb ne) ⟨hx,h⟩ ⟨hx,k⟩
  · intro r hr a ha b eq hit
    rcases hit with h|h
    · exact row_transfer conn (cl r) (inner r hr) C (rows r) block (reg r) (readout r) (u hx) (u hx) ha eq h
    · exact row_transfer conn (cl r) (inner r hr) C (rows r) block (reg r) (readout r) (u hx) (u hy) ha eq h

/-- Semantic two-point test. Unlike a sampling argument, this quantifies over
    all generic points. Constant masks are excluded separately. -/
theorem reduce {Y B : Type} [TopologicalSpace Y] {D : P → Set Y} {G : Set Y}
    {U : Set X} (bits : X → A → Prop) (rows : R → Set A)
    (inside : Set R) (block : A → I) (phase : B → Set A)
    (noBadPair : ∀ f g, Compatible rows inside block f g →
      Compatible rows inside block g f → f ≠ g → ∀ i, One (phase i) f)
    (forbid : I → I → Prop) (need : I → Set I → Prop)
    (noMask : ∀ m, ¬ MaskAllowed forbid need m)
    (mask : (∀ x ∈ U, ∀ y ∈ U, bits x = bits y) →
       ∃ m, MaskAllowed forbid need m)
    (localPair : ∀ x ∈ U, ∀ y ∈ U, Compatible rows inside block (bits x) (bits y))
    (coordinates : (∀ x ∈ U, ∀ i, One (phase i) (bits x)) → ∀ z ∈ G, ∃! i, z ∈ D i)
    (dense : Dense G) (lf : LocallyFinite D) (cl : ∀ i, IsClosed (D i)) :
    Tiling D := by
  apply globalize dense lf cl
  apply coordinates
  intro x hx
  by_cases e : ∃ y ∈ U, bits x ≠ bits y
  · obtain ⟨y, hy, ne⟩ := e
    exact noBadPair _ _ (localPair x hx y hy) (localPair y hy x hx) ne
  · have cst : ∀ z ∈ U, ∀ y ∈ U, bits z = bits y := by
      have h : ∀ z ∈ U, bits x = bits z := fun z hz => by
        by_contra n
        exact e ⟨z,hz,n⟩
      exact fun z hz y hy => (h z hz).symm.trans (h y hy)
    obtain ⟨m,hm⟩ := mask cst
    exact False.elim (noMask m hm)

#print axioms fill
#print axioms avoid
#print axioms sector
#print axioms row_transfer
#print axioms compatible_of_charts
#print axioms reduce
end TwoPoint
