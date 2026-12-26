import Final20
import Enum20Fuel

open P20 H20 TwoPoint
/-- The input family is defined independently of the incidence certificates by
three rounds of the marked trihex extension algorithm in Enum20. -/
theorem three_rings_force_lattice (l : D20.Patch) (hl : l ∈ Enum20.generated)
    (S : Set Pt) (K : IsCompact S) (non : (interior S).Nonempty)
    (support : Support S) (physical : Realizes S l) : Tiling (translates S) :=
  Final20.threeRings l (Enum20.certified l hl) S K non support physical
#print axioms three_rings_force_lattice
