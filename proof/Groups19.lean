import Cert19
open Cert19
namespace Groups19
def table0 := include_str "proofs/g00.table"
def proof0 := include_str "proofs/g00.lrat"
theorem group0 : ∃ t, read table0 = some t ∧ conclusion t :=
  checked table0 proof0 (by native_decide)
#print axioms group0
def table1 := include_str "proofs/g01.table"
def proof1 := include_str "proofs/g01.lrat"
theorem group1 : ∃ t, read table1 = some t ∧ conclusion t :=
  checked table1 proof1 (by native_decide)
#print axioms group1
def table2 := include_str "proofs/g02.table"
def proof2 := include_str "proofs/g02.lrat"
theorem group2 : ∃ t, read table2 = some t ∧ conclusion t :=
  checked table2 proof2 (by native_decide)
#print axioms group2
def table3 := include_str "proofs/g03.table"
def proof3 := include_str "proofs/g03.lrat"
theorem group3 : ∃ t, read table3 = some t ∧ conclusion t :=
  checked table3 proof3 (by native_decide)
#print axioms group3
def table4 := include_str "proofs/g04.table"
def proof4 := include_str "proofs/g04.lrat"
theorem group4 : ∃ t, read table4 = some t ∧ conclusion t :=
  checked table4 proof4 (by native_decide)
#print axioms group4
def table5 := include_str "proofs/g05.table"
def proof5 := include_str "proofs/g05.lrat"
theorem group5 : ∃ t, read table5 = some t ∧ conclusion t :=
  checked table5 proof5 (by native_decide)
#print axioms group5
def table6 := include_str "proofs/g06.table"
def proof6 := include_str "proofs/g06.lrat"
theorem group6 : ∃ t, read table6 = some t ∧ conclusion t :=
  checked table6 proof6 (by native_decide)
#print axioms group6
def table7 := include_str "proofs/g07.table"
def proof7 := include_str "proofs/g07.lrat"
theorem group7 : ∃ t, read table7 = some t ∧ conclusion t :=
  checked table7 proof7 (by native_decide)
#print axioms group7
def table8 := include_str "proofs/g08.table"
def proof8 := include_str "proofs/g08.lrat"
theorem group8 : ∃ t, read table8 = some t ∧ conclusion t :=
  checked table8 proof8 (by native_decide)
#print axioms group8
def table9 := include_str "proofs/g09.table"
def proof9 := include_str "proofs/g09.lrat"
theorem group9 : ∃ t, read table9 = some t ∧ conclusion t :=
  checked table9 proof9 (by native_decide)
#print axioms group9
def table10 := include_str "proofs/g10.table"
def proof10 := include_str "proofs/g10.lrat"
theorem group10 : ∃ t, read table10 = some t ∧ conclusion t :=
  checked table10 proof10 (by native_decide)
#print axioms group10
def table11 := include_str "proofs/g11.table"
def proof11 := include_str "proofs/g11.lrat"
theorem group11 : ∃ t, read table11 = some t ∧ conclusion t :=
  checked table11 proof11 (by native_decide)
#print axioms group11
def table12 := include_str "proofs/g12.table"
def proof12 := include_str "proofs/g12.lrat"
theorem group12 : ∃ t, read table12 = some t ∧ conclusion t :=
  checked table12 proof12 (by native_decide)
#print axioms group12
def table13 := include_str "proofs/g13.table"
def proof13 := include_str "proofs/g13.lrat"
theorem group13 : ∃ t, read table13 = some t ∧ conclusion t :=
  checked table13 proof13 (by native_decide)
#print axioms group13
def table14 := include_str "proofs/g14.table"
def proof14 := include_str "proofs/g14.lrat"
theorem group14 : ∃ t, read table14 = some t ∧ conclusion t :=
  checked table14 proof14 (by native_decide)
#print axioms group14
end Groups19
