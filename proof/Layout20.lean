import All20
namespace All20
open D20
def group (w : String) := ((D20.records w).getD []).map D20.Rec.patch
def layouts := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14].flatMap group
end All20
