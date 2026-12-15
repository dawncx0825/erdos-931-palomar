module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_60_0
public import JSP773.Cert.BasisY_36_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S61_37_3_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_60_0
open JSP773.R43.BasisY_36_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 0, 13), (3, 0, 13), (0, 0, 15), (3, 0, 15), (0, 0, 17), (3, 0, 17), (0, 0, 19), (3, 0, 19), (0, 0, 21), (3, 0, 21), (0, 0, 23), (3, 0, 23), (0, 0, 25), (3, 0, 25), (0, 0, 27), (3, 0, 27), (0, 0, 29), (3, 0, 29), (0, 0, 31), (3, 0, 31), (0, 0, 33), (3, 0, 33), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (0, 2, 7), (3, 2, 7), (0, 2, 9), (3, 2, 9), (0, 2, 11), (3, 2, 11), (0, 2, 13), (3, 2, 13), (0, 2, 15), (3, 2, 15), (0, 2, 17), (3, 2, 17), (0, 2, 19), (3, 2, 19), (0, 2, 21), (3, 2, 21), (0, 2, 23), (3, 2, 23), (0, 2, 25), (3, 2, 25)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "60 36 0 1 3 5 0 52 3" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 0 13;3 0 13;0 0 15;3 0 15;0 0 17;3 0 17;0 0 19;3 0 19;0 0 21;3 0 21;0 0 23;3 0 23;0 0 25;3 0 25;0 0 27;3 0 27;0 0 29;3 0 29;0 0 31;3 0 31;0 0 33;3 0 33;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;0 2 7;3 2 7;0 2 9;3 2 9;0 2 11;3 2 11;0 2 13;3 2 13;0 2 15;3 2 15;0 2 17;3 2 17;0 2 19;3 2 19;0 2 21;3 2 21;0 2 23;3 2 23;0 2 25;3 2 25"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 60 36 0 1 3 5 0 52 3 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 60 36 0 1 3 5 :=
  ⟨0, 52, 3, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (61-1) (37-1) u v 3 5 := ⟨_, _, cert⟩
end JSP773.R43.S61_37_3_5
