module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_52_0
public import JSP773.Cert.BasisY_22_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S53_23_3_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_52_0
open JSP773.R43.BasisY_22_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 0, 13), (3, 0, 13), (0, 0, 15), (3, 0, 15), (0, 0, 17), (3, 0, 17), (0, 0, 19), (3, 0, 19), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (0, 2, 7), (3, 2, 7), (0, 2, 9), (3, 2, 9), (0, 2, 11), (3, 2, 11), (0, 2, 13), (3, 2, 13), (0, 2, 15), (3, 2, 15), (0, 2, 17), (3, 2, 17), (0, 2, 19), (3, 2, 19), (0, 4, 1), (3, 4, 1), (0, 4, 3), (3, 4, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "52 22 0 1 3 7 0 40 3" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 0 13;3 0 13;0 0 15;3 0 15;0 0 17;3 0 17;0 0 19;3 0 19;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;0 2 7;3 2 7;0 2 9;3 2 9;0 2 11;3 2 11;0 2 13;3 2 13;0 2 15;3 2 15;0 2 17;3 2 17;0 2 19;3 2 19;0 4 1;3 4 1;0 4 3;3 4 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 52 22 0 1 3 7 0 40 3 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 52 22 0 1 3 7 :=
  ⟨0, 40, 3, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (53-1) (23-1) u v 3 7 := ⟨_, _, cert⟩
end JSP773.R43.S53_23_3_7
