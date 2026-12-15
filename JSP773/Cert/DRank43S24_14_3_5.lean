module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_23_1
public import JSP773.Cert.BasisY_13_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S24_14_3_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_23_1
open JSP773.R43.BasisY_13_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 1, 9), (3, 1, 11), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (3, 3, 9)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "23 13 0 1 3 5 0 14 2" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;3 1 1;3 1 3;3 1 5;3 1 7;3 1 9;3 1 11;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;3 3 1;3 3 3;3 3 5;3 3 7;3 3 9"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 23 13 0 1 3 5 0 14 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 23 13 0 1 3 5 :=
  ⟨0, 14, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (24-1) (14-1) u v 3 5 := ⟨_, _, cert⟩
end JSP773.R43.S24_14_3_5
