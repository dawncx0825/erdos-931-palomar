module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_87_1
public import JSP773.Cert.BasisY_9_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S88_10_1_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_87_1
open JSP773.R43.BasisY_9_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (3, 5, 1), (3, 5, 3), (3, 5, 5), (3, 5, 7), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (3, 7, 1), (3, 7, 3), (3, 7, 5), (3, 7, 7), (0, 8, 0), (0, 8, 2), (0, 8, 4), (0, 8, 6), (3, 9, 1), (3, 9, 3), (3, 9, 5), (3, 9, 7), (0, 10, 0), (0, 10, 2), (0, 10, 4), (3, 11, 1), (3, 11, 3), (3, 11, 5), (3, 11, 7), (0, 12, 0), (0, 12, 2), (0, 12, 4), (3, 13, 1), (3, 13, 3), (3, 13, 5), (3, 13, 7)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "87 9 0 1 1 9 0 64 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;3 1 1;3 1 3;3 1 5;3 1 7;0 2 0;0 2 2;0 2 4;0 2 6;3 3 1;3 3 3;3 3 5;3 3 7;0 4 0;0 4 2;0 4 4;0 4 6;3 5 1;3 5 3;3 5 5;3 5 7;0 6 0;0 6 2;0 6 4;0 6 6;3 7 1;3 7 3;3 7 5;3 7 7;0 8 0;0 8 2;0 8 4;0 8 6;3 9 1;3 9 3;3 9 5;3 9 7;0 10 0;0 10 2;0 10 4;3 11 1;3 11 3;3 11 5;3 11 7;0 12 0;0 12 2;0 12 4;3 13 1;3 13 3;3 13 5;3 13 7"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 87 9 0 1 1 9 0 64 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 87 9 0 1 1 9 :=
  ⟨0, 64, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (88-1) (10-1) u v 1 9 := ⟨_, _, cert⟩
end JSP773.R43.S88_10_1_9
