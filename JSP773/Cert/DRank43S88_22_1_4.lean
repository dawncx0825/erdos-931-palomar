module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_87_0
public import JSP773.Cert.BasisY_21_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S88_22_1_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_87_0
open JSP773.R43.BasisY_21_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 13), (0, 1, 15), (0, 1, 17), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (3, 2, 20), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7), (0, 3, 9), (0, 3, 11), (0, 3, 13), (0, 3, 15), (0, 3, 17), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10), (3, 4, 12), (3, 4, 14), (3, 4, 16), (3, 4, 18), (0, 5, 1), (0, 5, 3), (0, 5, 5), (0, 5, 7), (0, 5, 9), (0, 5, 11), (0, 5, 13), (0, 5, 15), (0, 5, 17), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (3, 6, 8), (3, 6, 10), (3, 6, 12), (3, 6, 14), (3, 6, 16), (3, 6, 18), (0, 7, 1), (0, 7, 3), (0, 7, 5), (0, 7, 7), (0, 7, 9)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "87 21 1 0 1 4 0 71 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;0 1 13;0 1 15;0 1 17;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;3 2 20;0 3 1;0 3 3;0 3 5;0 3 7;0 3 9;0 3 11;0 3 13;0 3 15;0 3 17;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10;3 4 12;3 4 14;3 4 16;3 4 18;0 5 1;0 5 3;0 5 5;0 5 7;0 5 9;0 5 11;0 5 13;0 5 15;0 5 17;3 6 0;3 6 2;3 6 4;3 6 6;3 6 8;3 6 10;3 6 12;3 6 14;3 6 16;3 6 18;0 7 1;0 7 3;0 7 5;0 7 7;0 7 9"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 87 21 1 0 1 4 0 71 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 87 21 1 0 1 4 :=
  ⟨0, 71, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (88-1) (22-1) u v 1 4 := ⟨_, _, cert⟩
end JSP773.R43.S88_22_1_4
