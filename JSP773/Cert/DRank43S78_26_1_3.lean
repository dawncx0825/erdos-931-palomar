module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_77_1
public import JSP773.Cert.BasisY_25_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S78_26_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_77_1
open JSP773.R43.BasisY_25_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (0, 0, 14), (0, 0, 16), (0, 0, 18), (0, 0, 20), (0, 0, 22), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 1, 9), (3, 1, 11), (3, 1, 13), (3, 1, 15), (3, 1, 17), (3, 1, 19), (3, 1, 21), (3, 1, 23), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (0, 2, 14), (0, 2, 16), (0, 2, 18), (0, 2, 20), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (3, 3, 9), (3, 3, 11), (3, 3, 13), (3, 3, 15), (3, 3, 17), (3, 3, 19), (3, 3, 21), (3, 3, 23), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (0, 4, 10), (0, 4, 12), (0, 4, 14), (0, 4, 16), (0, 4, 18), (0, 4, 20), (3, 5, 1), (3, 5, 3), (3, 5, 5), (3, 5, 7), (3, 5, 9), (3, 5, 11), (3, 5, 13), (3, 5, 15), (3, 5, 17), (3, 5, 19), (3, 5, 21), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (0, 6, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "77 25 0 1 1 3 0 68 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;0 0 14;0 0 16;0 0 18;0 0 20;0 0 22;3 1 1;3 1 3;3 1 5;3 1 7;3 1 9;3 1 11;3 1 13;3 1 15;3 1 17;3 1 19;3 1 21;3 1 23;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;0 2 14;0 2 16;0 2 18;0 2 20;3 3 1;3 3 3;3 3 5;3 3 7;3 3 9;3 3 11;3 3 13;3 3 15;3 3 17;3 3 19;3 3 21;3 3 23;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;0 4 10;0 4 12;0 4 14;0 4 16;0 4 18;0 4 20;3 5 1;3 5 3;3 5 5;3 5 7;3 5 9;3 5 11;3 5 13;3 5 15;3 5 17;3 5 19;3 5 21;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;0 6 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 77 25 0 1 1 3 0 68 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 77 25 0 1 1 3 :=
  ⟨0, 68, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (78-1) (26-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S78_26_1_3
