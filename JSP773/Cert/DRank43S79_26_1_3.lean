module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_78_0
public import JSP773.Cert.BasisY_25_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S79_26_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_78_0
open JSP773.R43.BasisY_25_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (0, 0, 7), (3, 0, 8), (0, 0, 9), (3, 0, 10), (0, 0, 11), (3, 0, 12), (0, 0, 13), (3, 0, 14), (0, 0, 15), (3, 0, 16), (0, 0, 17), (3, 0, 18), (0, 0, 19), (3, 0, 20), (0, 0, 21), (3, 0, 22), (3, 0, 24), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6), (0, 2, 7), (3, 2, 8), (0, 2, 9), (3, 2, 10), (0, 2, 11), (3, 2, 12), (0, 2, 13), (3, 2, 14), (0, 2, 15), (3, 2, 16), (0, 2, 17), (3, 2, 18), (0, 2, 19), (3, 2, 20), (0, 2, 21), (3, 2, 22), (3, 2, 24), (3, 4, 0), (0, 4, 1), (3, 4, 2), (0, 4, 3), (3, 4, 4), (0, 4, 5), (3, 4, 6), (0, 4, 7), (3, 4, 8), (0, 4, 9), (3, 4, 10), (0, 4, 11), (3, 4, 12), (0, 4, 13), (3, 4, 14), (0, 4, 15), (3, 4, 16), (0, 4, 17), (3, 4, 18), (0, 4, 19), (3, 4, 20), (3, 4, 22), (3, 6, 0), (0, 6, 1), (3, 6, 2), (0, 6, 3), (3, 6, 4), (0, 6, 5)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "78 25 0 0 1 3 0 64 1" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;0 0 7;3 0 8;0 0 9;3 0 10;0 0 11;3 0 12;0 0 13;3 0 14;0 0 15;3 0 16;0 0 17;3 0 18;0 0 19;3 0 20;0 0 21;3 0 22;3 0 24;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6;0 2 7;3 2 8;0 2 9;3 2 10;0 2 11;3 2 12;0 2 13;3 2 14;0 2 15;3 2 16;0 2 17;3 2 18;0 2 19;3 2 20;0 2 21;3 2 22;3 2 24;3 4 0;0 4 1;3 4 2;0 4 3;3 4 4;0 4 5;3 4 6;0 4 7;3 4 8;0 4 9;3 4 10;0 4 11;3 4 12;0 4 13;3 4 14;0 4 15;3 4 16;0 4 17;3 4 18;0 4 19;3 4 20;3 4 22;3 6 0;0 6 1;3 6 2;0 6 3;3 6 4;0 6 5"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 78 25 0 0 1 3 0 64 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 78 25 0 0 1 3 :=
  ⟨0, 64, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (79-1) (26-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S79_26_1_3
