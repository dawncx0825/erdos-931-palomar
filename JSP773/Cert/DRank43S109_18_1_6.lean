module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_108_0
public import JSP773.Cert.BasisY_17_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S109_18_1_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_108_0
open JSP773.R43.BasisY_17_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (0, 0, 7), (3, 0, 8), (0, 0, 9), (3, 0, 10), (0, 0, 11), (3, 0, 12), (0, 0, 13), (3, 0, 14), (3, 0, 16), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6), (0, 2, 7), (3, 2, 8), (0, 2, 9), (3, 2, 10), (0, 2, 11), (3, 2, 12), (0, 2, 13), (3, 2, 14), (3, 2, 16), (3, 4, 0), (0, 4, 1), (3, 4, 2), (0, 4, 3), (3, 4, 4), (0, 4, 5), (3, 4, 6), (0, 4, 7), (3, 4, 8), (0, 4, 9), (3, 4, 10), (0, 4, 11), (3, 4, 12), (0, 4, 13), (3, 4, 14), (3, 4, 16), (3, 6, 0), (0, 6, 1), (3, 6, 2), (0, 6, 3), (3, 6, 4), (0, 6, 5), (3, 6, 6), (0, 6, 7), (3, 6, 8), (0, 6, 9), (3, 6, 10), (0, 6, 11), (3, 6, 12), (0, 6, 13), (3, 6, 14), (3, 6, 16), (3, 8, 0), (0, 8, 1), (3, 8, 2), (0, 8, 3), (3, 8, 4), (0, 8, 5), (3, 8, 6), (0, 8, 7), (3, 8, 8), (0, 8, 9), (3, 8, 10), (0, 8, 11), (3, 8, 12), (0, 8, 13), (3, 8, 14)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "108 17 0 0 1 6 0 82 1" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;0 0 7;3 0 8;0 0 9;3 0 10;0 0 11;3 0 12;0 0 13;3 0 14;3 0 16;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6;0 2 7;3 2 8;0 2 9;3 2 10;0 2 11;3 2 12;0 2 13;3 2 14;3 2 16;3 4 0;0 4 1;3 4 2;0 4 3;3 4 4;0 4 5;3 4 6;0 4 7;3 4 8;0 4 9;3 4 10;0 4 11;3 4 12;0 4 13;3 4 14;3 4 16;3 6 0;0 6 1;3 6 2;0 6 3;3 6 4;0 6 5;3 6 6;0 6 7;3 6 8;0 6 9;3 6 10;0 6 11;3 6 12;0 6 13;3 6 14;3 6 16;3 8 0;0 8 1;3 8 2;0 8 3;3 8 4;0 8 5;3 8 6;0 8 7;3 8 8;0 8 9;3 8 10;0 8 11;3 8 12;0 8 13;3 8 14"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 108 17 0 0 1 6 0 82 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 108 17 0 0 1 6 :=
  ⟨0, 82, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (109-1) (18-1) u v 1 6 := ⟨_, _, cert⟩
end JSP773.R43.S109_18_1_6
