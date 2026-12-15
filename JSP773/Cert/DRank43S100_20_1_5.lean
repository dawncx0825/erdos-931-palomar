module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_99_1
public import JSP773.Cert.BasisY_19_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S100_20_1_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_99_1
open JSP773.R43.BasisY_19_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (0, 0, 14), (0, 0, 16), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 1, 9), (3, 1, 11), (3, 1, 13), (3, 1, 15), (3, 1, 17), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (0, 2, 14), (0, 2, 16), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (3, 3, 9), (3, 3, 11), (3, 3, 13), (3, 3, 15), (3, 3, 17), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (0, 4, 10), (0, 4, 12), (0, 4, 14), (3, 5, 1), (3, 5, 3), (3, 5, 5), (3, 5, 7), (3, 5, 9), (3, 5, 11), (3, 5, 13), (3, 5, 15), (3, 5, 17), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (0, 6, 10), (0, 6, 12), (0, 6, 14), (3, 7, 1), (3, 7, 3), (3, 7, 5), (3, 7, 7), (3, 7, 9), (3, 7, 11), (3, 7, 13), (3, 7, 15), (3, 7, 17), (0, 8, 0), (0, 8, 2), (0, 8, 4), (0, 8, 6), (0, 8, 8), (0, 8, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "99 19 0 1 1 5 0 84 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;0 0 14;0 0 16;3 1 1;3 1 3;3 1 5;3 1 7;3 1 9;3 1 11;3 1 13;3 1 15;3 1 17;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;0 2 14;0 2 16;3 3 1;3 3 3;3 3 5;3 3 7;3 3 9;3 3 11;3 3 13;3 3 15;3 3 17;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;0 4 10;0 4 12;0 4 14;3 5 1;3 5 3;3 5 5;3 5 7;3 5 9;3 5 11;3 5 13;3 5 15;3 5 17;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;0 6 10;0 6 12;0 6 14;3 7 1;3 7 3;3 7 5;3 7 7;3 7 9;3 7 11;3 7 13;3 7 15;3 7 17;0 8 0;0 8 2;0 8 4;0 8 6;0 8 8;0 8 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 99 19 0 1 1 5 0 84 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 99 19 0 1 1 5 :=
  ⟨0, 84, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (100-1) (20-1) u v 1 5 := ⟨_, _, cert⟩
end JSP773.R43.S100_20_1_5
