module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_95_0
public import JSP773.Cert.BasisY_15_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S96_16_1_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_95_0
open JSP773.R43.BasisY_15_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7), (0, 3, 9), (0, 3, 11), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10), (3, 4, 12), (3, 4, 14), (0, 5, 1), (0, 5, 3), (0, 5, 5), (0, 5, 7), (0, 5, 9), (0, 5, 11), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (3, 6, 8), (3, 6, 10), (3, 6, 12), (3, 6, 14), (0, 7, 1), (0, 7, 3), (0, 7, 5), (0, 7, 7), (0, 7, 9), (0, 7, 11), (3, 8, 0), (3, 8, 2), (3, 8, 4), (3, 8, 6), (3, 8, 8), (3, 8, 10), (3, 8, 12), (0, 9, 1), (0, 9, 3), (0, 9, 5), (0, 9, 7), (0, 9, 9), (0, 9, 11)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "95 15 1 0 1 6 0 71 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;0 3 1;0 3 3;0 3 5;0 3 7;0 3 9;0 3 11;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10;3 4 12;3 4 14;0 5 1;0 5 3;0 5 5;0 5 7;0 5 9;0 5 11;3 6 0;3 6 2;3 6 4;3 6 6;3 6 8;3 6 10;3 6 12;3 6 14;0 7 1;0 7 3;0 7 5;0 7 7;0 7 9;0 7 11;3 8 0;3 8 2;3 8 4;3 8 6;3 8 8;3 8 10;3 8 12;0 9 1;0 9 3;0 9 5;0 9 7;0 9 9;0 9 11"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 95 15 1 0 1 6 0 71 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 95 15 1 0 1 6 :=
  ⟨0, 71, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (96-1) (16-1) u v 1 6 := ⟨_, _, cert⟩
end JSP773.R43.S96_16_1_6
