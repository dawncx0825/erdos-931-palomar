module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_105_1
public import JSP773.Cert.BasisY_14_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S106_15_1_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_105_1
open JSP773.R43.BasisY_14_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 1, 12), (3, 1, 14), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (3, 3, 12), (3, 3, 14), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (0, 4, 10), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 8), (3, 5, 10), (3, 5, 12), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (0, 6, 10), (3, 7, 0), (3, 7, 2), (3, 7, 4), (3, 7, 6), (3, 7, 8), (3, 7, 10), (3, 7, 12), (0, 8, 0), (0, 8, 2), (0, 8, 4), (0, 8, 6), (0, 8, 8), (0, 8, 10), (3, 9, 0), (3, 9, 2), (3, 9, 4), (3, 9, 6), (3, 9, 8), (3, 9, 10), (3, 9, 12), (0, 10, 0), (0, 10, 2), (0, 10, 4), (0, 10, 6), (0, 10, 8), (0, 10, 10), (3, 11, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "105 14 0 0 1 7 0 82 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;3 1 12;3 1 14;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;3 3 12;3 3 14;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;0 4 10;3 5 0;3 5 2;3 5 4;3 5 6;3 5 8;3 5 10;3 5 12;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;0 6 10;3 7 0;3 7 2;3 7 4;3 7 6;3 7 8;3 7 10;3 7 12;0 8 0;0 8 2;0 8 4;0 8 6;0 8 8;0 8 10;3 9 0;3 9 2;3 9 4;3 9 6;3 9 8;3 9 10;3 9 12;0 10 0;0 10 2;0 10 4;0 10 6;0 10 8;0 10 10;3 11 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 105 14 0 0 1 7 0 82 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 105 14 0 0 1 7 :=
  ⟨0, 82, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (106-1) (15-1) u v 1 7 := ⟨_, _, cert⟩
end JSP773.R43.S106_15_1_7
