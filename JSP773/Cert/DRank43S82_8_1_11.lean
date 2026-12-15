module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_81_1
public import JSP773.Cert.BasisY_7_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S82_8_1_11
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_81_1
open JSP773.R43.BasisY_7_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (3, 1, 1), (3, 1, 3), (3, 1, 5), (0, 2, 0), (0, 2, 2), (0, 2, 4), (3, 3, 1), (3, 3, 3), (3, 3, 5), (0, 4, 0), (0, 4, 2), (0, 4, 4), (3, 5, 1), (3, 5, 3), (3, 5, 5), (0, 6, 0), (0, 6, 2), (0, 6, 4), (3, 7, 1), (3, 7, 3), (3, 7, 5), (0, 8, 0), (0, 8, 2), (0, 8, 4), (3, 9, 1), (3, 9, 3), (3, 9, 5), (0, 10, 0), (0, 10, 2), (0, 10, 4), (3, 11, 1), (3, 11, 3), (3, 11, 5), (0, 12, 0), (0, 12, 2), (0, 12, 4), (3, 13, 1), (3, 13, 3), (3, 13, 5), (0, 14, 0), (0, 14, 2), (0, 14, 4), (3, 15, 1), (3, 15, 3), (3, 15, 5), (0, 16, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "81 7 0 1 1 11 0 60 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;3 1 1;3 1 3;3 1 5;0 2 0;0 2 2;0 2 4;3 3 1;3 3 3;3 3 5;0 4 0;0 4 2;0 4 4;3 5 1;3 5 3;3 5 5;0 6 0;0 6 2;0 6 4;3 7 1;3 7 3;3 7 5;0 8 0;0 8 2;0 8 4;3 9 1;3 9 3;3 9 5;0 10 0;0 10 2;0 10 4;3 11 1;3 11 3;3 11 5;0 12 0;0 12 2;0 12 4;3 13 1;3 13 3;3 13 5;0 14 0;0 14 2;0 14 4;3 15 1;3 15 3;3 15 5;0 16 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 81 7 0 1 1 11 0 60 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 81 7 0 1 1 11 :=
  ⟨0, 60, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (82-1) (8-1) u v 1 11 := ⟨_, _, cert⟩
end JSP773.R43.S82_8_1_11
