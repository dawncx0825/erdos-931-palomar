module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_41_1
public import JSP773.Cert.BasisY_13_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S42_14_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_41_1
open JSP773.R43.BasisY_13_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 1, 9), (3, 1, 11), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (3, 3, 9), (3, 3, 11), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (3, 5, 1), (3, 5, 3), (3, 5, 5), (3, 5, 7), (3, 5, 9), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (3, 7, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "41 13 0 1 1 3 0 32 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;3 1 1;3 1 3;3 1 5;3 1 7;3 1 9;3 1 11;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;3 3 1;3 3 3;3 3 5;3 3 7;3 3 9;3 3 11;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;3 5 1;3 5 3;3 5 5;3 5 7;3 5 9;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;3 7 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 41 13 0 1 1 3 0 32 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 41 13 0 1 1 3 :=
  ⟨0, 32, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (42-1) (14-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S42_14_1_3
