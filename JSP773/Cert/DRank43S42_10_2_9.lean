module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_41_1
public import JSP773.Cert.BasisY_9_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S42_10_2_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_41_1
open JSP773.R43.BasisY_9_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (3, 5, 1), (3, 5, 3), (3, 5, 5), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (3, 7, 1), (3, 7, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "41 9 0 1 2 9 0 34 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;3 1 1;3 1 3;3 1 5;3 1 7;0 2 0;0 2 2;0 2 4;0 2 6;3 3 1;3 3 3;3 3 5;3 3 7;0 4 0;0 4 2;0 4 4;0 4 6;3 5 1;3 5 3;3 5 5;0 6 0;0 6 2;0 6 4;0 6 6;3 7 1;3 7 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 41 9 0 1 2 9 0 34 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 41 9 0 1 2 9 :=
  ⟨0, 34, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (42-1) (10-1) u v 2 9 := ⟨_, _, cert⟩
end JSP773.R43.S42_10_2_9
