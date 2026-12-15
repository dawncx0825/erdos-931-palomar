module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_13_1
public import JSP773.Cert.BasisY_9_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S14_10_2_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_13_1
open JSP773.R43.BasisY_9_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (3, 1, 1), (3, 1, 3), (3, 1, 5), (0, 2, 0), (0, 2, 2), (0, 2, 4), (3, 3, 1), (3, 3, 3), (0, 4, 0), (0, 4, 2), (0, 4, 4)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "13 9 0 1 2 3 0 8 2" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;3 1 1;3 1 3;3 1 5;0 2 0;0 2 2;0 2 4;3 3 1;3 3 3;0 4 0;0 4 2;0 4 4"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 13 9 0 1 2 3 0 8 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 13 9 0 1 2 3 :=
  ⟨0, 8, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (14-1) (10-1) u v 2 3 := ⟨_, _, cert⟩
end JSP773.R43.S14_10_2_3
