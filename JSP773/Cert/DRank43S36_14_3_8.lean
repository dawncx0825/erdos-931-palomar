module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_35_0
public import JSP773.Cert.BasisY_13_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S36_14_3_8
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_35_0
open JSP773.R43.BasisY_13_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7), (0, 3, 9), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "35 13 1 0 3 8 0 17 5" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;0 3 1;0 3 3;0 3 5;0 3 7;0 3 9;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 35 13 1 0 3 8 0 17 5 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 35 13 1 0 3 8 :=
  ⟨0, 17, 5, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (36-1) (14-1) u v 3 8 := ⟨_, _, cert⟩
end JSP773.R43.S36_14_3_8
