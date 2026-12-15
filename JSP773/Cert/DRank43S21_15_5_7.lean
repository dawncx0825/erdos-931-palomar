module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_20_0
public import JSP773.Cert.BasisY_14_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S21_15_5_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_20_0
open JSP773.R43.BasisY_14_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (0, 2, 7), (3, 2, 7)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "20 14 0 1 5 7 0 4 9" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;0 2 7;3 2 7"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 20 14 0 1 5 7 0 4 9 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 20 14 0 1 5 7 :=
  ⟨0, 4, 9, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (21-1) (15-1) u v 5 7 := ⟨_, _, cert⟩
end JSP773.R43.S21_15_5_7
