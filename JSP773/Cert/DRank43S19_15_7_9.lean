module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_18_0
public import JSP773.Cert.BasisY_14_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S19_15_7_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_18_0
open JSP773.R43.BasisY_14_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "18 14 0 1 7 9 0 4 9" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 18 14 0 1 7 9 0 4 9 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 18 14 0 1 7 9 :=
  ⟨0, 4, 9, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (19-1) (15-1) u v 7 9 := ⟨_, _, cert⟩
end JSP773.R43.S19_15_7_9
