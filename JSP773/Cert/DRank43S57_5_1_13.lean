module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_56_1
public import JSP773.Cert.BasisY_4_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S57_5_1_13
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_56_1
open JSP773.R43.BasisY_4_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 1, 0), (3, 1, 0), (0, 1, 2), (3, 1, 2), (0, 3, 0), (3, 3, 0), (0, 3, 2), (3, 3, 2), (0, 5, 0), (3, 5, 0), (0, 5, 2), (3, 5, 2), (0, 7, 0), (3, 7, 0), (3, 7, 2), (0, 9, 0), (3, 9, 0), (3, 9, 2), (0, 11, 0), (3, 11, 0), (3, 11, 2), (0, 13, 0), (3, 13, 0), (3, 13, 2), (0, 15, 0), (3, 15, 0), (3, 15, 2), (0, 17, 0), (3, 17, 0), (3, 17, 2), (0, 19, 0), (3, 19, 0), (0, 21, 0), (3, 21, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "56 4 1 0 1 13 0 33 0" entriesX entriesY "0 1 0;3 1 0;0 1 2;3 1 2;0 3 0;3 3 0;0 3 2;3 3 2;0 5 0;3 5 0;0 5 2;3 5 2;0 7 0;3 7 0;3 7 2;0 9 0;3 9 0;3 9 2;0 11 0;3 11 0;3 11 2;0 13 0;3 13 0;3 13 2;0 15 0;3 15 0;3 15 2;0 17 0;3 17 0;3 17 2;0 19 0;3 19 0;0 21 0;3 21 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 56 4 1 0 1 13 0 33 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 56 4 1 0 1 13 :=
  ⟨0, 33, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (57-1) (5-1) u v 1 13 := ⟨_, _, cert⟩
end JSP773.R43.S57_5_1_13
