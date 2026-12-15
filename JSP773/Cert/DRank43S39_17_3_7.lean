module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_38_0
public import JSP773.Cert.BasisY_16_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S39_17_3_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_38_0
open JSP773.R43.BasisY_16_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 0, 13), (3, 0, 13), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (0, 2, 7), (3, 2, 7), (0, 2, 9), (3, 2, 9), (0, 2, 11), (3, 2, 11), (0, 2, 13), (3, 2, 13), (0, 4, 1), (3, 4, 1), (0, 4, 3), (3, 4, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "38 16 0 1 3 7 0 26 3" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 0 13;3 0 13;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;0 2 7;3 2 7;0 2 9;3 2 9;0 2 11;3 2 11;0 2 13;3 2 13;0 4 1;3 4 1;0 4 3;3 4 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 38 16 0 1 3 7 0 26 3 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 38 16 0 1 3 7 :=
  ⟨0, 26, 3, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (39-1) (17-1) u v 3 7 := ⟨_, _, cert⟩
end JSP773.R43.S39_17_3_7
