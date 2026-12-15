module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_12_0
public import JSP773.Cert.BasisY_8_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S13_9_5_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_12_0
open JSP773.R43.BasisY_8_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (3, 0, 7), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "12 8 0 1 5 7 2 8 1" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;3 0 7;0 2 1;3 2 1;0 2 3;3 2 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 12 8 0 1 5 7 2 8 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 12 8 0 1 5 7 :=
  ⟨2, 8, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (13-1) (9-1) u v 5 7 := ⟨_, _, cert⟩
end JSP773.R43.S13_9_5_7
