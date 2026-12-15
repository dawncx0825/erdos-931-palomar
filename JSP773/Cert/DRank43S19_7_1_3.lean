module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_18_1
public import JSP773.Cert.BasisY_6_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S19_7_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_18_1
open JSP773.R43.BasisY_6_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 1, 0), (3, 1, 0), (0, 1, 2), (3, 1, 2), (0, 3, 0), (3, 3, 0), (0, 3, 2), (3, 3, 2), (0, 5, 0), (3, 5, 0), (0, 5, 2), (3, 5, 2), (0, 7, 0), (3, 7, 0), (0, 9, 0), (3, 9, 0), (0, 11, 0), (3, 11, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "18 6 1 0 1 3 0 13 0" entriesX entriesY "0 1 0;3 1 0;0 1 2;3 1 2;0 3 0;3 3 0;0 3 2;3 3 2;0 5 0;3 5 0;0 5 2;3 5 2;0 7 0;3 7 0;0 9 0;3 9 0;0 11 0;3 11 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 18 6 1 0 1 3 0 13 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 18 6 1 0 1 3 :=
  ⟨0, 13, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (19-1) (7-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S19_7_1_3
