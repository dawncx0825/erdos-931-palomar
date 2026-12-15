module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_33_1
public import JSP773.Cert.BasisY_14_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S34_15_3_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_33_1
open JSP773.R43.BasisY_14_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 1, 12), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (0, 4, 0), (0, 4, 2), (0, 4, 4)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "33 14 0 0 3 7 0 24 2" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;3 1 12;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;0 4 0;0 4 2;0 4 4"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 33 14 0 0 3 7 0 24 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 33 14 0 0 3 7 :=
  ⟨0, 24, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (34-1) (15-1) u v 3 7 := ⟨_, _, cert⟩
end JSP773.R43.S34_15_3_7
