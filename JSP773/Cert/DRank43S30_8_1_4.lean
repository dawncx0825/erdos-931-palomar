module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_29_0
public import JSP773.Cert.BasisY_7_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S30_8_1_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_29_0
open JSP773.R43.BasisY_7_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (0, 1, 1), (0, 1, 3), (3, 2, 0), (3, 2, 2), (3, 2, 4), (0, 3, 1), (0, 3, 3), (3, 4, 0), (3, 4, 2), (3, 4, 4), (0, 5, 1), (0, 5, 3), (3, 6, 0), (3, 6, 2), (3, 6, 4), (0, 7, 1), (0, 7, 3), (3, 8, 0), (3, 8, 2), (0, 9, 1), (3, 10, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "29 7 1 0 1 4 0 17 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;0 1 1;0 1 3;3 2 0;3 2 2;3 2 4;0 3 1;0 3 3;3 4 0;3 4 2;3 4 4;0 5 1;0 5 3;3 6 0;3 6 2;3 6 4;0 7 1;0 7 3;3 8 0;3 8 2;0 9 1;3 10 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 29 7 1 0 1 4 0 17 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 29 7 1 0 1 4 :=
  ⟨0, 17, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (30-1) (8-1) u v 1 4 := ⟨_, _, cert⟩
end JSP773.R43.S30_8_1_4
