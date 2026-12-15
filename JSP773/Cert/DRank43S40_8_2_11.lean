module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_39_1
public import JSP773.Cert.BasisY_7_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S40_8_2_11
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_39_1
open JSP773.R43.BasisY_7_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (3, 1, 1), (3, 1, 3), (3, 1, 5), (0, 2, 0), (0, 2, 2), (0, 2, 4), (3, 3, 1), (3, 3, 3), (3, 3, 5), (0, 4, 0), (0, 4, 2), (0, 4, 4), (3, 5, 1), (3, 5, 3), (0, 6, 0), (0, 6, 2), (0, 6, 4), (3, 7, 1), (3, 7, 3), (0, 8, 0), (0, 8, 2), (0, 8, 4), (3, 9, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "39 7 0 1 2 11 0 20 2" entriesX entriesY "0 0 0;0 0 2;0 0 4;3 1 1;3 1 3;3 1 5;0 2 0;0 2 2;0 2 4;3 3 1;3 3 3;3 3 5;0 4 0;0 4 2;0 4 4;3 5 1;3 5 3;0 6 0;0 6 2;0 6 4;3 7 1;3 7 3;0 8 0;0 8 2;0 8 4;3 9 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 39 7 0 1 2 11 0 20 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 39 7 0 1 2 11 :=
  ⟨0, 20, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (40-1) (8-1) u v 2 11 := ⟨_, _, cert⟩
end JSP773.R43.S40_8_2_11
