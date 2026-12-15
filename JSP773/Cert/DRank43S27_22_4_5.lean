module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_26_0
public import JSP773.Cert.BasisY_21_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S27_22_4_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_26_0
open JSP773.R43.BasisY_21_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 1), (0, 0, 2), (3, 0, 3), (0, 0, 4), (3, 0, 5), (0, 0, 6), (3, 0, 7), (0, 0, 8), (3, 0, 9), (0, 0, 10), (3, 0, 11), (0, 0, 12), (3, 0, 13), (0, 0, 14), (3, 0, 15), (0, 0, 16), (3, 0, 17), (0, 0, 18), (0, 2, 0), (3, 2, 1), (0, 2, 2), (3, 2, 3), (0, 2, 4), (3, 2, 5), (0, 2, 6), (3, 2, 7), (0, 2, 8), (3, 2, 9)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "26 21 0 1 4 5 0 24 0" entriesX entriesY "0 0 0;3 0 1;0 0 2;3 0 3;0 0 4;3 0 5;0 0 6;3 0 7;0 0 8;3 0 9;0 0 10;3 0 11;0 0 12;3 0 13;0 0 14;3 0 15;0 0 16;3 0 17;0 0 18;0 2 0;3 2 1;0 2 2;3 2 3;0 2 4;3 2 5;0 2 6;3 2 7;0 2 8;3 2 9"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 26 21 0 1 4 5 0 24 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 26 21 0 1 4 5 :=
  ⟨0, 24, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (27-1) (22-1) u v 4 5 := ⟨_, _, cert⟩
end JSP773.R43.S27_22_4_5
