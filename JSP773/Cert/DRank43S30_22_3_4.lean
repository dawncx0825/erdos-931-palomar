module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_29_0
public import JSP773.Cert.BasisY_21_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S30_22_3_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_29_0
open JSP773.R43.BasisY_21_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 13), (0, 1, 15), (0, 1, 17), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (0, 3, 1), (0, 3, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "29 21 1 0 3 4 0 23 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;0 1 13;0 1 15;0 1 17;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;0 3 1;0 3 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 29 21 1 0 3 4 0 23 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 29 21 1 0 3 4 :=
  ⟨0, 23, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (30-1) (22-1) u v 3 4 := ⟨_, _, cert⟩
end JSP773.R43.S30_22_3_4
