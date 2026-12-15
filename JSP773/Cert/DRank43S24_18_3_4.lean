module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_23_0
public import JSP773.Cert.BasisY_17_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S24_18_3_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_23_0
open JSP773.R43.BasisY_17_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 13), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "23 17 1 0 3 4 0 13 5" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;0 1 13;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;0 3 1;0 3 3;0 3 5;0 3 7"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 23 17 1 0 3 4 0 13 5 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 23 17 1 0 3 4 :=
  ⟨0, 13, 5, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (24-1) (18-1) u v 3 4 := ⟨_, _, cert⟩
end JSP773.R43.S24_18_3_4
