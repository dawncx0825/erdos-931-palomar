module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_28_0
public import JSP773.Cert.BasisY_23_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S29_24_5_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_28_0
open JSP773.R43.BasisY_23_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (0, 0, 7), (3, 0, 8), (0, 0, 9), (3, 0, 10), (0, 0, 11), (3, 0, 12), (0, 0, 13), (3, 0, 14), (0, 0, 15), (3, 0, 16), (0, 0, 17), (3, 0, 18), (0, 0, 19), (3, 0, 20), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6), (0, 2, 7), (3, 2, 8)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "28 23 0 0 5 6 0 14 9" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;0 0 7;3 0 8;0 0 9;3 0 10;0 0 11;3 0 12;0 0 13;3 0 14;0 0 15;3 0 16;0 0 17;3 0 18;0 0 19;3 0 20;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6;0 2 7;3 2 8"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 28 23 0 0 5 6 0 14 9 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 28 23 0 0 5 6 :=
  ⟨0, 14, 9, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (29-1) (24-1) u v 5 6 := ⟨_, _, cert⟩
end JSP773.R43.S29_24_5_6
