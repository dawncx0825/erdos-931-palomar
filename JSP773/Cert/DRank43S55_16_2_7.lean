module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_54_0
public import JSP773.Cert.BasisY_15_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S55_16_2_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_54_0
open JSP773.R43.BasisY_15_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 1), (0, 0, 2), (3, 0, 3), (0, 0, 4), (3, 0, 5), (0, 0, 6), (3, 0, 7), (0, 0, 8), (3, 0, 9), (0, 0, 10), (3, 0, 11), (0, 0, 12), (3, 0, 13), (0, 2, 0), (3, 2, 1), (0, 2, 2), (3, 2, 3), (0, 2, 4), (3, 2, 5), (0, 2, 6), (3, 2, 7), (0, 2, 8), (3, 2, 9), (0, 2, 10), (3, 2, 11), (0, 2, 12), (3, 2, 13), (0, 4, 0), (3, 4, 1), (0, 4, 2), (3, 4, 3), (0, 4, 4), (3, 4, 5), (0, 4, 6), (3, 4, 7), (0, 4, 8), (3, 4, 9), (0, 4, 10), (3, 4, 11), (3, 4, 13), (0, 6, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "54 15 0 1 2 7 0 46 0" entriesX entriesY "0 0 0;3 0 1;0 0 2;3 0 3;0 0 4;3 0 5;0 0 6;3 0 7;0 0 8;3 0 9;0 0 10;3 0 11;0 0 12;3 0 13;0 2 0;3 2 1;0 2 2;3 2 3;0 2 4;3 2 5;0 2 6;3 2 7;0 2 8;3 2 9;0 2 10;3 2 11;0 2 12;3 2 13;0 4 0;3 4 1;0 4 2;3 4 3;0 4 4;3 4 5;0 4 6;3 4 7;0 4 8;3 4 9;0 4 10;3 4 11;3 4 13;0 6 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 54 15 0 1 2 7 0 46 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 54 15 0 1 2 7 :=
  ⟨0, 46, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (55-1) (16-1) u v 2 7 := ⟨_, _, cert⟩
end JSP773.R43.S55_16_2_7
