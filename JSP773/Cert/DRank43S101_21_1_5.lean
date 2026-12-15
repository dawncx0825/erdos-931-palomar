module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_100_0
public import JSP773.Cert.BasisY_20_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S101_21_1_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_100_0
open JSP773.R43.BasisY_20_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (0, 0, 7), (3, 0, 7), (0, 0, 9), (3, 0, 9), (0, 0, 11), (3, 0, 11), (0, 0, 13), (3, 0, 13), (0, 0, 15), (3, 0, 15), (0, 0, 17), (3, 0, 17), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (0, 2, 7), (3, 2, 7), (0, 2, 9), (3, 2, 9), (0, 2, 11), (3, 2, 11), (0, 2, 13), (3, 2, 13), (0, 2, 15), (3, 2, 15), (0, 2, 17), (3, 2, 17), (0, 4, 1), (3, 4, 1), (0, 4, 3), (3, 4, 3), (0, 4, 5), (3, 4, 5), (0, 4, 7), (3, 4, 7), (0, 4, 9), (3, 4, 9), (0, 4, 11), (3, 4, 11), (0, 4, 13), (3, 4, 13), (0, 4, 15), (3, 4, 15), (0, 4, 17), (3, 4, 17), (0, 6, 1), (3, 6, 1), (0, 6, 3), (3, 6, 3), (0, 6, 5), (3, 6, 5), (0, 6, 7), (3, 6, 7), (0, 6, 9), (3, 6, 9), (0, 6, 11), (3, 6, 11), (0, 6, 13), (3, 6, 13), (0, 6, 15), (3, 6, 15), (0, 6, 17), (3, 6, 17), (0, 8, 1), (3, 8, 1), (0, 8, 3), (3, 8, 3), (0, 8, 5), (3, 8, 5)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "100 20 0 1 1 5 0 88 1" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;0 0 7;3 0 7;0 0 9;3 0 9;0 0 11;3 0 11;0 0 13;3 0 13;0 0 15;3 0 15;0 0 17;3 0 17;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;0 2 7;3 2 7;0 2 9;3 2 9;0 2 11;3 2 11;0 2 13;3 2 13;0 2 15;3 2 15;0 2 17;3 2 17;0 4 1;3 4 1;0 4 3;3 4 3;0 4 5;3 4 5;0 4 7;3 4 7;0 4 9;3 4 9;0 4 11;3 4 11;0 4 13;3 4 13;0 4 15;3 4 15;0 4 17;3 4 17;0 6 1;3 6 1;0 6 3;3 6 3;0 6 5;3 6 5;0 6 7;3 6 7;0 6 9;3 6 9;0 6 11;3 6 11;0 6 13;3 6 13;0 6 15;3 6 15;0 6 17;3 6 17;0 8 1;3 8 1;0 8 3;3 8 3;0 8 5;3 8 5"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 100 20 0 1 1 5 0 88 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 100 20 0 1 1 5 :=
  ⟨0, 88, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (101-1) (21-1) u v 1 5 := ⟨_, _, cert⟩
end JSP773.R43.S101_21_1_5
