module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_67_1
public import JSP773.Cert.BasisY_5_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S68_6_1_13
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_67_1
open JSP773.R43.BasisY_5_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (3, 1, 1), (3, 1, 3), (0, 2, 0), (0, 2, 2), (3, 3, 1), (3, 3, 3), (0, 4, 0), (0, 4, 2), (3, 5, 1), (3, 5, 3), (0, 6, 0), (0, 6, 2), (3, 7, 1), (3, 7, 3), (0, 8, 0), (0, 8, 2), (3, 9, 1), (3, 9, 3), (0, 10, 0), (0, 10, 2), (3, 11, 1), (3, 11, 3), (0, 12, 0), (0, 12, 2), (3, 13, 1), (3, 13, 3), (0, 14, 0), (0, 14, 2), (3, 15, 1), (0, 16, 0), (0, 16, 2), (3, 17, 1), (0, 18, 0), (0, 18, 2), (3, 19, 1), (0, 20, 0), (0, 20, 2), (3, 21, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "67 5 0 1 1 13 0 48 0" entriesX entriesY "0 0 0;0 0 2;3 1 1;3 1 3;0 2 0;0 2 2;3 3 1;3 3 3;0 4 0;0 4 2;3 5 1;3 5 3;0 6 0;0 6 2;3 7 1;3 7 3;0 8 0;0 8 2;3 9 1;3 9 3;0 10 0;0 10 2;3 11 1;3 11 3;0 12 0;0 12 2;3 13 1;3 13 3;0 14 0;0 14 2;3 15 1;0 16 0;0 16 2;3 17 1;0 18 0;0 18 2;3 19 1;0 20 0;0 20 2;3 21 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 67 5 0 1 1 13 0 48 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 67 5 0 1 1 13 :=
  ⟨0, 48, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (68-1) (6-1) u v 1 13 := ⟨_, _, cert⟩
end JSP773.R43.S68_6_1_13
