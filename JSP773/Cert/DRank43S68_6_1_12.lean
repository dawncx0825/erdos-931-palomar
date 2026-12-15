module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_67_0
public import JSP773.Cert.BasisY_5_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S68_6_1_12
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_67_0
open JSP773.R43.BasisY_5_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (0, 1, 1), (0, 1, 3), (3, 2, 0), (3, 2, 2), (3, 2, 4), (0, 3, 1), (3, 4, 0), (3, 4, 2), (3, 4, 4), (0, 5, 1), (3, 6, 0), (3, 6, 2), (3, 6, 4), (0, 7, 1), (3, 8, 0), (3, 8, 2), (3, 8, 4), (0, 9, 1), (3, 10, 0), (3, 10, 2), (3, 10, 4), (0, 11, 1), (3, 12, 0), (3, 12, 2), (0, 13, 1), (3, 14, 0), (3, 14, 2), (0, 15, 1), (3, 16, 0), (3, 16, 2), (0, 17, 1), (3, 18, 0), (3, 18, 2), (0, 19, 1), (3, 20, 0), (3, 20, 2), (0, 21, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "67 5 1 0 1 12 0 27 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;0 1 1;0 1 3;3 2 0;3 2 2;3 2 4;0 3 1;3 4 0;3 4 2;3 4 4;0 5 1;3 6 0;3 6 2;3 6 4;0 7 1;3 8 0;3 8 2;3 8 4;0 9 1;3 10 0;3 10 2;3 10 4;0 11 1;3 12 0;3 12 2;0 13 1;3 14 0;3 14 2;0 15 1;3 16 0;3 16 2;0 17 1;3 18 0;3 18 2;0 19 1;3 20 0;3 20 2;0 21 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 67 5 1 0 1 12 0 27 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 67 5 1 0 1 12 :=
  ⟨0, 27, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (68-1) (6-1) u v 1 12 := ⟨_, _, cert⟩
end JSP773.R43.S68_6_1_12
