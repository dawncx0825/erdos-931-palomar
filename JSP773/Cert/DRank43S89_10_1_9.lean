module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_88_0
public import JSP773.Cert.BasisY_9_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S89_10_1_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_88_0
open JSP773.R43.BasisY_9_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (3, 0, 8), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6), (3, 2, 8), (3, 4, 0), (0, 4, 1), (3, 4, 2), (0, 4, 3), (3, 4, 4), (0, 4, 5), (3, 4, 6), (3, 4, 8), (3, 6, 0), (0, 6, 1), (3, 6, 2), (0, 6, 3), (3, 6, 4), (0, 6, 5), (3, 6, 6), (3, 6, 8), (3, 8, 0), (0, 8, 1), (3, 8, 2), (0, 8, 3), (3, 8, 4), (0, 8, 5), (3, 8, 6), (3, 8, 8), (3, 10, 0), (0, 10, 1), (3, 10, 2), (0, 10, 3), (3, 10, 4), (0, 10, 5), (3, 10, 6), (3, 10, 8), (3, 12, 0), (0, 12, 1), (3, 12, 2), (0, 12, 3), (3, 12, 4), (0, 12, 5), (3, 12, 6), (3, 14, 0), (0, 14, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "88 9 0 0 1 9 0 54 1" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;3 0 8;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6;3 2 8;3 4 0;0 4 1;3 4 2;0 4 3;3 4 4;0 4 5;3 4 6;3 4 8;3 6 0;0 6 1;3 6 2;0 6 3;3 6 4;0 6 5;3 6 6;3 6 8;3 8 0;0 8 1;3 8 2;0 8 3;3 8 4;0 8 5;3 8 6;3 8 8;3 10 0;0 10 1;3 10 2;0 10 3;3 10 4;0 10 5;3 10 6;3 10 8;3 12 0;0 12 1;3 12 2;0 12 3;3 12 4;0 12 5;3 12 6;3 14 0;0 14 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 88 9 0 0 1 9 0 54 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 88 9 0 0 1 9 :=
  ⟨0, 54, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (89-1) (10-1) u v 1 9 := ⟨_, _, cert⟩
end JSP773.R43.S89_10_1_9
