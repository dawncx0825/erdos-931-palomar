module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_113_0
public import JSP773.Cert.BasisY_14_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S114_15_1_8
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_113_0
open JSP773.R43.BasisY_14_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 1, 6), (0, 1, 8), (0, 1, 10), (0, 1, 12), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (0, 3, 0), (0, 3, 2), (0, 3, 4), (0, 3, 6), (0, 3, 8), (0, 3, 10), (0, 3, 12), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10), (3, 4, 12), (0, 5, 0), (0, 5, 2), (0, 5, 4), (0, 5, 6), (0, 5, 8), (0, 5, 10), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (3, 6, 8), (3, 6, 10), (3, 6, 12), (0, 7, 0), (0, 7, 2), (0, 7, 4), (0, 7, 6), (0, 7, 8), (0, 7, 10), (3, 8, 0), (3, 8, 2), (3, 8, 4), (3, 8, 6), (3, 8, 8), (3, 8, 10), (0, 9, 0), (0, 9, 2), (0, 9, 4), (0, 9, 6), (0, 9, 8), (0, 9, 10), (3, 10, 0), (3, 10, 2), (3, 10, 4), (3, 10, 6), (3, 10, 8), (3, 10, 10), (0, 11, 0), (0, 11, 2), (0, 11, 4), (0, 11, 6), (0, 11, 8), (0, 11, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "113 14 1 0 1 8 0 101 0" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;0 1 0;0 1 2;0 1 4;0 1 6;0 1 8;0 1 10;0 1 12;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;0 3 0;0 3 2;0 3 4;0 3 6;0 3 8;0 3 10;0 3 12;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10;3 4 12;0 5 0;0 5 2;0 5 4;0 5 6;0 5 8;0 5 10;3 6 0;3 6 2;3 6 4;3 6 6;3 6 8;3 6 10;3 6 12;0 7 0;0 7 2;0 7 4;0 7 6;0 7 8;0 7 10;3 8 0;3 8 2;3 8 4;3 8 6;3 8 8;3 8 10;0 9 0;0 9 2;0 9 4;0 9 6;0 9 8;0 9 10;3 10 0;3 10 2;3 10 4;3 10 6;3 10 8;3 10 10;0 11 0;0 11 2;0 11 4;0 11 6;0 11 8;0 11 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 113 14 1 0 1 8 0 101 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 113 14 1 0 1 8 :=
  ⟨0, 101, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (114-1) (15-1) u v 1 8 := ⟨_, _, cert⟩
end JSP773.R43.S114_15_1_8
