module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_81_1
public import JSP773.Cert.BasisY_8_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S82_9_1_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_81_1
open JSP773.R43.BasisY_8_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (0, 2, 0), (0, 2, 2), (0, 2, 4), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (0, 4, 0), (0, 4, 2), (0, 4, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 8), (0, 6, 0), (0, 6, 2), (0, 6, 4), (3, 7, 0), (3, 7, 2), (3, 7, 4), (3, 7, 6), (0, 8, 0), (0, 8, 2), (0, 8, 4), (3, 9, 0), (3, 9, 2), (3, 9, 4), (3, 9, 6), (0, 10, 0), (0, 10, 2), (0, 10, 4), (3, 11, 0), (3, 11, 2), (3, 11, 4), (3, 11, 6), (0, 12, 0), (0, 12, 2), (0, 12, 4), (3, 13, 0), (3, 13, 2), (3, 13, 4), (3, 13, 6), (0, 14, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "81 8 0 0 1 9 0 52 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;0 2 0;0 2 2;0 2 4;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;0 4 0;0 4 2;0 4 4;3 5 0;3 5 2;3 5 4;3 5 6;3 5 8;0 6 0;0 6 2;0 6 4;3 7 0;3 7 2;3 7 4;3 7 6;0 8 0;0 8 2;0 8 4;3 9 0;3 9 2;3 9 4;3 9 6;0 10 0;0 10 2;0 10 4;3 11 0;3 11 2;3 11 4;3 11 6;0 12 0;0 12 2;0 12 4;3 13 0;3 13 2;3 13 4;3 13 6;0 14 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 81 8 0 0 1 9 0 52 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 81 8 0 0 1 9 :=
  ⟨0, 52, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (82-1) (9-1) u v 1 9 := ⟨_, _, cert⟩
end JSP773.R43.S82_9_1_9
