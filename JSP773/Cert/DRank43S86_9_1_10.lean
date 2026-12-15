module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_85_0
public import JSP773.Cert.BasisY_8_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S86_9_1_10
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_85_0
open JSP773.R43.BasisY_8_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 1, 6), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (0, 3, 0), (0, 3, 2), (0, 3, 4), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (0, 5, 0), (0, 5, 2), (0, 5, 4), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (0, 7, 0), (0, 7, 2), (0, 7, 4), (3, 8, 0), (3, 8, 2), (3, 8, 4), (3, 8, 6), (0, 9, 0), (0, 9, 2), (0, 9, 4), (3, 10, 0), (3, 10, 2), (3, 10, 4), (3, 10, 6), (0, 11, 0), (0, 11, 2), (0, 11, 4), (3, 12, 0), (3, 12, 2), (3, 12, 4), (3, 12, 6), (0, 13, 0), (0, 13, 2), (0, 13, 4), (3, 14, 0), (3, 14, 2), (3, 14, 4), (3, 14, 6), (0, 15, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "85 8 1 0 1 10 0 63 0" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;0 1 0;0 1 2;0 1 4;0 1 6;3 2 0;3 2 2;3 2 4;3 2 6;0 3 0;0 3 2;0 3 4;3 4 0;3 4 2;3 4 4;3 4 6;0 5 0;0 5 2;0 5 4;3 6 0;3 6 2;3 6 4;3 6 6;0 7 0;0 7 2;0 7 4;3 8 0;3 8 2;3 8 4;3 8 6;0 9 0;0 9 2;0 9 4;3 10 0;3 10 2;3 10 4;3 10 6;0 11 0;0 11 2;0 11 4;3 12 0;3 12 2;3 12 4;3 12 6;0 13 0;0 13 2;0 13 4;3 14 0;3 14 2;3 14 4;3 14 6;0 15 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 85 8 1 0 1 10 0 63 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 85 8 1 0 1 10 :=
  ⟨0, 63, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (86-1) (9-1) u v 1 10 := ⟨_, _, cert⟩
end JSP773.R43.S86_9_1_10
