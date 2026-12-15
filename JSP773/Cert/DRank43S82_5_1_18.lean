module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_81_0
public import JSP773.Cert.BasisY_4_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S82_5_1_18
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_81_0
open JSP773.R43.BasisY_4_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (0, 1, 0), (0, 1, 2), (3, 2, 0), (3, 2, 2), (0, 3, 0), (0, 3, 2), (3, 4, 0), (3, 4, 2), (0, 5, 0), (0, 5, 2), (3, 6, 0), (3, 6, 2), (0, 7, 0), (3, 8, 0), (3, 8, 2), (0, 9, 0), (3, 10, 0), (3, 10, 2), (0, 11, 0), (3, 12, 0), (3, 12, 2), (0, 13, 0), (3, 14, 0), (3, 14, 2), (0, 15, 0), (3, 16, 0), (3, 16, 2), (0, 17, 0), (3, 18, 0), (3, 18, 2), (0, 19, 0), (3, 20, 0), (3, 20, 2), (0, 21, 0), (3, 22, 0), (3, 22, 2), (0, 23, 0), (3, 24, 0), (3, 24, 2), (0, 25, 0), (3, 26, 0), (3, 26, 2), (0, 27, 0), (3, 28, 0), (3, 28, 2)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "81 4 1 0 1 18 0 43 0" entriesX entriesY "3 0 0;3 0 2;0 1 0;0 1 2;3 2 0;3 2 2;0 3 0;0 3 2;3 4 0;3 4 2;0 5 0;0 5 2;3 6 0;3 6 2;0 7 0;3 8 0;3 8 2;0 9 0;3 10 0;3 10 2;0 11 0;3 12 0;3 12 2;0 13 0;3 14 0;3 14 2;0 15 0;3 16 0;3 16 2;0 17 0;3 18 0;3 18 2;0 19 0;3 20 0;3 20 2;0 21 0;3 22 0;3 22 2;0 23 0;3 24 0;3 24 2;0 25 0;3 26 0;3 26 2;0 27 0;3 28 0;3 28 2"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 81 4 1 0 1 18 0 43 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 81 4 1 0 1 18 :=
  ⟨0, 43, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (82-1) (5-1) u v 1 18 := ⟨_, _, cert⟩
end JSP773.R43.S82_5_1_18
