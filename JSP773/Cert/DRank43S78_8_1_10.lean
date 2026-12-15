module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_77_0
public import JSP773.Cert.BasisY_7_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S78_8_1_10
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_77_0
open JSP773.R43.BasisY_7_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (0, 1, 1), (0, 1, 3), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (0, 3, 1), (0, 3, 3), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (0, 5, 1), (0, 5, 3), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (0, 7, 1), (0, 7, 3), (3, 8, 0), (3, 8, 2), (3, 8, 4), (3, 8, 6), (0, 9, 1), (0, 9, 3), (3, 10, 0), (3, 10, 2), (3, 10, 4), (3, 10, 6), (0, 11, 1), (0, 11, 3), (3, 12, 0), (3, 12, 2), (3, 12, 4), (0, 13, 1), (0, 13, 3), (3, 14, 0), (3, 14, 2), (3, 14, 4), (0, 15, 1), (0, 15, 3), (3, 16, 0), (3, 16, 2)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "77 7 1 0 1 10 0 41 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;0 1 1;0 1 3;3 2 0;3 2 2;3 2 4;3 2 6;0 3 1;0 3 3;3 4 0;3 4 2;3 4 4;3 4 6;0 5 1;0 5 3;3 6 0;3 6 2;3 6 4;3 6 6;0 7 1;0 7 3;3 8 0;3 8 2;3 8 4;3 8 6;0 9 1;0 9 3;3 10 0;3 10 2;3 10 4;3 10 6;0 11 1;0 11 3;3 12 0;3 12 2;3 12 4;0 13 1;0 13 3;3 14 0;3 14 2;3 14 4;0 15 1;0 15 3;3 16 0;3 16 2"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 77 7 1 0 1 10 0 41 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 77 7 1 0 1 10 :=
  ⟨0, 41, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (78-1) (8-1) u v 1 10 := ⟨_, _, cert⟩
end JSP773.R43.S78_8_1_10
