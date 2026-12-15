module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_55_0
public import JSP773.Cert.BasisY_6_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S56_7_1_8
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_55_0
open JSP773.R43.BasisY_6_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (0, 1, 0), (0, 1, 2), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (0, 3, 0), (0, 3, 2), (3, 4, 0), (3, 4, 2), (3, 4, 4), (0, 5, 0), (0, 5, 2), (3, 6, 0), (3, 6, 2), (3, 6, 4), (0, 7, 0), (0, 7, 2), (3, 8, 0), (3, 8, 2), (3, 8, 4), (0, 9, 0), (0, 9, 2), (3, 10, 0), (3, 10, 2), (3, 10, 4), (0, 11, 0), (0, 11, 2), (3, 12, 0), (3, 12, 2), (3, 12, 4), (0, 13, 0), (0, 13, 2)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "55 6 1 0 1 8 0 31 0" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;0 1 0;0 1 2;3 2 0;3 2 2;3 2 4;3 2 6;0 3 0;0 3 2;3 4 0;3 4 2;3 4 4;0 5 0;0 5 2;3 6 0;3 6 2;3 6 4;0 7 0;0 7 2;3 8 0;3 8 2;3 8 4;0 9 0;0 9 2;3 10 0;3 10 2;3 10 4;0 11 0;0 11 2;3 12 0;3 12 2;3 12 4;0 13 0;0 13 2"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 55 6 1 0 1 8 0 31 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 55 6 1 0 1 8 :=
  ⟨0, 31, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (56-1) (7-1) u v 1 8 := ⟨_, _, cert⟩
end JSP773.R43.S56_7_1_8
