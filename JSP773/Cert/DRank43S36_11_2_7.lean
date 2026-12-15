module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_35_1
public import JSP773.Cert.BasisY_10_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S36_11_2_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_35_1
open JSP773.R43.BasisY_10_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (0, 6, 0), (0, 6, 2)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "35 10 0 0 2 7 0 30 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;0 2 0;0 2 2;0 2 4;0 2 6;3 3 0;3 3 2;3 3 4;3 3 6;0 4 0;0 4 2;0 4 4;0 4 6;3 5 0;3 5 2;3 5 4;3 5 6;0 6 0;0 6 2"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 35 10 0 0 2 7 0 30 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 35 10 0 0 2 7 :=
  ⟨0, 30, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (36-1) (11-1) u v 2 7 := ⟨_, _, cert⟩
end JSP773.R43.S36_11_2_7
