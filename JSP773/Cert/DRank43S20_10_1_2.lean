module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_19_0
public import JSP773.Cert.BasisY_9_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S20_10_1_2
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_19_0
open JSP773.R43.BasisY_9_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (0, 1, 1), (0, 1, 3), (0, 1, 5), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (0, 3, 1), (0, 3, 3), (3, 4, 0), (3, 4, 2), (3, 4, 4), (0, 5, 1), (0, 5, 3), (3, 6, 0), (3, 6, 2), (3, 6, 4), (0, 7, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "19 9 1 0 1 2 0 11 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;0 1 1;0 1 3;0 1 5;3 2 0;3 2 2;3 2 4;3 2 6;0 3 1;0 3 3;3 4 0;3 4 2;3 4 4;0 5 1;0 5 3;3 6 0;3 6 2;3 6 4;0 7 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 19 9 1 0 1 2 0 11 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 19 9 1 0 1 2 :=
  ⟨0, 11, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (20-1) (10-1) u v 1 2 := ⟨_, _, cert⟩
end JSP773.R43.S20_10_1_2
