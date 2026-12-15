module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_10_0
public import JSP773.Cert.BasisY_9_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S11_10_5_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_10_0
open JSP773.R43.BasisY_9_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (0, 0, 7), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (0, 2, 5)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "10 9 0 0 5 6 0 8 1" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;0 0 7;3 2 0;0 2 1;3 2 2;0 2 3;0 2 5"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 10 9 0 0 5 6 0 8 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 10 9 0 0 5 6 :=
  ⟨0, 8, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (11-1) (10-1) u v 5 6 := ⟨_, _, cert⟩
end JSP773.R43.S11_10_5_6
