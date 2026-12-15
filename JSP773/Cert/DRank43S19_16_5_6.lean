module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_18_0
public import JSP773.Cert.BasisY_15_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S19_16_5_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_18_0
open JSP773.R43.BasisY_15_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (0, 0, 7), (3, 0, 8), (0, 0, 9), (3, 0, 10), (0, 0, 11), (3, 0, 12), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "18 15 0 0 5 6 0 12 3" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;0 0 7;3 0 8;0 0 9;3 0 10;0 0 11;3 0 12;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 18 15 0 0 5 6 0 12 3 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 18 15 0 0 5 6 :=
  ⟨0, 12, 3, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (19-1) (16-1) u v 5 6 := ⟨_, _, cert⟩
end JSP773.R43.S19_16_5_6
