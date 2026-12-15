module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_23_1
public import JSP773.Cert.BasisY_8_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S24_9_4_11
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_23_1
open JSP773.R43.BasisY_8_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (0, 2, 0), (0, 2, 2), (0, 2, 4), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (0, 4, 0), (0, 4, 2), (0, 4, 4)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "23 8 0 0 4 11 0 6 4" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;3 1 0;3 1 2;3 1 4;3 1 6;0 2 0;0 2 2;0 2 4;3 3 0;3 3 2;3 3 4;3 3 6;0 4 0;0 4 2;0 4 4"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 23 8 0 0 4 11 0 6 4 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 23 8 0 0 4 11 :=
  ⟨0, 6, 4, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (24-1) (9-1) u v 4 11 := ⟨_, _, cert⟩
end JSP773.R43.S24_9_4_11
