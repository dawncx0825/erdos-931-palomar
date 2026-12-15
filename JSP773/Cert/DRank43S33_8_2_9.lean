module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_32_0
public import JSP773.Cert.BasisY_7_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S33_8_2_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_32_0
open JSP773.R43.BasisY_7_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 1), (0, 0, 2), (3, 0, 3), (0, 0, 4), (3, 0, 5), (0, 2, 0), (3, 2, 1), (0, 2, 2), (3, 2, 3), (0, 2, 4), (3, 2, 5), (0, 4, 0), (3, 4, 1), (0, 4, 2), (3, 4, 3), (0, 4, 4), (0, 6, 0), (3, 6, 1), (0, 6, 2), (3, 6, 3), (0, 6, 4), (0, 8, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "32 7 0 1 2 9 0 16 2" entriesX entriesY "0 0 0;3 0 1;0 0 2;3 0 3;0 0 4;3 0 5;0 2 0;3 2 1;0 2 2;3 2 3;0 2 4;3 2 5;0 4 0;3 4 1;0 4 2;3 4 3;0 4 4;0 6 0;3 6 1;0 6 2;3 6 3;0 6 4;0 8 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 32 7 0 1 2 9 0 16 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 32 7 0 1 2 9 :=
  ⟨0, 16, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (33-1) (8-1) u v 2 9 := ⟨_, _, cert⟩
end JSP773.R43.S33_8_2_9
