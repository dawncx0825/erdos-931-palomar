module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_22_0
public import JSP773.Cert.BasisY_18_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S23_19_5_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_22_0
open JSP773.R43.BasisY_18_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (0, 0, 10), (3, 0, 10), (0, 0, 12), (3, 0, 12), (0, 0, 14), (3, 0, 14), (3, 0, 16), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "22 18 0 0 5 6 0 14 4" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;0 0 10;3 0 10;0 0 12;3 0 12;0 0 14;3 0 14;3 0 16;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 22 18 0 0 5 6 0 14 4 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 22 18 0 0 5 6 :=
  ⟨0, 14, 4, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (23-1) (19-1) u v 5 6 := ⟨_, _, cert⟩
end JSP773.R43.S23_19_5_6
