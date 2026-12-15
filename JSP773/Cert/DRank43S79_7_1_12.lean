module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_78_0
public import JSP773.Cert.BasisY_6_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S79_7_1_12
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_78_0
open JSP773.R43.BasisY_6_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 4, 0), (3, 4, 0), (0, 4, 2), (3, 4, 2), (3, 4, 4), (0, 6, 0), (3, 6, 0), (0, 6, 2), (3, 6, 2), (3, 6, 4), (0, 8, 0), (3, 8, 0), (0, 8, 2), (3, 8, 2), (3, 8, 4), (0, 10, 0), (3, 10, 0), (0, 10, 2), (3, 10, 2), (3, 10, 4), (0, 12, 0), (3, 12, 0), (0, 12, 2), (3, 12, 2), (3, 12, 4), (0, 14, 0), (3, 14, 0), (0, 14, 2), (3, 14, 2), (3, 14, 4), (0, 16, 0), (3, 16, 0), (0, 16, 2), (3, 16, 2), (3, 16, 4), (0, 18, 0), (3, 18, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "78 6 0 0 1 12 0 52 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 4 0;3 4 0;0 4 2;3 4 2;3 4 4;0 6 0;3 6 0;0 6 2;3 6 2;3 6 4;0 8 0;3 8 0;0 8 2;3 8 2;3 8 4;0 10 0;3 10 0;0 10 2;3 10 2;3 10 4;0 12 0;3 12 0;0 12 2;3 12 2;3 12 4;0 14 0;3 14 0;0 14 2;3 14 2;3 14 4;0 16 0;3 16 0;0 16 2;3 16 2;3 16 4;0 18 0;3 18 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 78 6 0 0 1 12 0 52 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 78 6 0 0 1 12 :=
  ⟨0, 52, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (79-1) (7-1) u v 1 12 := ⟨_, _, cert⟩
end JSP773.R43.S79_7_1_12
