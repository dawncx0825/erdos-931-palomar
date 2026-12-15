module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_78_0
public import JSP773.Cert.BasisY_4_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S79_5_1_17
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_78_0
open JSP773.R43.BasisY_4_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (3, 0, 3), (0, 2, 1), (3, 2, 1), (3, 2, 3), (0, 4, 1), (3, 4, 1), (3, 4, 3), (0, 6, 1), (3, 6, 1), (3, 6, 3), (0, 8, 1), (3, 8, 1), (3, 8, 3), (0, 10, 1), (3, 10, 1), (3, 10, 3), (0, 12, 1), (3, 12, 1), (3, 12, 3), (0, 14, 1), (3, 14, 1), (3, 14, 3), (0, 16, 1), (3, 16, 1), (3, 16, 3), (0, 18, 1), (3, 18, 1), (0, 20, 1), (3, 20, 1), (3, 22, 1), (3, 24, 1), (3, 26, 1), (3, 28, 1), (3, 30, 1), (3, 32, 1), (3, 34, 1), (3, 36, 1)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "78 4 0 1 1 17 0 22 1" entriesX entriesY "0 0 1;3 0 1;3 0 3;0 2 1;3 2 1;3 2 3;0 4 1;3 4 1;3 4 3;0 6 1;3 6 1;3 6 3;0 8 1;3 8 1;3 8 3;0 10 1;3 10 1;3 10 3;0 12 1;3 12 1;3 12 3;0 14 1;3 14 1;3 14 3;0 16 1;3 16 1;3 16 3;0 18 1;3 18 1;0 20 1;3 20 1;3 22 1;3 24 1;3 26 1;3 28 1;3 30 1;3 32 1;3 34 1;3 36 1"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 78 4 0 1 1 17 0 22 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 78 4 0 1 1 17 :=
  ⟨0, 22, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (79-1) (5-1) u v 1 17 := ⟨_, _, cert⟩
end JSP773.R43.S79_5_1_17
