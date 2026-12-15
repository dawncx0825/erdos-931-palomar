module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_78_0
public import JSP773.Cert.BasisY_5_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S79_6_1_14
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_78_0
open JSP773.R43.BasisY_5_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (3, 4, 0), (0, 4, 1), (3, 4, 2), (3, 4, 4), (3, 6, 0), (0, 6, 1), (3, 6, 2), (3, 6, 4), (3, 8, 0), (0, 8, 1), (3, 8, 2), (3, 8, 4), (3, 10, 0), (0, 10, 1), (3, 10, 2), (3, 10, 4), (3, 12, 0), (0, 12, 1), (3, 12, 2), (3, 12, 4), (3, 14, 0), (0, 14, 1), (3, 14, 2), (3, 16, 0), (0, 16, 1), (3, 16, 2), (3, 18, 0), (0, 18, 1), (3, 18, 2), (3, 20, 0), (0, 20, 1), (3, 20, 2), (3, 22, 0), (0, 22, 1), (3, 22, 2), (3, 24, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "78 5 0 0 1 14 0 32 1" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;3 4 0;0 4 1;3 4 2;3 4 4;3 6 0;0 6 1;3 6 2;3 6 4;3 8 0;0 8 1;3 8 2;3 8 4;3 10 0;0 10 1;3 10 2;3 10 4;3 12 0;0 12 1;3 12 2;3 12 4;3 14 0;0 14 1;3 14 2;3 16 0;0 16 1;3 16 2;3 18 0;0 18 1;3 18 2;3 20 0;0 20 1;3 20 2;3 22 0;0 22 1;3 22 2;3 24 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 78 5 0 0 1 14 0 32 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 78 5 0 0 1 14 :=
  ⟨0, 32, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (79-1) (6-1) u v 1 14 := ⟨_, _, cert⟩
end JSP773.R43.S79_6_1_14
