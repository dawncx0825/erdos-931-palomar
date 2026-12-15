module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_61_0
public import JSP773.Cert.BasisY_30_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S62_31_1_2
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_61_0
open JSP773.R43.BasisY_30_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (3, 0, 22), (3, 0, 24), (3, 0, 26), (3, 0, 28), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 1, 6), (0, 1, 8), (0, 1, 10), (0, 1, 12), (0, 1, 14), (0, 1, 16), (0, 1, 18), (0, 1, 20), (0, 1, 22), (0, 1, 24), (0, 1, 26), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (3, 2, 20), (3, 2, 22), (3, 2, 24), (3, 2, 26), (0, 3, 0), (0, 3, 2), (0, 3, 4), (0, 3, 6), (0, 3, 8), (0, 3, 10), (0, 3, 12), (0, 3, 14), (0, 3, 16), (0, 3, 18), (0, 3, 20), (0, 3, 22), (0, 3, 24), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10), (3, 4, 12), (3, 4, 14), (3, 4, 16), (3, 4, 18), (3, 4, 20), (3, 4, 22), (3, 4, 24), (3, 4, 26), (0, 5, 0), (0, 5, 2), (0, 5, 4), (0, 5, 6), (0, 5, 8), (0, 5, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "61 30 1 0 1 2 0 55 0" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;3 0 22;3 0 24;3 0 26;3 0 28;0 1 0;0 1 2;0 1 4;0 1 6;0 1 8;0 1 10;0 1 12;0 1 14;0 1 16;0 1 18;0 1 20;0 1 22;0 1 24;0 1 26;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;3 2 20;3 2 22;3 2 24;3 2 26;0 3 0;0 3 2;0 3 4;0 3 6;0 3 8;0 3 10;0 3 12;0 3 14;0 3 16;0 3 18;0 3 20;0 3 22;0 3 24;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10;3 4 12;3 4 14;3 4 16;3 4 18;3 4 20;3 4 22;3 4 24;3 4 26;0 5 0;0 5 2;0 5 4;0 5 6;0 5 8;0 5 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 61 30 1 0 1 2 0 55 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 61 30 1 0 1 2 :=
  ⟨0, 55, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (62-1) (31-1) u v 1 2 := ⟨_, _, cert⟩
end JSP773.R43.S62_31_1_2
