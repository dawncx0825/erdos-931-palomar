module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_88_0
public import JSP773.Cert.BasisY_22_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S89_23_1_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_88_0
open JSP773.R43.BasisY_22_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (0, 0, 10), (3, 0, 10), (0, 0, 12), (3, 0, 12), (0, 0, 14), (3, 0, 14), (0, 0, 16), (3, 0, 16), (0, 0, 18), (3, 0, 18), (0, 0, 20), (3, 0, 20), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6), (3, 2, 6), (0, 2, 8), (3, 2, 8), (0, 2, 10), (3, 2, 10), (0, 2, 12), (3, 2, 12), (0, 2, 14), (3, 2, 14), (0, 2, 16), (3, 2, 16), (0, 2, 18), (3, 2, 18), (0, 4, 0), (3, 4, 0), (0, 4, 2), (3, 4, 2), (0, 4, 4), (3, 4, 4), (0, 4, 6), (3, 4, 6), (0, 4, 8), (3, 4, 8), (0, 4, 10), (3, 4, 10), (0, 4, 12), (3, 4, 12), (0, 4, 14), (3, 4, 14), (0, 4, 16), (3, 4, 16), (0, 4, 18), (3, 4, 18), (0, 6, 0), (3, 6, 0), (0, 6, 2), (3, 6, 2), (0, 6, 4), (3, 6, 4), (0, 6, 6), (3, 6, 6), (0, 6, 8), (3, 6, 8), (0, 6, 10), (3, 6, 10), (0, 6, 12), (3, 6, 12), (0, 6, 14), (3, 6, 14)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "88 22 0 0 1 4 0 82 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;0 0 10;3 0 10;0 0 12;3 0 12;0 0 14;3 0 14;0 0 16;3 0 16;0 0 18;3 0 18;0 0 20;3 0 20;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6;3 2 6;0 2 8;3 2 8;0 2 10;3 2 10;0 2 12;3 2 12;0 2 14;3 2 14;0 2 16;3 2 16;0 2 18;3 2 18;0 4 0;3 4 0;0 4 2;3 4 2;0 4 4;3 4 4;0 4 6;3 4 6;0 4 8;3 4 8;0 4 10;3 4 10;0 4 12;3 4 12;0 4 14;3 4 14;0 4 16;3 4 16;0 4 18;3 4 18;0 6 0;3 6 0;0 6 2;3 6 2;0 6 4;3 6 4;0 6 6;3 6 6;0 6 8;3 6 8;0 6 10;3 6 10;0 6 12;3 6 12;0 6 14;3 6 14"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 88 22 0 0 1 4 0 82 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 88 22 0 0 1 4 :=
  ⟨0, 82, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (89-1) (23-1) u v 1 4 := ⟨_, _, cert⟩
end JSP773.R43.S89_23_1_4
