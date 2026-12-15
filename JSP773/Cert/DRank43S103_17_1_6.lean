module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_102_0
public import JSP773.Cert.BasisY_16_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S103_17_1_6
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_102_0
open JSP773.R43.BasisY_16_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (0, 0, 10), (3, 0, 10), (0, 0, 12), (3, 0, 12), (3, 0, 14), (3, 0, 16), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6), (3, 2, 6), (0, 2, 8), (3, 2, 8), (0, 2, 10), (3, 2, 10), (0, 2, 12), (3, 2, 12), (3, 2, 14), (3, 2, 16), (0, 4, 0), (3, 4, 0), (0, 4, 2), (3, 4, 2), (0, 4, 4), (3, 4, 4), (0, 4, 6), (3, 4, 6), (0, 4, 8), (3, 4, 8), (0, 4, 10), (3, 4, 10), (0, 4, 12), (3, 4, 12), (3, 4, 14), (0, 6, 0), (3, 6, 0), (0, 6, 2), (3, 6, 2), (0, 6, 4), (3, 6, 4), (0, 6, 6), (3, 6, 6), (0, 6, 8), (3, 6, 8), (0, 6, 10), (3, 6, 10), (0, 6, 12), (3, 6, 12), (3, 6, 14), (0, 8, 0), (3, 8, 0), (0, 8, 2), (3, 8, 2), (0, 8, 4), (3, 8, 4), (0, 8, 6), (3, 8, 6), (0, 8, 8), (3, 8, 8), (0, 8, 10), (3, 8, 10), (0, 8, 12), (3, 8, 12)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "102 16 0 0 1 6 0 82 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;0 0 10;3 0 10;0 0 12;3 0 12;3 0 14;3 0 16;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6;3 2 6;0 2 8;3 2 8;0 2 10;3 2 10;0 2 12;3 2 12;3 2 14;3 2 16;0 4 0;3 4 0;0 4 2;3 4 2;0 4 4;3 4 4;0 4 6;3 4 6;0 4 8;3 4 8;0 4 10;3 4 10;0 4 12;3 4 12;3 4 14;0 6 0;3 6 0;0 6 2;3 6 2;0 6 4;3 6 4;0 6 6;3 6 6;0 6 8;3 6 8;0 6 10;3 6 10;0 6 12;3 6 12;3 6 14;0 8 0;3 8 0;0 8 2;3 8 2;0 8 4;3 8 4;0 8 6;3 8 6;0 8 8;3 8 8;0 8 10;3 8 10;0 8 12;3 8 12"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 102 16 0 0 1 6 0 82 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 102 16 0 0 1 6 :=
  ⟨0, 82, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (103-1) (17-1) u v 1 6 := ⟨_, _, cert⟩
end JSP773.R43.S103_17_1_6
