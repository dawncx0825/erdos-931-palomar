module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_51_1
public import JSP773.Cert.BasisY_16_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S52_17_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_51_1
open JSP773.R43.BasisY_16_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 1, 12), (3, 1, 14), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (3, 3, 12), (3, 3, 14), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (0, 4, 10), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 8), (3, 5, 10), (3, 5, 12), (3, 5, 14), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (0, 6, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "51 16 0 0 1 3 0 40 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;3 1 12;3 1 14;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;3 3 12;3 3 14;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;0 4 10;3 5 0;3 5 2;3 5 4;3 5 6;3 5 8;3 5 10;3 5 12;3 5 14;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;0 6 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 51 16 0 0 1 3 0 40 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 51 16 0 0 1 3 :=
  ⟨0, 40, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (52-1) (17-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S52_17_1_3
