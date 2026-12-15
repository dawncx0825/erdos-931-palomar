module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_39_1
public import JSP773.Cert.BasisY_12_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S40_13_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_39_1
open JSP773.R43.BasisY_12_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 8), (3, 5, 10), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (3, 7, 0), (3, 7, 2)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "39 12 0 0 1 3 0 28 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;0 4 0;0 4 2;0 4 4;0 4 6;3 5 0;3 5 2;3 5 4;3 5 6;3 5 8;3 5 10;0 6 0;0 6 2;0 6 4;0 6 6;3 7 0;3 7 2"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 39 12 0 0 1 3 0 28 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 39 12 0 0 1 3 :=
  ⟨0, 28, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (40-1) (13-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S40_13_1_3
