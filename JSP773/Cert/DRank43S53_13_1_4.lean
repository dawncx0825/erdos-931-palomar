module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_52_0
public import JSP773.Cert.BasisY_12_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S53_13_1_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_52_0
open JSP773.R43.BasisY_12_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (3, 0, 10), (3, 0, 12), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6), (3, 2, 6), (0, 2, 8), (3, 2, 8), (3, 2, 10), (0, 4, 0), (3, 4, 0), (0, 4, 2), (3, 4, 2), (0, 4, 4), (3, 4, 4), (0, 4, 6), (3, 4, 6), (0, 4, 8), (3, 4, 8), (3, 4, 10), (0, 6, 0), (3, 6, 0), (0, 6, 2), (3, 6, 2), (0, 6, 4), (3, 6, 4), (0, 6, 6), (3, 6, 6), (3, 6, 8), (3, 6, 10), (0, 8, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "52 12 0 0 1 4 0 38 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;3 0 10;3 0 12;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6;3 2 6;0 2 8;3 2 8;3 2 10;0 4 0;3 4 0;0 4 2;3 4 2;0 4 4;3 4 4;0 4 6;3 4 6;0 4 8;3 4 8;3 4 10;0 6 0;3 6 0;0 6 2;3 6 2;0 6 4;3 6 4;0 6 6;3 6 6;3 6 8;3 6 10;0 8 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 52 12 0 0 1 4 0 38 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 52 12 0 0 1 4 :=
  ⟨0, 38, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (53-1) (13-1) u v 1 4 := ⟨_, _, cert⟩
end JSP773.R43.S53_13_1_4
