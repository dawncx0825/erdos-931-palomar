module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_42_0
public import JSP773.Cert.BasisY_16_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S43_17_2_5
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_42_0
open JSP773.R43.BasisY_16_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (0, 0, 10), (3, 0, 10), (0, 0, 12), (3, 0, 12), (3, 0, 14), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6), (3, 2, 6), (0, 2, 8), (3, 2, 8), (0, 2, 10), (3, 2, 10), (0, 2, 12), (3, 2, 12), (3, 2, 14), (0, 4, 0), (3, 4, 0), (0, 4, 2), (3, 4, 2), (0, 4, 4), (3, 4, 4), (0, 4, 6), (3, 4, 6)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "42 16 0 0 2 5 0 34 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;0 0 10;3 0 10;0 0 12;3 0 12;3 0 14;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6;3 2 6;0 2 8;3 2 8;0 2 10;3 2 10;0 2 12;3 2 12;3 2 14;0 4 0;3 4 0;0 4 2;3 4 2;0 4 4;3 4 4;0 4 6;3 4 6"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 42 16 0 0 2 5 0 34 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 42 16 0 0 2 5 :=
  ⟨0, 34, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (43-1) (17-1) u v 2 5 := ⟨_, _, cert⟩
end JSP773.R43.S43_17_2_5
