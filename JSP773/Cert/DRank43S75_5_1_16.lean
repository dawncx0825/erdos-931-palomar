module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_74_0
public import JSP773.Cert.BasisY_4_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S75_5_1_16
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_74_0
open JSP773.R43.BasisY_4_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (3, 0, 4), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 4, 0), (3, 4, 0), (3, 4, 2), (0, 6, 0), (3, 6, 0), (3, 6, 2), (0, 8, 0), (3, 8, 0), (3, 8, 2), (0, 10, 0), (3, 10, 0), (3, 10, 2), (0, 12, 0), (3, 12, 0), (3, 12, 2), (0, 14, 0), (3, 14, 0), (3, 14, 2), (0, 16, 0), (3, 16, 0), (3, 16, 2), (0, 18, 0), (3, 18, 0), (3, 18, 2), (0, 20, 0), (3, 20, 0), (3, 20, 2), (0, 22, 0), (3, 22, 0), (3, 22, 2), (0, 24, 0), (3, 24, 0), (3, 24, 2), (0, 26, 0), (3, 26, 0)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "74 4 0 0 1 16 0 36 0" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;3 0 4;0 2 0;3 2 0;0 2 2;3 2 2;0 4 0;3 4 0;3 4 2;0 6 0;3 6 0;3 6 2;0 8 0;3 8 0;3 8 2;0 10 0;3 10 0;3 10 2;0 12 0;3 12 0;3 12 2;0 14 0;3 14 0;3 14 2;0 16 0;3 16 0;3 16 2;0 18 0;3 18 0;3 18 2;0 20 0;3 20 0;3 20 2;0 22 0;3 22 0;3 22 2;0 24 0;3 24 0;3 24 2;0 26 0;3 26 0"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 74 4 0 0 1 16 0 36 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 74 4 0 0 1 16 :=
  ⟨0, 36, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (75-1) (5-1) u v 1 16 := ⟨_, _, cert⟩
end JSP773.R43.S75_5_1_16
