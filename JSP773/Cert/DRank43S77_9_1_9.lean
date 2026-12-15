module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_76_0
public import JSP773.Cert.BasisY_8_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S77_9_1_9
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_76_0
open JSP773.R43.BasisY_8_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 1), (3, 0, 1), (0, 0, 3), (3, 0, 3), (0, 0, 5), (3, 0, 5), (3, 0, 7), (0, 2, 1), (3, 2, 1), (0, 2, 3), (3, 2, 3), (0, 2, 5), (3, 2, 5), (3, 2, 7), (0, 4, 1), (3, 4, 1), (0, 4, 3), (3, 4, 3), (0, 4, 5), (3, 4, 5), (3, 4, 7), (0, 6, 1), (3, 6, 1), (0, 6, 3), (3, 6, 3), (0, 6, 5), (3, 6, 5), (0, 8, 1), (3, 8, 1), (0, 8, 3), (3, 8, 3), (0, 8, 5), (3, 8, 5), (0, 10, 1), (3, 10, 1), (0, 10, 3), (3, 10, 3), (0, 10, 5), (3, 10, 5), (0, 12, 1), (3, 12, 1), (0, 12, 3), (3, 12, 3), (3, 12, 5), (0, 14, 1), (3, 14, 1), (0, 14, 3)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "76 8 0 1 1 9 0 48 1" entriesX entriesY "0 0 1;3 0 1;0 0 3;3 0 3;0 0 5;3 0 5;3 0 7;0 2 1;3 2 1;0 2 3;3 2 3;0 2 5;3 2 5;3 2 7;0 4 1;3 4 1;0 4 3;3 4 3;0 4 5;3 4 5;3 4 7;0 6 1;3 6 1;0 6 3;3 6 3;0 6 5;3 6 5;0 8 1;3 8 1;0 8 3;3 8 3;0 8 5;3 8 5;0 10 1;3 10 1;0 10 3;3 10 3;0 10 5;3 10 5;0 12 1;3 12 1;0 12 3;3 12 3;3 12 5;0 14 1;3 14 1;0 14 3"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 76 8 0 1 1 9 0 48 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 76 8 0 1 1 9 :=
  ⟨0, 48, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (77-1) (9-1) u v 1 9 := ⟨_, _, cert⟩
end JSP773.R43.S77_9_1_9
