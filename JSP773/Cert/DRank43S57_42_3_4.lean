module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_56_0
public import JSP773.Cert.BasisY_41_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S57_42_3_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_56_0
open JSP773.R43.BasisY_41_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 0, 1), (3, 0, 2), (0, 0, 3), (3, 0, 4), (0, 0, 5), (3, 0, 6), (0, 0, 7), (3, 0, 8), (0, 0, 9), (3, 0, 10), (0, 0, 11), (3, 0, 12), (0, 0, 13), (3, 0, 14), (0, 0, 15), (3, 0, 16), (0, 0, 17), (3, 0, 18), (0, 0, 19), (3, 0, 20), (0, 0, 21), (3, 0, 22), (0, 0, 23), (3, 0, 24), (0, 0, 25), (3, 0, 26), (0, 0, 27), (3, 0, 28), (0, 0, 29), (3, 0, 30), (0, 0, 31), (3, 0, 32), (0, 0, 33), (3, 0, 34), (0, 0, 35), (3, 0, 36), (0, 0, 37), (3, 0, 38), (3, 0, 40), (3, 2, 0), (0, 2, 1), (3, 2, 2), (0, 2, 3), (3, 2, 4), (0, 2, 5), (3, 2, 6), (0, 2, 7), (3, 2, 8), (0, 2, 9), (3, 2, 10), (0, 2, 11), (3, 2, 12), (0, 2, 13), (3, 2, 14), (0, 2, 15), (3, 2, 16), (0, 2, 17), (3, 2, 18), (0, 2, 19), (3, 2, 20), (0, 2, 21), (3, 2, 22)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "56 41 0 0 3 4 0 44 5" entriesX entriesY "3 0 0;0 0 1;3 0 2;0 0 3;3 0 4;0 0 5;3 0 6;0 0 7;3 0 8;0 0 9;3 0 10;0 0 11;3 0 12;0 0 13;3 0 14;0 0 15;3 0 16;0 0 17;3 0 18;0 0 19;3 0 20;0 0 21;3 0 22;0 0 23;3 0 24;0 0 25;3 0 26;0 0 27;3 0 28;0 0 29;3 0 30;0 0 31;3 0 32;0 0 33;3 0 34;0 0 35;3 0 36;0 0 37;3 0 38;3 0 40;3 2 0;0 2 1;3 2 2;0 2 3;3 2 4;0 2 5;3 2 6;0 2 7;3 2 8;0 2 9;3 2 10;0 2 11;3 2 12;0 2 13;3 2 14;0 2 15;3 2 16;0 2 17;3 2 18;0 2 19;3 2 20;0 2 21;3 2 22"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 56 41 0 0 3 4 0 44 5 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 56 41 0 0 3 4 :=
  ⟨0, 44, 5, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (57-1) (42-1) u v 3 4 := ⟨_, _, cert⟩
end JSP773.R43.S57_42_3_4
