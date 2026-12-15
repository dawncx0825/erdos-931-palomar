module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_65_1
public import JSP773.Cert.BasisY_43_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S66_44_2_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_65_1
open JSP773.R43.BasisY_43_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (0, 0, 14), (0, 0, 16), (0, 0, 18), (0, 0, 20), (0, 0, 22), (0, 0, 24), (0, 0, 26), (0, 0, 28), (0, 0, 30), (0, 0, 32), (0, 0, 34), (0, 0, 36), (0, 0, 38), (0, 0, 40), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 1, 9), (3, 1, 11), (3, 1, 13), (3, 1, 15), (3, 1, 17), (3, 1, 19), (3, 1, 21), (3, 1, 23), (3, 1, 25), (3, 1, 27), (3, 1, 29), (3, 1, 31), (3, 1, 33), (3, 1, 35), (3, 1, 37), (3, 1, 39), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (0, 2, 14), (0, 2, 16), (0, 2, 18), (0, 2, 20), (0, 2, 22), (0, 2, 24), (0, 2, 26), (0, 2, 28), (0, 2, 30), (0, 2, 32), (0, 2, 34), (0, 2, 36), (0, 2, 38), (3, 3, 1), (3, 3, 3), (3, 3, 5), (3, 3, 7), (3, 3, 9), (3, 3, 11), (3, 3, 13), (3, 3, 15), (3, 3, 17), (3, 3, 19), (3, 3, 21), (3, 3, 23), (3, 3, 25), (3, 3, 27)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "65 43 0 1 2 3 0 58 2" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;0 0 14;0 0 16;0 0 18;0 0 20;0 0 22;0 0 24;0 0 26;0 0 28;0 0 30;0 0 32;0 0 34;0 0 36;0 0 38;0 0 40;3 1 1;3 1 3;3 1 5;3 1 7;3 1 9;3 1 11;3 1 13;3 1 15;3 1 17;3 1 19;3 1 21;3 1 23;3 1 25;3 1 27;3 1 29;3 1 31;3 1 33;3 1 35;3 1 37;3 1 39;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;0 2 14;0 2 16;0 2 18;0 2 20;0 2 22;0 2 24;0 2 26;0 2 28;0 2 30;0 2 32;0 2 34;0 2 36;0 2 38;3 3 1;3 3 3;3 3 5;3 3 7;3 3 9;3 3 11;3 3 13;3 3 15;3 3 17;3 3 19;3 3 21;3 3 23;3 3 25;3 3 27"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 65 43 0 1 2 3 0 58 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 65 43 0 1 2 3 :=
  ⟨0, 58, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (66-1) (44-1) u v 2 3 := ⟨_, _, cert⟩
end JSP773.R43.S66_44_2_3
