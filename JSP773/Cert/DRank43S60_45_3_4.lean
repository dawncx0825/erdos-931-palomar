module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_59_0
public import JSP773.Cert.BasisY_44_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S60_45_3_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_59_0
open JSP773.R43.BasisY_44_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (3, 0, 22), (3, 0, 24), (3, 0, 26), (3, 0, 28), (3, 0, 30), (3, 0, 32), (3, 0, 34), (3, 0, 36), (3, 0, 38), (3, 0, 40), (3, 0, 42), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 1, 6), (0, 1, 8), (0, 1, 10), (0, 1, 12), (0, 1, 14), (0, 1, 16), (0, 1, 18), (0, 1, 20), (0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 28), (0, 1, 30), (0, 1, 32), (0, 1, 34), (0, 1, 36), (0, 1, 38), (0, 1, 40), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (3, 2, 20), (3, 2, 22), (3, 2, 24), (3, 2, 26), (3, 2, 28), (3, 2, 30), (3, 2, 32), (3, 2, 34), (3, 2, 36), (3, 2, 38), (3, 2, 40), (0, 3, 0), (0, 3, 2), (0, 3, 4)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "59 44 1 0 3 4 0 53 2" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;3 0 22;3 0 24;3 0 26;3 0 28;3 0 30;3 0 32;3 0 34;3 0 36;3 0 38;3 0 40;3 0 42;0 1 0;0 1 2;0 1 4;0 1 6;0 1 8;0 1 10;0 1 12;0 1 14;0 1 16;0 1 18;0 1 20;0 1 22;0 1 24;0 1 26;0 1 28;0 1 30;0 1 32;0 1 34;0 1 36;0 1 38;0 1 40;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;3 2 20;3 2 22;3 2 24;3 2 26;3 2 28;3 2 30;3 2 32;3 2 34;3 2 36;3 2 38;3 2 40;0 3 0;0 3 2;0 3 4"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 59 44 1 0 3 4 0 53 2 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 59 44 1 0 3 4 :=
  ⟨0, 53, 2, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (60-1) (45-1) u v 3 4 := ⟨_, _, cert⟩
end JSP773.R43.S60_45_3_4
