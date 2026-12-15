module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_63_1
public import JSP773.Cert.BasisY_42_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S64_43_2_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_63_1
open JSP773.R43.BasisY_42_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (0, 0, 14), (0, 0, 16), (0, 0, 18), (0, 0, 20), (0, 0, 22), (0, 0, 24), (0, 0, 26), (0, 0, 28), (0, 0, 30), (0, 0, 32), (0, 0, 34), (0, 0, 36), (0, 0, 38), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 1, 12), (3, 1, 14), (3, 1, 16), (3, 1, 18), (3, 1, 20), (3, 1, 22), (3, 1, 24), (3, 1, 26), (3, 1, 28), (3, 1, 30), (3, 1, 32), (3, 1, 34), (3, 1, 36), (3, 1, 38), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (0, 2, 14), (0, 2, 16), (0, 2, 18), (0, 2, 20), (0, 2, 22), (0, 2, 24), (0, 2, 26), (0, 2, 28), (0, 2, 30), (0, 2, 32), (0, 2, 34), (0, 2, 36), (0, 2, 38), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (3, 3, 12), (3, 3, 14), (3, 3, 16), (3, 3, 18), (3, 3, 20), (3, 3, 22), (3, 3, 24), (3, 3, 26)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "63 42 0 0 2 3 0 60 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;0 0 14;0 0 16;0 0 18;0 0 20;0 0 22;0 0 24;0 0 26;0 0 28;0 0 30;0 0 32;0 0 34;0 0 36;0 0 38;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;3 1 12;3 1 14;3 1 16;3 1 18;3 1 20;3 1 22;3 1 24;3 1 26;3 1 28;3 1 30;3 1 32;3 1 34;3 1 36;3 1 38;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;0 2 14;0 2 16;0 2 18;0 2 20;0 2 22;0 2 24;0 2 26;0 2 28;0 2 30;0 2 32;0 2 34;0 2 36;0 2 38;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;3 3 12;3 3 14;3 3 16;3 3 18;3 3 20;3 3 22;3 3 24;3 3 26"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 63 42 0 0 2 3 0 60 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 63 42 0 0 2 3 :=
  ⟨0, 60, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (64-1) (43-1) u v 2 3 := ⟨_, _, cert⟩
end JSP773.R43.S64_43_2_3
