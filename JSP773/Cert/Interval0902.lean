module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R902
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 16, l := 6, Ln := 5, Ld := 2, op := false, Hn := 11, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 11, J := -4 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "16 6 5 2 0 11 4 3 1 1 1 0 11 -4" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23" 40
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 40 N Q = true := by decide +kernel
private theorem ql : Q.length = 24 := by decide +kernel
private theorem dl : (descs row).length = 24 := by decide +kernel
private theorem b0 : blockChk2 row 40 23 24 N Q 0 24 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨40, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 24, rowChk row 40 23 24 N Q i = true
  have c0 : ∀ i < 0, rowChk row 40 23 24 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 24) (hi := 24) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R902
