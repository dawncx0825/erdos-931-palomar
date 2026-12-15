module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R805
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 26, l := 5, Ln := 17, Ld := 3, op := false, Hn := 25, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -5, J := 1 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "26 5 17 3 0 25 4 3 1 1 1 0 -5 1" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38" 41
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 41 N Q = true := by decide +kernel
private theorem ql : Q.length = 39 := by decide +kernel
private theorem dl : (descs row).length = 39 := by decide +kernel
private theorem b0 : blockChk2 row 41 24 39 N Q 0 39 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨41, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 39, rowChk row 41 24 39 N Q i = true
  have c0 : ∀ i < 0, rowChk row 41 24 39 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 39) (hi := 39) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R805
