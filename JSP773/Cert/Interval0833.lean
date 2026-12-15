module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R833
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 37, l := 5, Ln := 26, Ld := 3, op := false, Hn := 37, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -43, J := 5 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "37 5 26 3 0 37 4 3 1 1 0 0 -43 5" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56" 41
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 41 N Q = true := by decide +kernel
private theorem ql : Q.length = 57 := by decide +kernel
private theorem dl : (descs row).length = 57 := by decide +kernel
private theorem b0 : blockChk2 row 41 24 57 N Q 0 57 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨41, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 57, rowChk row 41 24 57 N Q i = true
  have c0 : ∀ i < 0, rowChk row 41 24 57 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 57) (hi := 57) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R833
