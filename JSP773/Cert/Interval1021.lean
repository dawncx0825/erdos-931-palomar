module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R1021
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 17, l := 3, Ln := 16, Ld := 3, op := false, Hn := 6, Hd := 1, w := 6, x := 2, y := 2, u := 0, v := 0, I := -10, J := 2 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "17 3 16 3 0 6 1 6 2 2 0 0 -10 2" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60" 41
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 41 N Q = true := by decide +kernel
private theorem ql : Q.length = 61 := by decide +kernel
private theorem dl : (descs row).length = 61 := by decide +kernel
private theorem b0 : blockChk2 row 41 24 61 N Q 0 61 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨41, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 61, rowChk row 41 24 61 N Q i = true
  have c0 : ∀ i < 0, rowChk row 41 24 61 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 61) (hi := 61) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R1021
