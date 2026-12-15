module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R737
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 126, l := 4, Ln := 116, Ld := 3, op := false, Hn := 118, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -77, J := 2 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "126 4 116 3 0 118 3 3 1 1 1 0 -77 2" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125" 42
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 42 N Q = true := by decide +kernel
private theorem ql : Q.length = 126 := by decide +kernel
private theorem dl : (descs row).length = 126 := by decide +kernel
private theorem b0 : blockChk2 row 42 25 126 N Q 0 126 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨42, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 126, rowChk row 42 25 126 N Q i = true
  have c0 : ∀ i < 0, rowChk row 42 25 126 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 126) (hi := 126) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R737
