module
public import JSP773.RankPredicate
import JSP773.RankWitness

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.BasisY_6_1
open JSP773.Comp43
def entriesY : String := "99991 99995 99999;99683 33281 66690;9349 43407 71321"
def PhiY : List (List Nat) := basisMatrix% entriesY
def PhiY' : List (List Nat) := [[8532, 94482, 36811],
  [4762, 66877, 52762],
  [39882, 82815, 84052]]
def qY : List Nat := [7747959696757468115654815426649768, 6892057857115868778493225635752517, 12284564282324257588615774833081581]
theorem sideY : sideOk 6 1 2 1 3 PhiY PhiY' qY = true := by decide +kernel
end JSP773.R43.BasisY_6_1
