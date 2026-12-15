module
public import JSP773.RankPredicate
import JSP773.RankWitness

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.BasisY_5_1
open JSP773.Comp43
def entriesY : String := "99993 99997 100001;42687 85710 28586;98723 256 99875"
def PhiY : List (List Nat) := basisMatrix% entriesY
def PhiY' : List (List Nat) := [[90717, 14931, 73622],
  [60716, 14931, 31902],
  [14286, 80558, 36199]]
def qY : List Nat := [13350816893441226980336344580134689, 7672772170531436223934181440323857, 5820576187272967306852807011813815]
theorem sideY : sideOk 5 1 2 1 3 PhiY PhiY' qY = true := by decide +kernel
end JSP773.R43.BasisY_5_1
