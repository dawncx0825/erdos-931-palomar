module

public import JSP773.TriC7Excl
public import JSP773.TriC8Ends

public import JSP773.TriC4MarksLow
public import JSP773.TriC4MarksMiddle
public import JSP773.TriC4MarksHigh

@[expose] public section

noncomputable section

namespace JSP773.TriC7

open JSP773.TriC0 JSP773.TriC2 OAI.NumberTheory.Vojta.Unbounded.Four

theorem owed_marks (c : Cert) (hc : c = certLow ∨ c = certMiddle ∨ c = certHigh) :
    certOK c = true ∧ MarksC c := by
  rcases hc with rfl | rfl | rfl
  · exact ⟨certOK_of_wf JSP773.TriC4.certWF_low JSP773.TriC3.certWF3_low,
      JSP773.TriC4.marks_low⟩
  · exact ⟨certOK_of_wf JSP773.TriC4.certWF_middle JSP773.TriC3.certWF3_middle,
      JSP773.TriC4.marks_middle⟩
  · exact ⟨certOK_of_wf JSP773.TriC4.certWF_high JSP773.TriC3.certWF3_high,
      JSP773.TriC4.marks_high⟩

#check owed_marks
#print axioms owed_marks

theorem owed_middle_ends : MiddleEndsJne K :=
  JSP773.TriC8.middle_ends_Jne

end JSP773.TriC7

end
