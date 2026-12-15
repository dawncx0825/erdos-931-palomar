module

public import JSP773.Cert.TriGroup2

@[expose] public section

namespace JSP773.TriC0
set_option maxRecDepth 8000000
theorem lowCheck16_2 : blockOKT certLow lowGroup2 false true 5 3 = true := by
  decide +kernel
end JSP773.TriC0
