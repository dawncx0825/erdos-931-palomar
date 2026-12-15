/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Statement adapted from FormalConjectures/ErdosProblems/931.lean at
44b2fec0f6569f6c28d3f21218df1d903f960496. The module and proof have changed.
-/
module

public import JSP773.Solution

public section

namespace Erdos931

/-- For fixed lengths k₁ ≥ k₂ ≥ 3, only finitely many pairs of disjoint blocks of
consecutive positive integers in this order have products with the same prime divisors.
The blocks may be adjacent. See https://www.erdosproblems.com/931. -/
theorem erdos_931 : ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite :=
  JSP773.erdos_931

end Erdos931
