module

public import CyclicShiftRearrangement.LowDimensions
public import CyclicShiftRearrangement.Counterexample

/-!
# Complete Dimensional Classification of Least Numerical Range Rearrangements

This module combines the low-dimensional existence theorem (`hasLeastRearrangement_of_le_five` in
`CyclicShiftRearrangement.LowDimensions`) and the uniform `n ≥ 6` counterexample construction
(`exists_open_counterexample_set`, `exists_distinct_positive_rational_counterexample`, and
`exists_nonneg_counterexample_of_six_le` in `CyclicShiftRearrangement.Counterexample`) to prove the
complete dimensional classification `forall_nonneg_hasLeastRearrangement_iff`.
-/

set_option autoImplicit false

@[expose] public section

namespace CyclicShiftRearrangement

/-- **Complete dimensional classification.** Every nonnegative weight vector `w : Fin n → ℝ` admits
a least numerical range rearrangement if and only if `n ≤ 5`. -/
theorem forall_nonneg_hasLeastRearrangement_iff (n : ℕ) :
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5 := by
  constructor
  · intro hall
    by_contra hgt
    have hn : 6 ≤ n := by omega
    obtain ⟨w, hw_nn, hw_no⟩ := exists_nonneg_counterexample_of_six_le hn
    exact hw_no (hall w hw_nn)
  · intro hn w _
    exact hasLeastRearrangement_of_le_five hn w

end CyclicShiftRearrangement
