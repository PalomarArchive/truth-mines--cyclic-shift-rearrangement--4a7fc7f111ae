module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Complete Dimensional Classification of Least Numerical Range Rearrangements for Weighted Cyclic Shifts

For a real weight vector `w : Fin n → ℝ`, let `S(w)` be the `n × n` weighted cyclic shift matrix
with entries `S(w)_{j, (j+1) mod n} = w_j` and zeros elsewhere (`weightedCyclicShift w`), and let
`W(A) = {⟪x, A x⟫_ℂ | ‖x‖₂ = 1}` be its true numerical range on `EuclideanSpace ℂ (Fin n)`
(`numericalRange A`). A weight vector `w` admits a **least rearrangement** (`HasLeastRearrangement w`)
if there is a permutation `σ` of `Fin n` such that `W(S(w ∘ σ)) ⊆ W(S(w ∘ τ))` for every
permutation `τ` of `Fin n`.

Chien, Kirkland, Li, and Nakazato (*Linear Algebra and its Applications* 678 (2023), 268–294, §7;
`arXiv:2304.06050`) asked whether every multiset of `n` nonnegative weights admits a least
numerical range rearrangement, having proved existence in orders `n = 4` and `n = 5` (Theorems 4.4
and 5.3). Marionnet (*Linear Algebra and its Applications* 737 (2026), 55–79, Remark 4.1;
`arXiv:2512.17399`) identified the failure of least-range existence in dimension `n = 6` via a
numerical example.

This challenge states the complete dimensional classification across all orders `n : ℕ`:

1. `forall_nonneg_hasLeastRearrangement_iff`: every nonnegative weight vector `w : Fin n → ℝ`
   admits a least numerical range rearrangement if and only if `n ≤ 5`.
2. `hasLeastRearrangement_of_le_five`: for every `n ≤ 5` and every real (in particular,
   nonnegative) weight vector `w : Fin n → ℝ`, `S(w)` admits a least rearrangement (recovering
   existence in orders `n = 4, 5` uniformly for all real weights, including repeated or zero
   weights, and covering `n ≤ 3` by dihedral invariance / vacuity at `n = 0`).
3. `exists_open_counterexample_set`: for every `n ≥ 6` and every `r > 0`, there is a nonempty open
   set `B ⊆ (Fin n → ℝ)` of strictly positive weight vectors within `ℓ∞`-distance `r` of the
   constant vector `1` such that no `v ∈ B` admits a least rearrangement.
4. `exists_distinct_positive_rational_counterexample`: for every `n ≥ 6` and every `r > 0`, there
   is an injective positive rational weight vector `q : Fin n → ℚ` within `ℓ∞`-distance `r` of `1`
   admitting no least rearrangement.

Scope note: Gau's greatest numerical range theorem (*Linear Algebra and its Applications* 682
(2024), 295–308, Theorem 2.1) and higher-order numerical-radius minimizer classifications are
separate problems and are not stated here.
-/

set_option autoImplicit false

@[expose] public section

namespace CyclicShiftRearrangement

/-- The weighted cyclic shift matrix `S(w)` of order `n`, with `S(w)_{j, (j+1) mod n} = w_j` and
all other entries zero. -/
def weightedCyclicShift {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i.val + 1) % n = j.val then (w i : ℂ) else 0

/-- Linear action of a complex `n × n` matrix on `EuclideanSpace ℂ (Fin n)`. -/
def matApply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

/-- Quadratic form / Rayleigh value `x^* A x = ⟪x, A x⟫_ℂ` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  @inner ℂ _ _ x (matApply A x)

/-- True numerical range `W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` of `A` on `EuclideanSpace ℂ (Fin n)`. -/
def numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z : ℂ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ rayleigh A x = z}

/-- A weight vector `w : Fin n → ℝ` admits a least rearrangement if some permutation `σ` has
`W(S(w ∘ σ)) ⊆ W(S(w ∘ τ))` for every permutation `τ` of `Fin n`. -/
def HasLeastRearrangement {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
    numericalRange (weightedCyclicShift (w ∘ σ)) ⊆
      numericalRange (weightedCyclicShift (w ∘ τ))

section HeadlineTheorems

/-- **Complete dimensional classification.** Every nonnegative weight vector `w : Fin n → ℝ` admits
a least numerical range rearrangement if and only if `n ≤ 5`. -/
theorem forall_nonneg_hasLeastRearrangement_iff (n : ℕ) :
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5 := by
  sorry

/-- **Positive half (`n ≤ 5`).** For every `n ≤ 5` and every real (in particular, nonnegative)
weight vector `w : Fin n → ℝ`, `S(w)` admits a least numerical range rearrangement. -/
theorem hasLeastRearrangement_of_le_five {n : ℕ} (hn : n ≤ 5) (w : Fin n → ℝ) :
    HasLeastRearrangement w := by
  sorry

/-- **Open sets of counterexamples for every `n ≥ 6`.** For every `n ≥ 6` and every `r > 0`, there
is a nonempty open set `B ⊆ (Fin n → ℝ)` of strictly positive weight vectors within `ℓ∞`-distance
`r` of the constant vector `1` such that no `v ∈ B` admits a least numerical range
rearrangement. -/
theorem exists_open_counterexample_set {n : ℕ} (hn : 6 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ B : Set (Fin n → ℝ),
      IsOpen B ∧ B.Nonempty ∧
      (∀ v ∈ B, (∀ i, 0 < v i) ∧ (∀ i, |v i - 1| < r)) ∧
      (∀ v ∈ B, ¬ HasLeastRearrangement v) := by
  sorry

/-- **Pairwise distinct positive rational counterexamples for every `n ≥ 6`.** For every `n ≥ 6`
and every `r > 0`, there exists an injective positive rational weight vector `q : Fin n → ℚ` within
`ℓ∞`-distance `r` of `1` whose weighted cyclic shift admits no least numerical range
rearrangement. -/
theorem exists_distinct_positive_rational_counterexample {n : ℕ} (hn : 6 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin n → ℚ,
      Function.Injective q ∧
      (∀ i, 0 < q i) ∧
      (∀ i, |(q i : ℝ) - 1| < r) ∧
      ¬ HasLeastRearrangement (fun i ↦ (q i : ℝ)) := by
  sorry

end HeadlineTheorems

end CyclicShiftRearrangement
