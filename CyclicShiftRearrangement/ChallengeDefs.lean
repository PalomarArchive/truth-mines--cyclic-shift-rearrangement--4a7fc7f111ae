module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Shared Core Definitions for Weighted Cyclic Shift Least Numerical Range Rearrangements

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end CyclicShiftRearrangement
