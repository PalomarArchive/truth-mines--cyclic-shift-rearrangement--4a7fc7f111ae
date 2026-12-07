# Complete Dimensional Classification of Least Numerical Range Rearrangements for Weighted Cyclic Shifts (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib settling the dimensional classification of
least numerical range rearrangements for weighted cyclic shifts posed by **Chien, Kirkland, Li, and
Nakazato** (*Linear Algebra and its Applications* 678 (2023), 268–294, §7;
[`arXiv:2304.06050`](https://arxiv.org/abs/2304.06050)).

For a real weight vector $w = (w_0, \dots, w_{n-1}) \in \mathbb{R}^n$, let $S(w)$ be the
$n \times n$ weighted cyclic shift matrix with entries $S(w)_{j, (j+1) \bmod n} = w_j$ and zeros
elsewhere, and let
$$W(A) = \{ \langle x, A x \rangle_{\mathbb{C}} : x \in \mathbb{C}^n,\; \|x\|_2 = 1 \}$$
be its true numerical range on `EuclideanSpace ℂ (Fin n)`. A weight vector $w$ admits a *least
rearrangement* (`HasLeastRearrangement w`) when there exists a permutation $\sigma \in S_n$ such
that $W(S(w \circ \sigma)) \subseteq W(S(w \circ \tau))$ for every $\tau \in S_n$.

## Headline theorems (`Challenge.lean`)

All four headline theorems are listed in `comparator.json` and verified against `Solution.lean` by
Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `CyclicShiftRearrangement.forall_nonneg_hasLeastRearrangement_iff` | **Complete dimensional classification:** Every nonnegative weight vector $w : \operatorname{Fin} n \to \mathbb{R}$ admits a least numerical range rearrangement iff $n \le 5$. |
| `CyclicShiftRearrangement.hasLeastRearrangement_of_le_five` | **Positive half ($n \le 5$):** For every $n \le 5$ and every real weight vector $w : \operatorname{Fin} n \to \mathbb{R}$, $S(w)$ admits a least rearrangement. |
| `CyclicShiftRearrangement.exists_open_counterexample_set` | **Open sets of counterexamples ($n \ge 6$):** For every $n \ge 6$ and every $r > 0$, there is a nonempty open set $B \subseteq \mathbb{R}^n$ of strictly positive weight vectors within $\ell_\infty$-distance $r$ of $\mathbf{1}$ admitting no least rearrangement. |
| `CyclicShiftRearrangement.exists_distinct_positive_rational_counterexample` | **Distinct positive rational counterexamples ($n \ge 6$):** For every $n \ge 6$ and every $r > 0$, there is an injective positive rational weight vector $q : \operatorname{Fin} n \to \mathbb{Q}$ within $\ell_\infty$-distance $r$ of $\mathbf{1}$ admitting no least rearrangement. |

## Attribution and scope

- **Orders $n = 4, 5$:** Existence of least rearrangements for nonnegative weights in orders $4$ and
  $5$ was proved by Chien, Kirkland, Li, and Nakazato (2023, Theorems 4.4 and 5.3). Our proof in
  `CyclicShiftRearrangement/LowDimensions.lean` independently recovers existence uniformly for all
  real weight vectors (including zero and repeated weights) via the exact characteristic polynomial
  of the doubled Hermitian part and maximization of the degree-2 cyclic matching polynomial
  $M_2(w \circ \sigma)$.
- **Order $n = 6$ numerical failure:** Simon Marionnet (*Linear Algebra and its Applications* 737
  (2026), 55–79, Remark 4.1; [`arXiv:2512.17399`](https://arxiv.org/abs/2512.17399)) already
  identified the failure of least-range existence in dimension $n = 6$ via a numerical example.
- **Contribution formalized here:** The uniform all-order proof for every $n \ge 6$ establishing
  nonempty open sets of positive counterexamples and pairwise distinct positive rational
  counterexamples in every neighborhood of $\mathbf{1}$, together with the unified dimensional
  classification.
- **Out of scope:** Hwa-Long Gau's greatest numerical range theorem (*Linear Algebra and its
  Applications* 682 (2024), 295–308, Theorem 2.1), which addresses the opposite extremum
  (compatible with the nonexistence of a least range for the same multiset), and higher-order
  numerical-radius minimizer classifications are separate questions and are not formalized here.

## Proof architecture

1. **Numerical range geometry (`CyclicShiftRearrangement/NumericalRange.lean`):** Self-contained
   proof of the Toeplitz–Hausdorff convexity theorem (`convex_numericalRange`), compactness
   (`isCompact_numericalRange`), Hahn–Banach directional support equivalence
   $W(A) \subseteq W(B) \iff \forall \theta,\; \lambda_\theta(A) \le \lambda_\theta(B)$ for the
   doubled Hermitian part $H_\theta(A) = e^{i\theta} A + e^{-i\theta} A^*$
   (`numericalRange_subset_iff_supportMax_le`), dihedral $D_n$ invariance
   (`numericalRange_dihedral`, `shiftSupport_dihedral`), and uniform Lipschitz stability
   $|\lambda_\theta(w) - \lambda_\theta(v)| \le 2\|w - v\|_\infty$ (`abs_shiftSupport_sub_le`).
2. **Low-dimensional existence for $n \le 5$ (`CyclicShiftRearrangement/LowDimensions.lean`):**
   $n = 0$ is vacuous; for $n = 1, 2, 3$ every permutation is dihedral; for $n = 4, 5$ the exact
   characteristic polynomial
   $$\det(x I - H_\theta(w)) = x^n - x^{n-2} \sum_j w_j^2 + x^{n-4} M_2(w) - 2 \Big(\prod_j w_j\Big) \cos(n\theta)$$
   implies that any permutation maximizing the cyclic degree-2 matching sum $M_2(w \circ \sigma)$
   simultaneously minimizes $\lambda_\theta(w \circ \sigma)$ for every $\theta \in \mathbb{R}$.
3. **Fourier perturbation expansions (`CyclicShiftRearrangement/FourierPerturbation.lean`):**
   Using the discrete Fourier basis $f_m(j) = n^{-1/2} \zeta_n^{mj}$, proves the exact first-order
   lower bound and $O(\varepsilon^2)$ upper bound at $\theta = \pi/n$
   (`shiftSupport_pi_div_n_ge`, `shiftSupport_pi_div_n_le`) and the $O(\varepsilon^3)$ second-order
   expansion at $\theta = 0$ (`shiftSupport_zero_ge`, `shiftSupport_zero_le`) with quadratic form
   $$Q(c) = \frac{1}{n^2} \sum_{m=1}^{n-1} \cot^2\!\left(\frac{\pi m}{n}\right) |\widehat{c}_m|^2.$$
4. **Exact dihedral stabilizer (`CyclicShiftRearrangement/DihedralStabilizer.lean`):** For every
   $n \ge 3$, a permutation $P \in S_n$ preserves the codimension-2 first-harmonic kernel
   $L = \{c \in \mathbb{R}^n : \widehat{c}_1 = 0\}$ iff $P \in D_n$
   (`preserves_fourierKernel_iff_isDihedral`).
5. **Uniform counterexamples for all $n \ge 6$ (`CyclicShiftRearrangement/Counterexample.lean`):**
   Separates pure cosine modes $m = 2, 3$ inside $L$ via $\cot^2(2\pi/n) > \cot^2(3\pi/n)$ under
   the adjacent transposition $T = (0, 1)$, avoids all non-dihedral proper subspaces by finite list
   induction, and combines the $\theta = \pi/n$ and $\theta = 0$ bounds with Lipschitz stability to
   obtain a nonempty open ball $B$ around $\mathbf{1} + \varepsilon c$ of positive counterexamples
   (containing an injective positive rational vector).
6. **Classification (`CyclicShiftRearrangement/Classification.lean`):** Combines the positive and
   negative halves to establish `forall_nonneg_hasLeastRearrangement_iff`.

## Prior-art checks

Automated prior-art searches on 2026-12-04 (across 10 public venues: arXiv, OpenAlex, Hexagon Math,
Zenodo, Palomar Registry, GitHub repositories, GitHub code, GitHub issues/PRs,
`lefttosolve2/open-math-agents`, and upstream PRs/issues) and a targeted re-check on 2026-12-07
(arXiv API, Palomar Registry API, Crossref, and DataCite) retrieved Chien, Kirkland, Li, and
Nakazato (2023) and Marionnet (2026) and found no prior proof or formalization of the uniform
all-order $n \ge 6$ open-set / distinct-rational theorem. Because unindexed or paywalled journals,
MathSciNet, zbMATH, Google Scholar, and manuscripts using different terminology were not
exhaustively searched, mathematical priority and novelty outside the searched venues and literature
are unknown. Literature searches and statement-fidelity checks are separate automated external
checks and are not verified by Lean's kernel.

## Module layout

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `CyclicShiftRearrangement/ChallengeDefs.lean` — shared core definitions (`weightedCyclicShift`,
  `matApply`, `rayleigh`, `numericalRange`, `HasLeastRearrangement`), byte-identical with
  `Challenge.lean`.
- `CyclicShiftRearrangement/Defs.lean` — doubled Hermitian part, directional support, dihedral
  permutations, and basic Rayleigh/Hermitian identities.
- `CyclicShiftRearrangement/NumericalRange.lean` — Toeplitz–Hausdorff convexity, compactness,
  Hahn–Banach support equivalence, dihedral invariance, and Lipschitz stability.
- `CyclicShiftRearrangement/LowDimensions.lean` — matching-polynomial existence proof for $n \le 5$.
- `CyclicShiftRearrangement/FourierPerturbation.lean` — discrete Fourier basis and explicit
  perturbation bounds at $\theta = \pi/n$ and $\theta = 0$.
- `CyclicShiftRearrangement/DihedralStabilizer.lean` — exact dihedral stabilizer of the
  first-harmonic kernel $L$.
- `CyclicShiftRearrangement/Counterexample.lean` — uniform open sets and distinct positive rational
  counterexamples for all $n \ge 6$.
- `CyclicShiftRearrangement/Classification.lean` — unified dimensional classification (`iff`).
- `CyclicShiftRearrangement.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Lean's kernel (`v4.35.0`) and Palomar Comparator verify the formal Lean proofs in `Solution.lean`
and `CyclicShiftRearrangement/` against the four theorem types in `Challenge.lean`. All formal
proofs use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` outside `Challenge.lean`, zero `native_decide`, and zero `decide +kernel`.

## References

- M.-T. Chien, S. Kirkland, C.-K. Li, and H. Nakazato, *Numerical ranges of cyclic shift matrices*,
  Linear Algebra and its Applications 678 (2023), 268–294,
  [DOI:10.1016/j.laa.2023.08.024](https://doi.org/10.1016/j.laa.2023.08.024)
  ([arXiv:2304.06050](https://arxiv.org/abs/2304.06050)).
- H.-L. Gau, *Proof of a conjecture on numerical ranges of weighted cyclic matrices*, Linear Algebra
  and its Applications 682 (2024), 295–308,
  [DOI:10.1016/j.laa.2023.11.017](https://doi.org/10.1016/j.laa.2023.11.017).
- S. Marionnet, *Minimizing numerical radius of weighted cyclic matrices under permutation of the
  weights*, Linear Algebra and its Applications 737 (2026), 55–79,
  [DOI:10.1016/j.laa.2026.02.007](https://doi.org/10.1016/j.laa.2026.02.007)
  ([arXiv:2512.17399](https://arxiv.org/abs/2512.17399)).
- S. Marionnet, *Numerical range of finite perturbations of a 2-periodic weighted shift*,
  [arXiv:2611.21280](https://arxiv.org/abs/2611.21280) (2026).

## License

MIT License (see `LICENSE`).
