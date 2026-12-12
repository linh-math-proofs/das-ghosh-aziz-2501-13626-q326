# Review guide: Weak Density-Lifting Invariance, Mesoscopic Blocks, and Uncountable Statistically Characterized Subgroups

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24985490](https://doi.org/10.5281/zenodo.24985490)
- **Source problem:** [arXiv:2501.13626](https://arxiv.org/abs/2501.13626)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 108 | `5054bd29e95746db9f9f3c2ac8c1e3329b21ed756eee2db0190997a50807d61a` |
| [`Defs.lean`](Defs.lean) | 83 | `5912e14ddb218208f2c7d21d60c4e376fb8ec7c9ef45bc07c7796686b76ebf58` |
| [`comparator.json`](comparator.json) | 15 | `6905b3e42ad1a45056ef8d1c33f624b2a7ce647c783aad08d2354d5b986471fb` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `DasGhoshAziz2501Q326.main_target`
- **Exported answer/definition(s):** `DasGhoshAziz2501Q326.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

namespace DasGhoshAziz2501Q326

/-- Zero natural density, using initial segments `{0, ..., n}`. Including the
zero index and using `n + 1` rather than `n` does not change the zero-density
property. -/
noncomputable def HasDensityZero (s : Set ℕ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (↑(((Finset.range (n + 1)).filter (fun k => k ∈ s)).card) /
      (n + 1 : ℝ)) < ε

/-- The first zero-based index of the block belonging to `a_k`. -/
def blockStart (q : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (q (i + 1) - 1)

/-- Arithmetic sequence data together with its canonical block expansion.
`q (k+1)` is the ratio `a_(k+1) / a_k`; block `k` consists of
`r * a k` for `1 ≤ r < q (k+1)`. -/
structure ArithmeticSequence where
  a : ℕ → ℕ
  q : ℕ → ℕ
  d : ℕ → ℕ
  a_zero : a 0 = 1
  q_ge_two : ∀ k, 2 ≤ q (k + 1)
  a_step : ∀ k, a (k + 1) = a k * q (k + 1)
  d_block : ∀ k r, 1 ≤ r → r < q (k + 1) →
    d (blockStart q k + r - 1) = r * a k
  d_covers : ∀ n, ∃ k r, 1 ≤ r ∧ r < q (k + 1) ∧
    n = blockStart q k + r - 1

/-- The shifted set `A - m = {k | k + m ∈ A}` used in weak dli. -/
def shiftedBack (A : Set ℕ) (m : ℕ) : Set ℕ :=
  {k | k + m ∈ A}

/-- Lift a set of block indices to the corresponding indices of `d`. -/
def liftedSet (S : ArithmeticSequence) (A : Set ℕ) : Set ℕ :=
  {n | ∃ k, k ∈ A ∧ blockStart S.q k ≤ n ∧ n < blockStart S.q (k + 1)}

/-- The arithmetic sequence is weakly density-lifting invariant. -/
noncomputable def WeaklyDLI (S : ArithmeticSequence) : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧
    ∀ m : ℕ, HasDensityZero (liftedSet S (shiftedBack A m))

/-- Statistical convergence to zero in the circle group `ℝ/ℤ`, represented by
`AddCircle 1`. -/
noncomputable def StatisticallyConvergesToZero
    (u : ℕ → AddCircle (1 : ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    HasDensityZero {n | ε ≤ dist (u n) 0}

/-- The subgroup statistically characterized by the sequence `d`. -/
noncomputable def StatisticallyCharacterized
    (S : ArithmeticSequence) : Set (AddCircle (1 : ℝ)) :=
  {x | StatisticallyConvergesToZero (fun n => (S.d n : ℤ) • x)}

/-- The concrete arithmetic sequence from Example 3.19, `a_n = 2^(n(n+1)/2)`,
with ratios `q_n = 2^n`. -/
def paperExampleA (n : ℕ) : ℕ :=
  2 ^ (n * (n + 1) / 2)

def paperExampleQ (n : ℕ) : ℕ :=
  2 ^ n

/-- Problem 3.26: for every arithmetic sequence that is not weakly dli, the
associated statistically characterized subgroup is countable. -/
def MainStatement : Prop :=
  ∀ S : ArithmeticSequence, ¬ WeaklyDLI S →
    Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S}

/-- Example 3.19: the displayed first values of `a_n = 2^(n(n+1)/2)`. -/
theorem sanity_paper_example_a_values :
    paperExampleA 1 = 2 ∧ paperExampleA 2 = 8 ∧ paperExampleA 3 = 64 ∧
      paperExampleA 4 = 1024 := by
  sorry

/-- Example 3.19: the ratios `q_n = 2^n` for the first four indices. -/
theorem sanity_paper_example_q_values :
    paperExampleQ 1 = 2 ∧ paperExampleQ 2 = 4 ∧
      paperExampleQ 3 = 8 ∧ paperExampleQ 4 = 16 := by
  sorry

/-- Example 3.19: zero-based block starts for `q_n = 2^n`. -/
theorem sanity_paper_example_block_starts :
    blockStart paperExampleQ 0 = 0 ∧ blockStart paperExampleQ 1 = 1 ∧
      blockStart paperExampleQ 2 = 4 ∧ blockStart paperExampleQ 3 = 11 ∧
      blockStart paperExampleQ 4 = 26 := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then MainStatement else ¬ MainStatement := by
  sorry

end DasGhoshAziz2501Q326
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `DasGhoshAziz2501Q326.HasDensityZero` | Natural density zero d(S) = 0 (equivalently upper density 0 on initial segments {0, ..., n}) |
| `DasGhoshAziz2501Q326.blockStart` | Cumulative block start N_k = sum_{i=0}^{k-1} w_i with w_i = q_{i+1} - 1 |
| `DasGhoshAziz2501Q326.ArithmeticSequence` | Arithmetic sequence (a_k) with ratios q_{k+1} = a_{k+1}/a_k >= 2 and canonical block sequence (d_n) |
| `DasGhoshAziz2501Q326.shiftedBack` | Left-shifted index set A - m = {k ∈ N_0 : k + m ∈ A} |
| `DasGhoshAziz2501Q326.liftedSet` | Lifted block union L(A) = ⋃_{k ∈ A} [N_k, N_{k+1}) ∩ Z |
| `DasGhoshAziz2501Q326.WeaklyDLI` | Weak density-lifting invariance (weakly dli): existence of infinite A with d(L(A - m)) = 0 for all m >= 0 |
| `DasGhoshAziz2501Q326.StatisticallyConvergesToZero` | Statistical convergence to 0 in T = R/Z |
| `DasGhoshAziz2501Q326.StatisticallyCharacterized` | Statistically characterized subgroup t^s_{(d_n)}(T) |
| `DasGhoshAziz2501Q326.Characterized` | Classically characterized subgroup t_{(a_k)}(T) |
| `DasGhoshAziz2501Q326.not_weaklyDLI_iff_exp_growth` | Theorem 1(1), equivalence (i) <=> (iii): ¬(weakly dli) iff uniform g-step exponential growth N_k <= lambda N_{k+g} |
| `DasGhoshAziz2501Q326.not_weaklyDLI_iff_bounded_shift` | Theorem 1(1), equivalence (i) <=> (ii): ¬(weakly dli) iff uniform finite shift bound g >= 1 |
| `DasGhoshAziz2501Q326.hasDensityZero_liftedSet_iff_of_not_weaklyDLI` | Theorem 1(2): under ¬(weakly dli), d(L(D)) = 0 iff w_k / N_{k+1} -> 0 along k ∈ D |
| `DasGhoshAziz2501Q326.cantorEmbed` | Cantor-series embedding Phi : {0, 1}^D -> T, s |-> pi(sum_{k ∈ D} s_k / a_{k+1}) |
| `DasGhoshAziz2501Q326.continuum_embedding_of_divergent_null_lift` | Theorem 1(3): injectivity of Phi into t^s_{(d_n)}(T) ∩ t_{(a_k)}(T) and uncountability on any infinite q-divergent null-lift set D |
| `DasGhoshAziz2501Q326.sigma` | Exponent bijection sigma(3j+1)=2j+1, sigma(3j+2)=4j+2, sigma(3j+3)=4j+4 on N_{>= 1} |
| `DasGhoshAziz2501Q326.dyadicSeq` | Theorem 2 counterexample arithmetic sequence with permuted dyadic ratios q_n = 2^{sigma(n)} |
| `DasGhoshAziz2501Q326.tripleSet` | Mesoscopic block index set D = {3j : j ∈ N_0} |
| `DasGhoshAziz2501Q326.theorem_1_summary` | Combined Theorem 1 (Parts 1, 2, and 3) |
| `DasGhoshAziz2501Q326.theorem_2_summary` | Combined Theorem 2 (bijection onto {2^m : m >= 1}, 2 N_k < N_{k+2}, ¬WeaklyDLI, continuum embedding, uncountability) |
| `DasGhoshAziz2501Q326.MainStatement` | Problem 3.26 of Das-Ghosh-Aziz (JLMS 2025): every non-weakly-dli arithmetic sequence has countable t^s_{(d_n)}(T) |
| `DasGhoshAziz2501Q326.answer` | Boolean witness false (negative resolution of Problem 3.26) |
| `DasGhoshAziz2501Q326.main_target` | Top-level verified disproof ¬ MainStatement |

- **Formalized scope:** The compared result is DasGhoshAziz2501Q326.main_target (with answer := false), which formally disproves the universal countability claim DasGhoshAziz2501Q326.MainStatement (Problem 3.26) with no parameter restrictions using only standard Lean axioms. Supporting theorems in Solution.lean (theorem_1_summary and theorem_2_summary, outside the Comparator target list) additionally formalize the multi-step growth characterization of weak dli, the pointwise null-lift criterion, the explicit dyadic permutation witness dyadicSeq, the injective Cantor-series map from binary sequences on D into StatisticallyCharacterized S ∩ Characterized S, and uncountability. The exact continuum cardinality equality |t^s_(d_n)(T) ∩ t_(a_k)(T)| = c is deduced as a consequence in the accompanying RESEARCH_NOTE.pdf via Cantor-Bernstein using |T| = c.
- **Mechanization boundary:** The Comparator-checked target in Challenge.lean is DasGhoshAziz2501Q326.main_target (with answer := false), formally disproving the universal countability claim MainStatement using only standard axioms. Supporting Lean modules (Defs.lean, WeakDLI.lean, ContinuumEmbedding.lean, DyadicPermutation.lean, and Solution.lean) also compile sorry-free under the same standard axioms and formalize the exact multi-step growth characterization of weak dli, the pointwise null-lift criterion, the explicit dyadic ratio permutation witness dyadicSeq, the injective Cantor-series map from binary sequences on D into StatisticallyCharacterized S ∩ Characterized S, and uncountability (bundled in theorem_1_summary and theorem_2_summary). The final Cantor-Bernstein step yielding exact continuum cardinality |t^s_(d_n)(T) ∩ t_(a_k)(T)| = c from that injection and |T| = c, together with the closing literature synthesis in Remark 3, resides in RESEARCH_NOTE.pdf.
- **Statement divergences from source paper:** Three scope and presentation notes with zero loss of generality: (1) The Comparator-checked target in Challenge.lean is DasGhoshAziz2501Q326.main_target (with answer := false), establishing ¬ MainStatement (disproof of universal countability). Supporting theorems in Solution.lean (theorem_1_summary and theorem_2_summary) also formalize the multi-step growth and null-lift characterizations, the explicit dyadic permutation witness dyadicSeq, injectivity of cantorEmbed S D : (D -> Bool) -> AddCircle 1 into StatisticallyCharacterized S ∩ Characterized S, and ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S}; the exact continuum cardinality equality |t^s_(d_n)(T) ∩ t_(a_k)(T)| = c stated in Theorem 1(3) and Theorem 2 of RESEARCH_NOTE.pdf is deduced in the accompanying note via Cantor-Bernstein from that Lean-verified injection and |T| = c. (2) Defs.lean uses 0-based block indices k ∈ ℕ and initial segments {0, ..., n} of length n + 1, equivalent to the 1-based convention of Das-Ghosh-Aziz (2025) up to a shift by 1 that preserves zero natural density, weak dli, and t^s_(d_n)(T) identically. (3) Remark 3 in RESEARCH_NOTE.pdf (combining Theorem 1 with the published JLMS countability characterization summarized in arXiv:2605.16577, Theorem 1.19, and Das-Ghosh 2024, Corollary 2.4) is a prose-level literature synthesis not formalized in Lean.

## 3. Proof architecture and module map

Defs.lean defines HasDensityZero, blockStart, ArithmeticSequence, shiftedBack, liftedSet, WeaklyDLI, StatisticallyCharacterized, and MainStatement. WeakDLI.lean establishes block-index partitioning, density-zero closure properties, the exact equivalences not_weaklyDLI_iff_bounded_shift and not_weaklyDLI_iff_exp_growth (Theorem 1(1)), and the strong-induction prefix domination yielding hasDensityZero_liftedSet_iff_of_not_weaklyDLI (Theorem 1(2)). ContinuumEmbedding.lean builds the telescoping Cantor-series map cantorEmbed and proves injectivity, membership in StatisticallyCharacterized S ∩ Characterized S, and uncountability on any infinite q-divergent null-lift set (continuum_embedding_of_divergent_null_lift, Theorem 1(3)). DyadicPermutation.lean constructs the exponent bijection sigma and sequence dyadicSeq, proves dyadicQ_bijOn, two_mul_blockStart_lt_add_two, dyadicSeq_not_weaklyDLI, dyadicSeq_hasDensityZero_triples, and dyadicSeq_counterexample (Theorem 2), and Solution.lean bundles theorem_1_summary, theorem_2_summary, and main_target.

Total Lean source: **6 modules** (**2,515 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 108 | `HasDensityZero` (L19), `blockStart` (L26), `ArithmeticSequence` (L32), `shiftedBack` (L45), `liftedSet` (L49), `WeaklyDLI` (L53), +10 more |
| [`ContinuumEmbedding.lean`](ContinuumEmbedding.lean) | 758 | ContinuumEmbedding: Telescoping Cantor-Series Embedding on Divergent Null-Lift Sets — `Characterized` (L40), `two_pow_le_a` (L43), `a_pos` (L50), `a_dvd_of_le` (L54), `a_le_of_le` (L65), `tailWeight` (L71), +19 more |
| [`Defs.lean`](Defs.lean) | 83 | `HasDensityZero` (L19), `blockStart` (L26), `ArithmeticSequence` (L32), `shiftedBack` (L45), `liftedSet` (L49), `WeaklyDLI` (L53), +5 more |
| [`DyadicPermutation.lean`](DyadicPermutation.lean) | 516 | DyadicPermutation: Disproof of Problem 3.26 via Permutation of `{2^m : m ≥ 1}` — `sigma` (L39), `sigmaInv` (L53), `sigma_three_mul_add_one` (L64), `sigma_three_mul_add_two` (L70), `sigma_three_mul_add_three` (L78), `sigma_pos` (L86), +25 more |
| [`Solution.lean`](Solution.lean) | 104 | Solution: Disproof of Problem 3.26 and Characterization of Weak DLI — `theorem_1_summary` (L49), `theorem_2_summary` (L76), `answer` (L95), `main_target` (L98) |
| [`WeakDLI.lean`](WeakDLI.lean) | 946 | WeakDLI: Growth Characterization of Weak DLI and Null-Lift Sets — `blockLen` (L42), `blockStart_zero` (L45), `blockStart_succ` (L48), `blockLen_pos` (L52), `blockStart_lt_succ` (L56), `blockStart_strictMono` (L62), +25 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms DasGhoshAziz2501Q326.main_target'
```
