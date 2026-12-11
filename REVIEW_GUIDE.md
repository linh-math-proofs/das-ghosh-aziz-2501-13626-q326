# Review guide: A Counterexample to a Countability Problem for Statistically Characterized Subgroups

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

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

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **3 modules** (**957 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 108 | `HasDensityZero` (L19), `blockStart` (L26), `ArithmeticSequence` (L32), `shiftedBack` (L45), `liftedSet` (L49), `WeaklyDLI` (L53), +10 more |
| [`Defs.lean`](Defs.lean) | 83 | `HasDensityZero` (L19), `blockStart` (L26), `ArithmeticSequence` (L32), `shiftedBack` (L45), `liftedSet` (L49), `WeaklyDLI` (L53), +5 more |
| [`Solution.lean`](Solution.lean) | 766 | Explicit Counterexample Sequence — `answer` (L758), `main_target` (L760) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=3 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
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
