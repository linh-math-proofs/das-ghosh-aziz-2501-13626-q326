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
