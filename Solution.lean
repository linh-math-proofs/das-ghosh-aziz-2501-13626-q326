module

public import Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

@[expose] public section

namespace DasGhoshAziz2501Q326

/-! ## Explicit Counterexample Sequence -/

private def qFn : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k % 2 = 0 then 2 ^ (k / 2 + 1) else 4 ^ (k / 2 + 1) + 1

private def aFn : ℕ → ℕ
  | 0 => 1
  | k + 1 => aFn k * qFn (k + 1)

private lemma qFn_even (j : ℕ) : qFn (2 * j + 1) = 2 ^ (j + 1) := by
  simp [qFn]

private lemma qFn_odd (j : ℕ) : qFn (2 * j + 2) = 4 ^ (j + 1) + 1 := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  change (if (2 * j + 1) % 2 = 0 then 2 ^ ((2 * j + 1) / 2 + 1) else 4 ^ ((2 * j + 1) / 2 + 1) + 1) =
    4 ^ (j + 1) + 1
  simp [h1, h2]

private lemma qFn_ge_two (k : ℕ) : 2 ≤ qFn (k + 1) := by
  simp only [qFn]
  split_ifs
  · exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have h1 : 1 ≤ 4 ^ (k / 2 + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma blockStart_zero : blockStart qFn 0 = 0 := by
  simp [blockStart]

private lemma blockStart_succ (k : ℕ) :
    blockStart qFn (k + 1) = blockStart qFn k + (qFn (k + 1) - 1) := by
  simp [blockStart, Finset.sum_range_succ]

private lemma blockStart_even_step (j : ℕ) :
    blockStart qFn (2 * j + 1) = blockStart qFn (2 * j) + (2 ^ (j + 1) - 1) := by
  rw [blockStart_succ, qFn_even]

private lemma blockStart_odd_step (j : ℕ) :
    blockStart qFn (2 * j + 2) = blockStart qFn (2 * j + 1) + 4 ^ (j + 1) := by
  have h := blockStart_succ (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, qFn_odd, Nat.add_sub_cancel] at h
  exact h

private lemma blockStart_lt_succ (k : ℕ) :
    blockStart qFn k < blockStart qFn (k + 1) := by
  rw [blockStart_succ]
  have hq := qFn_ge_two k
  omega

private lemma blockStart_strictMono : StrictMono (blockStart qFn) :=
  strictMono_nat_of_lt_succ blockStart_lt_succ

private lemma le_blockStart (k : ℕ) : k ≤ blockStart qFn k :=
  blockStart_strictMono.id_le k

private lemma exists_block (n : ℕ) :
    ∃ k, blockStart qFn k ≤ n ∧ n < blockStart qFn (k + 1) := by
  have hex : ∃ m, n < blockStart qFn m :=
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_blockStart (n + 1))⟩
  let m := Nat.find hex
  have hm : n < blockStart qFn m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, blockStart_zero] at hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt : m - 1 < m := by omega
    have hnot := Nat.find_min hex hlt
    omega
  · rwa [Nat.sub_add_cancel hm_pos]

private lemma block_unique {n k₁ k₂ : ℕ}
    (h₁ : blockStart qFn k₁ ≤ n ∧ n < blockStart qFn (k₁ + 1))
    (h₂ : blockStart qFn k₂ ≤ n ∧ n < blockStart qFn (k₂ + 1)) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : blockStart qFn (k₁ + 1) ≤ blockStart qFn k₂ :=
      blockStart_strictMono.monotone (by omega)
    omega
  · rfl
  · have hle : blockStart qFn (k₂ + 1) ≤ blockStart qFn k₁ :=
      blockStart_strictMono.monotone (by omega)
    omega

private noncomputable def blockIdx (n : ℕ) : ℕ :=
  Classical.choose (exists_block n)

private lemma blockIdx_spec (n : ℕ) :
    blockStart qFn (blockIdx n) ≤ n ∧ n < blockStart qFn (blockIdx n + 1) :=
  Classical.choose_spec (exists_block n)

private noncomputable def dFn (n : ℕ) : ℕ :=
  (n - blockStart qFn (blockIdx n) + 1) * aFn (blockIdx n)

private noncomputable def seqS : ArithmeticSequence where
  a := aFn
  q := qFn
  d := dFn
  a_zero := rfl
  q_ge_two := qFn_ge_two
  a_step := fun _ => rfl
  d_block := by
    intro k r hr1 hr2
    set n := blockStart qFn k + r - 1
    have hmem : blockStart qFn k ≤ n ∧ n < blockStart qFn (k + 1) := by
      rw [blockStart_succ]
      omega
    have hk : blockIdx n = k := block_unique (blockIdx_spec n) hmem
    unfold dFn
    rw [hk]
    have hr : n - blockStart qFn k + 1 = r := by omega
    rw [hr]
  d_covers := by
    intro n
    have hsp := blockIdx_spec n
    have hsucc := blockStart_succ (blockIdx n)
    refine ⟨blockIdx n, n - blockStart qFn (blockIdx n) + 1, by omega, by omega, by omega⟩

/-! ## Proof of `¬ WeaklyDLI seqS` -/

private lemma blockStart_odd_le (j : ℕ) :
    blockStart qFn (2 * j + 1) ≤ 4 ^ (j + 1) := by
  induction j with
  | zero =>
    simp [blockStart, qFn]
  | succ j ih =>
    have h1 : blockStart qFn (2 * (j + 1) + 1) =
        blockStart qFn (2 * j + 2) + (2 ^ (j + 2) - 1) := by
      simpa [Nat.mul_add] using blockStart_even_step (j + 1)
    have h2 : blockStart qFn (2 * j + 2) =
        blockStart qFn (2 * j + 1) + 4 ^ (j + 1) :=
      blockStart_odd_step j
    have hpow : 2 ^ (j + 1) ≤ 4 ^ (j + 1) := Nat.pow_le_pow_left (by norm_num) _
    have h2eq : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have h4eq : 4 ^ (j + 2) = 4 * 4 ^ (j + 1) := by ring
    omega

private lemma odd_finite_of_hasDensityZero {C : Set ℕ}
    (hC : HasDensityZero (liftedSet seqS C)) :
    {k ∈ C | k % 2 = 1}.Finite := by
  classical
  obtain ⟨Nstar, hNstar⟩ := hC (1 / 2) (by norm_num)
  refine (Finset.finite_toSet (Finset.range Nstar)).subset ?_
  intro k hk
  rcases hk with ⟨hkC, hkodd⟩
  let j := k / 2
  have hkj : k = 2 * j + 1 := by omega
  have hstep : blockStart qFn (2 * j + 2) = blockStart qFn (2 * j + 1) + 4 ^ (j + 1) :=
    blockStart_odd_step j
  have h4pos : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
  let n := blockStart qFn (2 * j + 2) - 1
  have hn1 : n + 1 = blockStart qFn (2 * j + 2) := by omega
  have hle_two : n + 1 ≤ 2 * 4 ^ (j + 1) := by
    have := blockStart_odd_le j
    omega
  have hn_lt : n < Nstar := by
    by_contra hge
    have hge' : Nstar ≤ n := by omega
    have hdens := hNstar n hge'
    have hsub : Finset.Ico (blockStart qFn (2 * j + 1)) (blockStart qFn (2 * j + 2)) ⊆
        (Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS C) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      refine ⟨k, hkC, ?_, ?_⟩
      · simpa [seqS, hkj] using hm.1
      · simpa [seqS, hkj] using hm.2
    have hcard_nat : 4 ^ (j + 1) ≤
        ((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS C)).card := by
      have hcard_ico : (Finset.Ico (blockStart qFn (2 * j + 1)) (blockStart qFn (2 * j + 2))).card =
          4 ^ (j + 1) := by
        rw [Nat.card_Ico]
        omega
      rw [← hcard_ico]
      exact Finset.card_le_card hsub
    have hcard_real : (4 ^ (j + 1) : ℝ) ≤
        (((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS C)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hn1_real : (n + 1 : ℝ) ≤ 2 * (4 ^ (j + 1) : ℝ) := by
      exact_mod_cast hle_two
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_lt_iff₀ hn1_pos] at hdens
    linarith
  have hk_lt : k < Nstar := by
    have hle := le_blockStart (2 * j + 2)
    omega
  simpa [Finset.mem_range] using hk_lt

private lemma not_weaklyDLI_seqS : ¬ WeaklyDLI seqS := by
  rintro ⟨A, hAinf, hAdens⟩
  have h0 : {k ∈ A | k % 2 = 1}.Finite := by
    have hshift0 : shiftedBack A 0 = A := by
      ext k
      simp [shiftedBack]
    have hd0 := hAdens 0
    rw [hshift0] at hd0
    exact odd_finite_of_hasDensityZero hd0
  have h1 : {k ∈ shiftedBack A 1 | k % 2 = 1}.Finite :=
    odd_finite_of_hasDensityZero (hAdens 1)
  have hsub : A ⊆ {0} ∪ {k ∈ A | k % 2 = 1} ∪
      (fun k => k + 1) '' {k ∈ shiftedBack A 1 | k % 2 = 1} := by
    intro a ha
    by_cases ha0 : a = 0
    · left; left; exact ha0
    · by_cases haodd : a % 2 = 1
      · left; right; exact ⟨ha, haodd⟩
      · right
        refine ⟨a - 1, ⟨?_, by omega⟩, by dsimp only; omega⟩
        change (a - 1) + 1 ∈ A
        rwa [Nat.sub_add_cancel (by omega)]
  have hfin_rhs : ({0} ∪ {k ∈ A | k % 2 = 1} ∪
      (fun k => k + 1) '' {k ∈ shiftedBack A 1 | k % 2 = 1}).Finite :=
    ((Set.finite_singleton 0).union h0).union (h1.image _)
  exact hAinf (hfin_rhs.subset hsub)

/-! ## Zero Density of the Even-Block Lift -/

private def evenSet : Set ℕ := {k | k % 2 = 0}

private lemma sum_even_block_lt (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), (2 ^ (i + 1) - 1) < 2 ^ (J + 2) := by
  induction J with
  | zero =>
    norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hpow1 : 2 ^ (J + 1 + 1) = 2 ^ (J + 2) := by ring
    have hpow2 : 2 ^ (J + 1 + 2) = 2 ^ (J + 2) + 2 ^ (J + 2) := by ring
    omega

private lemma even_blockStart_ge (J : ℕ) (hJ : 1 ≤ J) :
    4 ^ J ≤ blockStart qFn (2 * J) := by
  have heq : 2 * J = 2 * (J - 1) + 2 := by omega
  have hstep := blockStart_odd_step (J - 1)
  rw [← heq, show J - 1 + 1 = J by omega] at hstep
  omega

private lemma hasDensityZero_even_lift : HasDensityZero (liftedSet seqS evenSet) := by
  classical
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  let J₀ := max K 1
  have hJ₀_ge1 : 1 ≤ J₀ := le_max_right K 1
  have hJ₀_gt : 4 / ε < (2 : ℝ) ^ J₀ := by
    have hK_le : (K : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast le_max_left K 1
    have hpow : (J₀ : ℝ) < (2 : ℝ) ^ J₀ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h4_div_lt : 4 / (2 : ℝ) ^ J₀ < ε := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ J₀ := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hJ₀_gt
    linarith
  refine ⟨blockStart qFn (2 * J₀), ?_⟩
  intro n hn
  let k := blockIdx n
  let J := k / 2
  have hksp := blockIdx_spec n
  have hn_lo : blockStart qFn (2 * J) ≤ n :=
    le_trans (blockStart_strictMono.monotone (by omega)) hksp.1
  have hn_hi : n < blockStart qFn (2 * J + 2) :=
    lt_of_lt_of_le hksp.2 (blockStart_strictMono.monotone (by omega))
  have hJ_ge : J₀ ≤ J := by
    have hlt : blockStart qFn (2 * J₀) < blockStart qFn (2 * J + 2) := lt_of_le_of_lt hn hn_hi
    have hidx : 2 * J₀ < 2 * J + 2 := blockStart_strictMono.lt_iff_lt.mp hlt
    omega
  have hJ_ge1 : 1 ≤ J := le_trans hJ₀_ge1 hJ_ge
  have hsub : (Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS evenSet) ⊆
      (Finset.range (J + 1)).biUnion
        (fun i => Finset.Ico (blockStart qFn (2 * i)) (blockStart qFn (2 * i + 1))) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm.2 with ⟨k', hk'even, hlo, hhi⟩
    change k' % 2 = 0 at hk'even
    let i := k' / 2
    have hk'eq : k' = 2 * i := by omega
    have hi_lt : i < J + 1 := by
      by_contra hge
      have hle : blockStart qFn (2 * J + 2) ≤ blockStart qFn (2 * i) :=
        blockStart_strictMono.monotone (by omega)
      have hlo' : blockStart qFn (2 * i) ≤ m := by simpa [seqS, hk'eq] using hlo
      omega
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_Ico.mpr ?_⟩
    exact ⟨by simpa [seqS, hk'eq] using hlo, by simpa [seqS, hk'eq] using hhi⟩
  have hcard_lt : ((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS evenSet)).card <
      2 ^ (J + 2) := by
    calc ((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS evenSet)).card
        ≤ ((Finset.range (J + 1)).biUnion
            (fun i => Finset.Ico (blockStart qFn (2 * i)) (blockStart qFn (2 * i + 1)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (J + 1),
            (Finset.Ico (blockStart qFn (2 * i)) (blockStart qFn (2 * i + 1))).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (J + 1), (2 ^ (i + 1) - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.card_Ico, blockStart_even_step i]
          omega
      _ < 2 ^ (J + 2) := sum_even_block_lt J
  have hdenom_gt : 4 ^ J < n + 1 := by
    have := even_blockStart_ge J hJ_ge1
    omega
  have hcard_real : (((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS evenSet)).card : ℝ) <
      (2 : ℝ) ^ (J + 2) := by
    exact_mod_cast hcard_lt
  have hdenom_real : (4 : ℝ) ^ J < (n + 1 : ℝ) := by
    exact_mod_cast hdenom_gt
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ J := by positivity
  have hn1pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hratio_eq : (2 : ℝ) ^ (J + 2) / (4 : ℝ) ^ J = 4 / (2 : ℝ) ^ J := by
    have h4 : (4 : ℝ) ^ J = (2 : ℝ) ^ J * (2 : ℝ) ^ J := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have h2 : (2 : ℝ) ^ (J + 2) = 4 * (2 : ℝ) ^ J := by ring
    rw [h4, h2]
    have h2pos : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp
  have hpow_le : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ J :=
    pow_le_pow_right₀ (by norm_num) hJ_ge
  have hdiv_le : 4 / (2 : ℝ) ^ J ≤ 4 / (2 : ℝ) ^ J₀ :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
  calc ((((Finset.range (n + 1)).filter (fun m => m ∈ liftedSet seqS evenSet)).card : ℝ) / (n + 1 : ℝ))
      < (2 : ℝ) ^ (J + 2) / (n + 1 : ℝ) := div_lt_div_of_pos_right hcard_real hn1pos
    _ ≤ (2 : ℝ) ^ (J + 2) / (4 : ℝ) ^ J :=
        div_le_div_of_nonneg_left (by positivity) h4pos hdenom_real.le
    _ = 4 / (2 : ℝ) ^ J := hratio_eq
    _ ≤ 4 / (2 : ℝ) ^ J₀ := hdiv_le
    _ < ε := h4_div_lt

/-! ## Continuum Injection into `StatisticallyCharacterized seqS` -/

private lemma aFn_pos (k : ℕ) : 0 < aFn k := by
  induction k with
  | zero => simp [aFn]
  | succ k ih =>
    have hq := qFn_ge_two k
    exact Nat.mul_pos ih (by omega)

private lemma aFn_dvd_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : aFn k₁ ∣ aFn k₂ := by
  induction k₂, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact dvd_mul_of_dvd_left ih (qFn (k + 1))

private lemma aFn_odd_step (j : ℕ) :
    aFn (2 * j + 3) = aFn (2 * j + 1) * ((4 ^ (j + 1) + 1) * 2 ^ (j + 2)) := by
  have h1 : aFn (2 * j + 3) = aFn (2 * j + 2) * qFn (2 * j + 3) := rfl
  have h2 : aFn (2 * j + 2) = aFn (2 * j + 1) * qFn (2 * j + 2) := rfl
  rw [h1, h2, qFn_odd j, show 2 * j + 3 = 2 * (j + 1) + 1 by omega, qFn_even (j + 1)]
  ring

private lemma aFn_odd_ratio_ge (j : ℕ) :
    20 * aFn (2 * j + 1) ≤ aFn (2 * j + 3) := by
  rw [aFn_odd_step j]
  have h4 : 5 ≤ 4 ^ (j + 1) + 1 := by
    have : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 4 ≤ 2 ^ (j + 2) := by
    exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmul : 20 ≤ (4 ^ (j + 1) + 1) * 2 ^ (j + 2) := by
    calc 20 = 5 * 4 := by norm_num
      _ ≤ (4 ^ (j + 1) + 1) * 2 ^ (j + 2) := Nat.mul_le_mul h4 h2
  calc 20 * aFn (2 * j + 1)
      = aFn (2 * j + 1) * 20 := Nat.mul_comm _ _
    _ ≤ aFn (2 * j + 1) * ((4 ^ (j + 1) + 1) * 2 ^ (j + 2)) := Nat.mul_le_mul_left _ hmul

private lemma aFn_odd_shift_ge (m t : ℕ) :
    20 ^ t * aFn (2 * m + 1) ≤ aFn (2 * (m + t) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := aFn_odd_ratio_ge (m + t)
    have heq : 2 * (m + (t + 1)) + 1 = 2 * (m + t) + 3 := by omega
    rw [heq]
    calc 20 ^ (t + 1) * aFn (2 * m + 1)
        = 20 * (20 ^ t * aFn (2 * m + 1)) := by ring
      _ ≤ 20 * aFn (2 * (m + t) + 1) := Nat.mul_le_mul_left 20 ih
      _ ≤ aFn (2 * (m + t) + 3) := hstep

private def beta (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def term (s : ℕ → Bool) (j : ℕ) : ℝ :=
  beta (s j) / (aFn (2 * j + 1) : ℝ)

private lemma term_nonneg (s : ℕ → Bool) (j : ℕ) : 0 ≤ term s j := by
  unfold term beta
  split_ifs <;> positivity

private noncomputable def majorTerm (m t : ℕ) : ℝ :=
  (1 / (aFn (2 * m + 1) : ℝ)) * ((1 / 20 : ℝ) ^ t)

private lemma term_le_major (s : ℕ → Bool) (m t : ℕ) :
    term s (m + t) ≤ majorTerm m t := by
  unfold term majorTerm beta
  have ha_pos : (0 : ℝ) < (aFn (2 * m + 1) : ℝ) := by exact_mod_cast aFn_pos (2 * m + 1)
  have hshift : (20 : ℝ) ^ t * (aFn (2 * m + 1) : ℝ) ≤ (aFn (2 * (m + t) + 1) : ℝ) := by
    exact_mod_cast aFn_odd_shift_ge m t
  have h1 : (if s (m + t) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  calc (if s (m + t) then (1 : ℝ) else 0) / (aFn (2 * (m + t) + 1) : ℝ)
      ≤ 1 / (aFn (2 * (m + t) + 1) : ℝ) := by
        exact div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ 1 / ((20 : ℝ) ^ t * (aFn (2 * m + 1) : ℝ)) := by
        exact one_div_le_one_div_of_le (by positivity) hshift
    _ = (1 / (aFn (2 * m + 1) : ℝ)) * ((1 / 20 : ℝ) ^ t) := by
        rw [one_div_pow]
        ring

private lemma summable_major (m : ℕ) : Summable (majorTerm m) := by
  unfold majorTerm
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 20 : ℝ) < 1)).mul_left _

private lemma tsum_major (m : ℕ) :
    ∑' t, majorTerm m t = 20 / (19 * (aFn (2 * m + 1) : ℝ)) := by
  unfold majorTerm
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma summable_term_shift (s : ℕ → Bool) (m : ℕ) :
    Summable (fun t => term s (m + t)) :=
  Summable.of_nonneg_of_le (fun t => term_nonneg s (m + t)) (term_le_major s m) (summable_major m)

private lemma summable_term (s : ℕ → Bool) : Summable (term s) := by
  simpa using summable_term_shift s 0

private lemma tail_le (s : ℕ → Bool) (m : ℕ) :
    ∑' t, term s (m + t) ≤ 20 / (19 * (aFn (2 * m + 1) : ℝ)) := by
  calc ∑' t, term s (m + t)
      ≤ ∑' t, majorTerm m t :=
        (summable_term_shift s m).tsum_le_tsum (term_le_major s m) (summable_major m)
    _ = 20 / (19 * (aFn (2 * m + 1) : ℝ)) := tsum_major m

private noncomputable def xVal (s : ℕ → Bool) : ℝ := ∑' j, term s j

private lemma xVal_split (s : ℕ → Bool) (m : ℕ) :
    xVal s = (∑ j ∈ Finset.range m, term s j) + ∑' t, term s (m + t) := by
  unfold xVal
  have h := (summable_term s).sum_add_tsum_nat_add m
  rw [← h]
  congr 1
  refine tsum_congr fun t => ?_
  rw [Nat.add_comm]

private lemma xVal_mem_Ico (s : ℕ → Bool) : xVal s ∈ Set.Ico (0 : ℝ) (0 + 1) := by
  refine ⟨tsum_nonneg (fun j => term_nonneg s j), ?_⟩
  have htail := tail_le s 0
  have ha1 : aFn 1 = 2 := by simp [aFn, qFn]
  have hx : xVal s = ∑' t, term s (0 + t) := by simp [xVal]
  rw [hx]
  rw [ha1] at htail
  norm_num at htail ⊢
  linarith

private lemma xVal_injective : Function.Injective xVal := by
  intro s₁ s₂ heq
  by_contra hne
  have hex : ∃ j, s₁ j ≠ s₂ j := Function.ne_iff.mp hne
  let m := Nat.find hex
  have hm_ne : s₁ m ≠ s₂ m := Nat.find_spec hex
  have hm_eq : ∀ j < m, s₁ j = s₂ j := by
    intro j hj
    have hnot := Nat.find_min hex hj
    simpa using hnot
  have hsum_eq : ∑ j ∈ Finset.range m, term s₁ j = ∑ j ∈ Finset.range m, term s₂ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [term, hm_eq j hj]
  have hsplit1 : xVal s₁ = (∑ j ∈ Finset.range m, term s₁ j) + term s₁ m +
      ∑' t, term s₁ (m + 1 + t) := by
    rw [xVal_split s₁ (m + 1), Finset.sum_range_succ]
  have hsplit2 : xVal s₂ = (∑ j ∈ Finset.range m, term s₂ j) + term s₂ m +
      ∑' t, term s₂ (m + 1 + t) := by
    rw [xVal_split s₂ (m + 1), Finset.sum_range_succ]
  have hdiff : term s₁ m + ∑' t, term s₁ (m + 1 + t) = term s₂ m + ∑' t, term s₂ (m + 1 + t) := by
    linarith
  have ha_pos : (0 : ℝ) < (aFn (2 * m + 1) : ℝ) := by exact_mod_cast aFn_pos (2 * m + 1)
  have hratio : (20 : ℝ) * (aFn (2 * m + 1) : ℝ) ≤ (aFn (2 * m + 3) : ℝ) := by
    exact_mod_cast aFn_odd_ratio_ge m
  have htail_bound : ∀ s, ∑' t, term s (m + 1 + t) ≤ 1 / (19 * (aFn (2 * m + 1) : ℝ)) := by
    intro s
    calc ∑' t, term s (m + 1 + t)
        ≤ 20 / (19 * (aFn (2 * (m + 1) + 1) : ℝ)) := tail_le s (m + 1)
      _ = 20 / (19 * (aFn (2 * m + 3) : ℝ)) := by
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      _ ≤ 20 / (19 * (20 * (aFn (2 * m + 1) : ℝ))) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 1 / (19 * (aFn (2 * m + 1) : ℝ)) := by ring
  have hnonneg1 : 0 ≤ ∑' t, term s₁ (m + 1 + t) := tsum_nonneg (fun t => term_nonneg s₁ _)
  have hnonneg2 : 0 ≤ ∑' t, term s₂ (m + 1 + t) := tsum_nonneg (fun t => term_nonneg s₂ _)
  cases h1 : s₁ m <;> cases h2 : s₂ m
  · exact hm_ne (by rw [h1, h2])
  · have htb := htail_bound s₁
    have ht1 : term s₁ m = 0 := by simp [term, beta, h1]
    have ht2 : term s₂ m = 1 / (aFn (2 * m + 1) : ℝ) := by simp [term, beta, h2]
    have hcontra : 1 / (aFn (2 * m + 1) : ℝ) ≤ 1 / (19 * (aFn (2 * m + 1) : ℝ)) := by linarith
    have hmul := (mul_le_mul_iff_right₀ ha_pos).mpr hcontra
    have h19 : (1 / (19 * (aFn (2 * m + 1) : ℝ))) * (aFn (2 * m + 1) : ℝ) = 1 / 19 := by
      field_simp
    have h1eq : (1 / (aFn (2 * m + 1) : ℝ)) * (aFn (2 * m + 1) : ℝ) = 1 := by
      field_simp
    linarith
  · have htb := htail_bound s₂
    have ht1 : term s₁ m = 1 / (aFn (2 * m + 1) : ℝ) := by simp [term, beta, h1]
    have ht2 : term s₂ m = 0 := by simp [term, beta, h2]
    have hcontra : 1 / (aFn (2 * m + 1) : ℝ) ≤ 1 / (19 * (aFn (2 * m + 1) : ℝ)) := by linarith
    have hmul := (mul_le_mul_iff_right₀ ha_pos).mpr hcontra
    have h19 : (1 / (19 * (aFn (2 * m + 1) : ℝ))) * (aFn (2 * m + 1) : ℝ) = 1 / 19 := by
      field_simp
    have h1eq : (1 / (aFn (2 * m + 1) : ℝ)) * (aFn (2 * m + 1) : ℝ) = 1 := by
      field_simp
    linarith
  · exact hm_ne (by rw [h1, h2])

private noncomputable def phi (s : ℕ → Bool) : AddCircle (1 : ℝ) :=
  (xVal s : AddCircle (1 : ℝ))

private lemma phi_injective : Function.Injective phi := by
  intro s₁ s₂ h
  exact xVal_injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (xVal_mem_Ico s₁) (xVal_mem_Ico s₂)).mp h)

private lemma odd_block_dist_lt (s : ℕ → Bool) (m n : ℕ)
    (hn1 : blockStart qFn (2 * m + 1) ≤ n) (hn2 : n < blockStart qFn (2 * m + 2)) :
    dist ((seqS.d n : ℤ) • phi s) 0 < 1 / (2 : ℝ) ^ (m + 1) := by
  let r := n - blockStart qFn (2 * m + 1) + 1
  have hstep := blockStart_odd_step m
  have hr1 : 1 ≤ r := by omega
  have hr_le : r ≤ 4 ^ (m + 1) := by omega
  have hr_lt : r < qFn (2 * m + 2) := by
    rw [qFn_odd]
    omega
  have hn_eq : n = blockStart qFn (2 * m + 1) + r - 1 := by omega
  have hdn : seqS.d n = r * aFn (2 * m + 1) := by
    have h := seqS.d_block (2 * m + 1) r hr1 (by simpa [seqS] using hr_lt)
    simpa [seqS, ← hn_eq] using h
  let P : ℝ := ∑ j ∈ Finset.range (m + 1), (seqS.d n : ℝ) * term s j
  let T : ℝ := (seqS.d n : ℝ) * ∑' t, term s (m + 1 + t)
  have hmul_split : (seqS.d n : ℝ) * xVal s = P + T := by
    rw [xVal_split s (m + 1), mul_add, Finset.mul_sum]
  have hP_int : ∃ z : ℤ, (z : ℝ) = P := by
    have hterm_nat : ∀ j ∈ Finset.range (m + 1),
        ∃ c : ℕ, (c : ℝ) = (seqS.d n : ℝ) * term s j := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨Q, hQ⟩ := aFn_dvd_of_le (show 2 * j + 1 ≤ 2 * m + 1 by omega)
      refine ⟨if s j then r * Q else 0, ?_⟩
      have haj_ne : (aFn (2 * j + 1) : ℝ) ≠ 0 := by exact_mod_cast (aFn_pos (2 * j + 1)).ne'
      have hQ_real : (aFn (2 * m + 1) : ℝ) = (aFn (2 * j + 1) : ℝ) * (Q : ℝ) := by
        exact_mod_cast hQ
      unfold term beta
      rw [hdn]
      push_cast
      rw [hQ_real]
      split_ifs
      · field_simp
      · simp
    choose c hc using hterm_nat
    refine ⟨∑ j ∈ (Finset.range (m + 1)).attach, (c j.1 j.2 : ℤ), ?_⟩
    push_cast
    dsimp only [P]
    rw [← Finset.sum_attach (Finset.range (m + 1)) (fun j => (seqS.d n : ℝ) * term s j)]
    refine Finset.sum_congr rfl fun j _ => hc j.1 j.2
  have hcircle_eq : ((seqS.d n : ℤ) • phi s) = (T : AddCircle (1 : ℝ)) := by
    obtain ⟨z, hz⟩ := hP_int
    have hsmul : ((seqS.d n : ℤ) • (xVal s : AddCircle (1 : ℝ))) =
        (((seqS.d n : ℤ) • xVal s : ℝ) : AddCircle (1 : ℝ)) :=
      (map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
        (seqS.d n : ℤ) (xVal s)).symm
    change ((seqS.d n : ℤ) • (xVal s : AddCircle (1 : ℝ))) = (T : AddCircle (1 : ℝ))
    rw [hsmul, zsmul_eq_mul, Int.cast_natCast, hmul_split]
    have hadd : ((P + T : ℝ) : AddCircle (1 : ℝ)) =
        (P : AddCircle (1 : ℝ)) + (T : AddCircle (1 : ℝ)) := rfl
    rw [hadd]
    have hP0 : (P : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨z, by simpa using hz⟩
    rw [hP0, zero_add]
  have hT_nonneg : 0 ≤ T := by
    exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg (fun t => term_nonneg s _))
  have hT_lt : T < 1 / (2 : ℝ) ^ (m + 1) := by
    have htail := tail_le s (m + 1)
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at htail
    have hdn_real : (seqS.d n : ℝ) = (r : ℝ) * (aFn (2 * m + 1) : ℝ) := by
      exact_mod_cast hdn
    have ha_step_real : (aFn (2 * m + 3) : ℝ) =
        (aFn (2 * m + 1) : ℝ) * (((4 : ℝ) ^ (m + 1) + 1) * (2 : ℝ) ^ (m + 2)) := by
      exact_mod_cast aFn_odd_step m
    have ha_ne : (aFn (2 * m + 1) : ℝ) ≠ 0 := by exact_mod_cast (aFn_pos (2 * m + 1)).ne'
    have hr_lt_real : (r : ℝ) < (4 : ℝ) ^ (m + 1) + 1 := by
      exact_mod_cast (show r < 4 ^ (m + 1) + 1 by omega)
    have hT_le1 : T ≤ (seqS.d n : ℝ) * (20 / (19 * (aFn (2 * m + 3) : ℝ))) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    have hsimp1 : (seqS.d n : ℝ) * (20 / (19 * (aFn (2 * m + 3) : ℝ))) =
        (20 * (r : ℝ)) / (19 * (((4 : ℝ) ^ (m + 1) + 1) * (2 : ℝ) ^ (m + 2))) := by
      rw [hdn_real, ha_step_real]
      field_simp
    have hlt1 : (20 * (r : ℝ)) / (19 * (((4 : ℝ) ^ (m + 1) + 1) * (2 : ℝ) ^ (m + 2))) <
        (20 * ((4 : ℝ) ^ (m + 1) + 1)) / (19 * (((4 : ℝ) ^ (m + 1) + 1) * (2 : ℝ) ^ (m + 2))) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      linarith
    have hsimp2 : (20 * ((4 : ℝ) ^ (m + 1) + 1)) /
        (19 * (((4 : ℝ) ^ (m + 1) + 1) * (2 : ℝ) ^ (m + 2))) =
        10 / (19 * (2 : ℝ) ^ (m + 1)) := by
      have h41_ne : ((4 : ℝ) ^ (m + 1) + 1) ≠ 0 := by positivity
      have h2_eq : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
      rw [h2_eq]
      field_simp
      ring
    have hlt2 : 10 / (19 * (2 : ℝ) ^ (m + 1)) < 1 / (2 : ℝ) ^ (m + 1) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      rw [div_lt_div_iff₀ (by positivity) h2pos]
      linarith
    linarith
  have hT_le_half : |T| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_nonneg hT_nonneg, abs_one]
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast le_trans (by norm_num : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hhalf : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2ge
    linarith
  rw [hcircle_eq, dist_zero_right]
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr hT_le_half,
    abs_of_nonneg hT_nonneg]
  exact hT_lt

private lemma phi_mem_statChar (s : ℕ → Bool) :
    phi s ∈ StatisticallyCharacterized seqS := by
  classical
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
  have hpow_le : 1 / (2 : ℝ) ^ (M₀ + 1) ≤ ε := by
    have hlt : (M₀ : ℝ) < (2 : ℝ) ^ (M₀ + 1) := by
      have h1 : M₀ < 2 ^ M₀ := Nat.lt_two_pow_self
      have h2 : 2 ^ M₀ ≤ 2 ^ (M₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have h1 : 1 / ε < (2 : ℝ) ^ (M₀ + 1) := lt_trans hM₀ hlt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M₀ + 1) := by positivity
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  let B : Set ℕ := {n | ε ≤ dist ((seqS.d n : ℤ) • phi s) 0}
  have hB_sub : ∀ n ∈ B, n < blockStart qFn (2 * M₀) ∨ n ∈ liftedSet seqS evenSet := by
    intro n hnB
    by_cases hlt : n < blockStart qFn (2 * M₀)
    · exact Or.inl hlt
    · right
      have hge : blockStart qFn (2 * M₀) ≤ n := by omega
      let k := blockIdx n
      have hksp := blockIdx_spec n
      by_cases hkeven : k % 2 = 0
      · exact ⟨k, hkeven, hksp.1, hksp.2⟩
      · let m := k / 2
        have hkm : blockIdx n = 2 * m + 1 := by omega
        have h1 : blockStart qFn (2 * m + 1) ≤ n := by simpa [hkm] using hksp.1
        have h2 : n < blockStart qFn (2 * m + 2) := by
          simpa [hkm, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using hksp.2
        have hm_ge : M₀ ≤ m := by
          have hlt' : blockStart qFn (2 * M₀) < blockStart qFn (2 * m + 2) := lt_of_le_of_lt hge h2
          have hidx := blockStart_strictMono.lt_iff_lt.mp hlt'
          omega
        have hdist := odd_block_dist_lt s m n h1 h2
        have hpow_mono : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ (M₀ + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hge_eps : ε ≤ dist ((seqS.d n : ℤ) • phi s) 0 := hnB
        linarith
  intro η hη
  obtain ⟨N₁, hN₁⟩ := hasDensityZero_even_lift (η / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (blockStart qFn (2 * M₀) : ℝ) / η)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hsub_fin : (Finset.range (n + 1)).filter (fun k => k ∈ B) ⊆
      Finset.range (blockStart qFn (2 * M₀)) ∪
        (Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_union]
    rcases hB_sub k hk.2 with hlt | hev
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hev⟩)
  have hcard_le : ((Finset.range (n + 1)).filter (fun k => k ∈ B)).card ≤
      blockStart qFn (2 * M₀) +
        ((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card := by
    calc ((Finset.range (n + 1)).filter (fun k => k ∈ B)).card
        ≤ (Finset.range (blockStart qFn (2 * M₀)) ∪
            (Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card :=
          Finset.card_le_card hsub_fin
      _ ≤ (Finset.range (blockStart qFn (2 * M₀))).card +
            ((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card :=
          Finset.card_union_le _ _
      _ = blockStart qFn (2 * M₀) +
            ((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card := by
          rw [Finset.card_range]
  have hcard_real : (((Finset.range (n + 1)).filter (fun k => k ∈ B)).card : ℝ) ≤
      (blockStart qFn (2 * M₀) : ℝ) +
        (((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpart1 : (blockStart qFn (2 * M₀) : ℝ) / (n + 1 : ℝ) < η / 2 := by
    have hn2_real : (N₂ : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (show N₂ < n + 1 by omega)
    have hgt : 2 * (blockStart qFn (2 * M₀) : ℝ) / η < (n + 1 : ℝ) := lt_trans hN₂ hn2_real
    rw [div_lt_iff₀ hη] at hgt
    rw [div_lt_iff₀ hn1_pos]
    linarith
  have hpart2 : (((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card : ℝ) /
      (n + 1 : ℝ) < η / 2 :=
    hN₁ n hn1
  calc ((((Finset.range (n + 1)).filter (fun k => k ∈ B)).card : ℝ) / (n + 1 : ℝ))
      ≤ ((blockStart qFn (2 * M₀) : ℝ) +
          (((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card : ℝ)) /
            (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right hcard_real hn1_pos.le
    _ = (blockStart qFn (2 * M₀) : ℝ) / (n + 1 : ℝ) +
          (((Finset.range (n + 1)).filter (fun k => k ∈ liftedSet seqS evenSet)).card : ℝ) /
            (n + 1 : ℝ) := add_div _ _ _
    _ < η / 2 + η / 2 := add_lt_add hpart1 hpart2
    _ = η := by ring

/-! ## Uncountability and Main Target -/

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  classical
  intro h
  obtain ⟨f, hf⟩ := exists_injective_nat (ℕ → Bool)
  let s : ℕ → Bool := fun n =>
    if h' : ∃ g : ℕ → Bool, f g = n then !(Classical.choose h' n) else true
  have hs : s (f s) = !(s (f s)) := by
    have hex : ∃ g : ℕ → Bool, f g = f s := ⟨s, rfl⟩
    have hch : Classical.choose hex = s := hf (Classical.choose_spec hex)
    calc s (f s)
        = if h' : ∃ g : ℕ → Bool, f g = f s then !(Classical.choose h' (f s)) else true := rfl
      _ = !(Classical.choose hex (f s)) := by simp [hex]
      _ = !(s (f s)) := by rw [hch]
  cases hval : s (f s) <;> simp [hval] at hs

private lemma not_countable_statChar :
    ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized seqS} := by
  intro h
  let f : (ℕ → Bool) → {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized seqS} :=
    fun s => ⟨phi s, phi_mem_statChar s⟩
  have hf : Function.Injective f := by
    intro s₁ s₂ heq
    exact phi_injective (congrArg Subtype.val heq)
  exact not_countable_nat_bool (Function.Injective.countable hf)

def answer : Bool := false

theorem main_target :
    if answer then MainStatement else ¬ MainStatement := by
  simp only [answer, Bool.false_eq_true, ↓reduceIte]
  intro hMain
  exact not_countable_statChar (hMain seqS not_weaklyDLI_seqS)

end DasGhoshAziz2501Q326
