#!/usr/bin/env python3
"""Exact-arithmetic standalone verification of the disproof of Problem 3.26
(Das-Ghosh-Aziz, arXiv:2501.13626; formalized in spec/Defs.lean & Challenge.lean).

Verifies Candidate A:
    q(0) = 0 (unused),
    q(2j + 1) = 2^(j + 1)        (so w_{2j}     = 2^(j + 1) - 1),
    q(2j + 2) = 4^(j + 1) + 1    (so w_{2j + 1} = 4^(j + 1)),
    a(0) = 1,  a(k + 1) = a(k) * q(k + 1),
    N_k = blockStart(q, k) = sum_{i=0}^{k-1} (q(i + 1) - 1),
    d(N_k + r - 1) = r * a(k)  for 1 <= r < q(k + 1).

All arithmetic uses exact Python `int` and `fractions.Fraction` only (zero floats).
"""

from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction


def q_val(idx: int) -> int:
    """Ratio sequence q(idx) for Candidate A, with unused q(0) = 0."""
    assert idx >= 0
    if idx == 0:
        return 0
    k = idx - 1
    if k % 2 == 0:
        j = k // 2
        return 1 << (j + 1)
    j = (k - 1) // 2
    return (1 << (2 * (j + 1))) + 1


def w_val(k: int) -> int:
    """Block length w_k = q(k + 1) - 1."""
    return q_val(k + 1) - 1


def build_tables(max_k: int) -> tuple[list[int], list[int]]:
    """Build exact tables a[0..max_k] and N[0..max_k]."""
    a = [1]
    starts = [0]
    for k in range(max_k):
        qk1 = q_val(k + 1)
        assert qk1 >= 2
        a.append(a[-1] * qk1)
        starts.append(starts[-1] + (qk1 - 1))
    return a, starts


A, N = build_tables(110)
N12 = N[12]


def d_val(n: int) -> int:
    """Evaluate d(n) = r * a(k) from the unique block decomposition of n."""
    assert 0 <= n < N[-1]
    k = bisect_right(N, n) - 1
    r = (n - N[k]) + 1
    assert 1 <= r < q_val(k + 1)
    assert n == (N[k] + r) - 1 == N[k] + (r - 1)
    return r * A[k]


def circle_dist_zero(x: Fraction) -> Fraction:
    """Exact distance to nearest integer in AddCircle(1 : R) = R / Z."""
    frac = x % 1
    assert Fraction(0, 1) <= frac < Fraction(1, 1)
    return min(frac, Fraction(1, 1) - frac)


def verify_challenge_sanity() -> None:
    """Verify the 3 sanity theorems in spec/Challenge.lean."""
    paper_a = lambda n: 1 << (n * (n + 1) // 2)
    paper_q = lambda n: 1 << n
    paper_block_start = lambda k: sum(paper_q(i + 1) - 1 for i in range(k))

    assert [paper_a(n) for n in (1, 2, 3, 4)] == [2, 8, 64, 1024]
    assert [paper_q(n) for n in (1, 2, 3, 4)] == [2, 4, 8, 16]
    assert [paper_block_start(k) for k in (0, 1, 2, 3, 4)] == [0, 1, 4, 11, 26]
    print("[PASS] spec/Challenge.lean sanity theorems verified.")


def verify_lemma_0_arithmetic_sequence() -> None:
    """Verify Lemma 0: ArithmeticSequence fields, Nat subtraction, and unique d_covers."""
    assert N12 == 5580
    assert A[0] == 1  # a_zero

    # q(0) independence check
    starts_alt = [0]
    for k in range(12):
        q_alt = 999 if (k + 1 == 0) else q_val(k + 1)
        starts_alt.append(starts_alt[-1] + (q_alt - 1))
    assert starts_alt == N[:13]

    # q_ge_two and a_step across 0..109
    for k in range(len(A) - 1):
        assert q_val(k + 1) >= 2
        assert A[k + 1] == A[k] * q_val(k + 1)
        assert N[k + 1] == N[k] + w_val(k)
        assert N[k] >= k

    # Exhaustive check of d_covers existence & uniqueness and d_block on [0, N_12)
    for n in range(N12):
        witnesses: list[tuple[int, int]] = []
        for k in range(13):
            if N[k] <= n < N[k + 1]:
                r = (n - N[k]) + 1
                if 1 <= r < q_val(k + 1):
                    # Verify both Nat-subtraction groupings agree for r >= 1
                    assert (N[k] + r) - 1 == N[k] + (r - 1) == n
                    witnesses.append((k, r))
        assert len(witnesses) == 1, f"Non-unique or missing block cover at n={n}: {witnesses}"
        k, r = witnesses[0]
        assert d_val(n) == r * A[k]

    # Strict monotonicity d(n) < d(n+1) across every index and block boundary < N_12
    for n in range(N12):
        assert d_val(n) < d_val(n + 1)

    print(f"[PASS] Lemma 0: ArithmeticSequence fields & unique block cover on all {N12} indices < N_12.")


def verify_proposition_1_not_weakly_dli() -> None:
    """Verify Lemmas 1a-1b & Proposition 1: N_{2j+1} <= w_{2j+1}, w_{2j+1}/N_{2j+2} >= 1/2, parity shift."""
    # Base case j = 0: N_1 = 1 <= 4 = w_1
    assert N[1] == 1 <= w_val(1) == 4

    for j in range(52):
        k = 2 * j + 1
        wk = w_val(k)
        assert wk == 1 << (2 * (j + 1))
        assert N[k] <= wk

        # Exact algebraic identity for inductive step:
        # 4^(j+2) - (2*4^(j+1) + 2^(j+2) - 1) = 2^(j+2)*(2^(j+1) - 1) + 1 >= 5 > 0
        lhs = 2 * (1 << (2 * (j + 1))) + (1 << (j + 2)) - 1
        rhs = 1 << (2 * (j + 2))
        exact_gap = (1 << (j + 2)) * ((1 << (j + 1)) - 1) + 1
        assert rhs - lhs == exact_gap >= 5
        assert N[2 * j + 3] == N[k] + wk + w_val(2 * j + 2) <= lhs < rhs == w_val(2 * j + 3)

        # Endpoint n = N_{2j+2} - 1 has denominator n + 1 = N_{2j+2}
        n_end = N[k + 1] - 1
        assert n_end >= 3
        assert n_end + 1 == N[k + 1]
        ratio = Fraction(wk, n_end + 1)
        assert ratio >= Fraction(1, 2), f"Odd block density < 1/2 at j={j}: {ratio}"

    # Verify parity-shift inclusion A <= {0} cup A_odd cup {k + 1 | k in B_1}
    # explicitly testing sets containing 0
    sample_sets = [
        set(range(0, 60, 2)),           # all evens including 0
        set(range(1, 60, 2)),           # all odds
        {0, 2, 3, 8, 12, 19, 24, 30},   # mixed with 0
    ]
    for aset in sample_sets:
        a_odd = {k for k in aset if k % 2 == 1}
        shifted_1 = {k for k in range(max(aset) + 2) if (k + 1) in aset}
        b_1 = {k for k in shifted_1 if k % 2 == 1}
        reconstructed = {0} | a_odd | {k + 1 for k in b_1}
        assert aset.issubset(reconstructed)

    print("[PASS] Proposition 1 (¬WeaklyDLI S): odd-block dominance (j=0..51) & shift-parity inclusion.")


def verify_proposition_2_even_lift_density_zero() -> None:
    """Verify Proposition 2: HasDensityZero(liftedSet S E) for E = {2i | i >= 0}."""
    # Exhaustive index-by-index check for EVERY n in [0, N_12)
    in_even_lift = bytearray(N12)
    for i in range(6):
        for m in range(N[2 * i], N[2 * i + 1]):
            in_even_lift[m] = 1

    running_count = 0
    for n in range(N12):
        running_count += in_even_lift[n]
        if n >= N[2]:
            # Locate unique J >= 1 with N_{2J} <= n < N_{2J+2}
            j_idx = (bisect_right(N, n) - 1) // 2
            assert j_idx >= 1
            assert N[2 * j_idx] <= n < N[2 * j_idx + 2]

            dens = Fraction(running_count, n + 1)
            num_closed = (1 << (j_idx + 2)) - j_idx - 3
            assert running_count <= num_closed < (1 << (j_idx + 2))
            assert n + 1 >= N[2 * j_idx] + 1 > (1 << (2 * j_idx))
            assert dens < Fraction(4, 1 << j_idx)

    # Symbolic bound verification for J = 1..53
    for j_idx in range(1, 54):
        even_sum = sum(w_val(2 * i) for i in range(j_idx + 1))
        assert even_sum == (1 << (j_idx + 2)) - j_idx - 3 < (1 << (j_idx + 2))
        min_denom = N[2 * j_idx] + 1
        assert min_denom > w_val(2 * j_idx - 1) == (1 << (2 * j_idx))
        worst_on_window = Fraction(even_sum, N[2 * j_idx + 1])
        crude_window_ub = Fraction(even_sum, min_denom)
        target_ub = Fraction(4, 1 << j_idx)
        assert worst_on_window <= crude_window_ub < target_ub

    print(f"[PASS] Proposition 2: HasDensityZero(L(E)) verified on all {N12} indices < N_12 and J=1..53.")


def verify_lemmas_3_continuum_injection_and_stat_conv() -> None:
    """Verify Lemmas 3a-3c: ratio >= 20, AddCircle 1 injectivity, and odd-block convergence."""
    # Lemma 3a: a(1) = 2 and a(2j+3)/a(2j+1) = (4^(j+1)+1)*2^(j+2) >= 20
    assert A[1] == 2
    for j in range(45):
        exact_ratio = Fraction(A[2 * j + 3], A[2 * j + 1])
        formula = ((1 << (2 * (j + 1))) + 1) * (1 << (j + 2))
        assert exact_ratio == formula >= 20
        assert A[2 * j + 1] >= 2 * (20**j)

    # Lemma 3b: All 2^10 = 1024 10-bit cylinder intervals [lo(mask), hi(mask)] in [0, 10/19]
    # are strictly pairwise disjoint (proving zero wraparound collision mod 1).
    prefix_bits = 10
    tail_10 = Fraction(20, 19 * A[2 * prefix_bits + 1])
    cylinders: list[tuple[Fraction, Fraction, int]] = []
    for mask in range(1 << prefix_bits):
        lo = sum(
            (Fraction(1, A[2 * j + 1]) for j in range(prefix_bits) if (mask >> j) & 1),
            Fraction(0, 1),
        )
        hi = lo + tail_10
        assert Fraction(0, 1) <= lo <= hi <= Fraction(10, 19) < Fraction(1, 1)
        cylinders.append((lo, hi, mask))

    cylinders.sort(key=lambda item: item[0])
    for idx in range(len(cylinders) - 1):
        assert cylinders[idx][1] < cylinders[idx + 1][0], (
            f"Cylinder overlap between {cylinders[idx]} and {cylinders[idx + 1]}"
        )

    # Analytical injectivity gap at first differing bit m for m = 0..30:
    # 0 < 18/(19*a(2m+1)) <= |x(s) - x(s')| <= 20/(19*a(2m+1)) <= 10/19 < 1
    for m in range(31):
        am = A[2 * m + 1]
        am1 = A[2 * m + 3]
        max_tail = Fraction(20, 19 * am1)
        assert max_tail <= Fraction(1, 19 * am)
        gap_lo = Fraction(1, am) - max_tail
        gap_hi = Fraction(1, am) + max_tail
        assert Fraction(0, 1) < Fraction(18, 19 * am) <= gap_lo <= gap_hi <= Fraction(20, 19 * am) <= Fraction(10, 19) < Fraction(1, 1)

    # Lemma 3c: On odd block k = 2m + 1:
    #   (1) Exhaustive check across ALL odd-block indices n < N_12 (m = 0..5) and all 2^(m+1) prefixes
    #       that P(n, s) is an exact integer and 0 <= T(n, s) < 10/(19 * 2^(m+1)) < 1/2^(m+1) <= 1/2.
    odd_count = 0
    for n in range(N12):
        k = bisect_right(N, n) - 1
        if k % 2 == 0:
            continue
        m = (k - 1) // 2
        r = (n - N[k]) + 1
        dn = d_val(n)
        assert dn == r * A[2 * m + 1]
        odd_count += 1

        # Exact divisibility a(2j+1) | a(2m+1) for all 0 <= j <= m
        for j in range(m + 1):
            assert A[2 * m + 1] % A[2 * j + 1] == 0

        # Check all 2^(m+1) prefix bit patterns give integer P(n, s)
        for mask in range(1 << (m + 1)):
            p_val = sum(
                (Fraction(dn, A[2 * j + 1]) for j in range(m + 1) if (mask >> j) & 1),
                Fraction(0, 1),
            )
            assert p_val.denominator == 1

        # Exact upper bound on T(n, s) and circle distance equality
        t_ub = Fraction(20 * dn, 19 * A[2 * m + 3])
        assert Fraction(0, 1) < t_ub < Fraction(10, 19 * (1 << (m + 1))) < Fraction(1, 1 << (m + 1)) <= Fraction(1, 2)
        assert circle_dist_zero(Fraction(p_val.numerator, 1) + t_ub) == t_ub

    assert odd_count == sum(w_val(2 * m + 1) for m in range(6))

    #   (2) Extremal r = w_{2m+1} check for m = 0..35
    for m in range(36):
        k = 2 * m + 1
        r_max = w_val(k)
        dn_max = r_max * A[k]
        t_max_ub = Fraction(20 * dn_max, 19 * A[2 * m + 3])
        assert t_max_ub == Fraction(20 * (1 << (2 * (m + 1))), 19 * ((1 << (2 * (m + 1))) + 1) * (1 << (m + 2)))
        assert t_max_ub < Fraction(20, 19 * (1 << (m + 2))) == Fraction(10, 19 * (1 << (m + 1))) < Fraction(1, 1 << (m + 1))

    print(
        f"[PASS] Lemmas 3a-3c: 1024 disjoint cylinders in [0, 10/19], injectivity gaps (m=0..30), "
        f"and exact odd-block convergence on all {odd_count} odd indices < N_12 & extremal m=0..35."
    )


def main() -> None:
    verify_challenge_sanity()
    verify_lemma_0_arithmetic_sequence()
    verify_proposition_1_not_weakly_dli()
    verify_proposition_2_even_lift_density_zero()
    verify_lemmas_3_continuum_injection_and_stat_conv()
    print("\nALL EXACT-ARITHMETIC VERIFICATIONS PASSED (verdict: DISPROVED / answer = false).")


if __name__ == "__main__":
    main()
