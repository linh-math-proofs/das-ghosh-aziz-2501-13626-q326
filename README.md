# A Counterexample to Problem 3.26 on Statistically Characterized Subgroups

**Author:** Linh V. H. Le · [1-Page Proof Overview](proof-overview.pdf) · [Full Note](NOTE.pdf)

We answer Problem 3.26 of Das, Ghosh, and Aziz (*J. Lond. Math. Soc.* **112**(6), 2025, e70365; `arXiv:2501.13626`) in the negative by constructing an explicit arithmetic sequence $(a_k)$ with alternating ratios $q_{2j+1} = 2^{j+1}$ and $q_{2j+2} = 4^{j+1} + 1$ that is not weakly density-lifting invariant yet has $|t^s_{(d_n)}(\mathbb{T})| = \mathfrak{c}$. The disproof is machine-checked in Lean 4 using only standard axioms.

Verify locally (`leanprover/lean4:v4.35.0`): `lake exe cache get && lake build`
