# A recursive oracle relative to which LPWPP is properly contained in LWPP = ZPP = EXP

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `LwppOracle`. Finite checks: `Check.py` (standard library only,
about a second; not part of any proof).

## Results

All results are relativized; no unrelativized separation is claimed.

There is a recursive oracle `A` and a tally language `L ∈ EXP^A` such that:

- **Theorem 1(a).** Every `B ∈ EXP^A` has a polynomial-time oracle test whose number of accepting
  random strings of length `r(ℓ)` is `0` on non-members and the prime power `q(ℓ)^t(ℓ) ≥ 2^(r(ℓ)-1)`
  on members, with `r, q, t` computed from the length without the oracle. Hence
  `EXP^A = ZPP^A = LWPP^+,A = LWPP^A = WPP^A`.
- **Theorem 1(b).** For every `f ∈ GapP^A` and every prime `p` there are infinitely many `n`
  (with `p_n = p`) where `[f(0^n) ≢ 0 mod p] ≠ [0^n ∈ L]`.
- **Corollary 1.** `L ∉ Mod_{p^h}P^A`; no GapP function is eventually `0` off `L` and nonzero with
  prime factors in a fixed finite set on `L`; `L ∉ LPWPP^A`, so `LPWPP^A ⊊ LWPP^A`.
- **Theorem 2.** For `m ≥ 2`, `Mod_mP^A = EXP^A` iff `m` is not a prime power.
- **Theorem 3.** For every oracle, `LPWPP = ⋃_b G_b` (`G_b`: gaps `0` or `b^u(n)`). Relative to `A`,
  `P ⊊ G_b ⊊ EXP`, and `G_b ⊆ G_c` iff every prime factor of `b` divides `c`.
- **Theorem 4.** For every oracle, exact quantum circuits over any finite gate set (arbitrary complex
  entries) decide only languages in some `G_C ⊆ LPWPP`. Relative to `A`, exact circuits with
  length-dependent gates whose entries lie in `Q(√2, √(Rp), √((4p-R)p))` decide all of `EXP`; so
  the oracle version of de Beaudrap's class UnitaryP_ℂ is not contained in LPWPP (Section 2.3 of the
  paper states the canonical exact representation used: independent squarefree radicands).

The diagonalization rests on the layer identity: over `F_p`, for `F` of total degree less than
`P = p^a`, `P | K`, and a pool `U` of `K + P - 1` variables on which `c` vanishes,
`∑_{S ⊆ U, |S| = K} F(c + 1_S) = F(c)`; applied backwards along the adaptive installation tree.

## Lean formalization

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Lemma 3 | Lucas for `p^a`; multiplicities `C(K+P-1-j, K-j) ≡ [j = 0]` for `j < P`, and `≡ 1` at `j = P`; the layer identity and its constant form. | `choose_modEq_pow`, `layer_coeff`, `layer_coeff_at_P`, `card_superset`, `monomial_layer`, `layer_identity`, `layer_constant` | `Layer.lean` |
| Lemma 4 | Backward elimination on adaptive trees (inductive `Tree`, admissibility `WF`, leaf predicate `AllLeaves`); the forced disagreement for the Fermat decision `G^(p-1)`. | `eliminate`, `fermat_decision`, `forced_disagreement` | `Elimination.lean` |
| Lemma 1 | The calendar: interval primes, every prime recurs, `p_s ≤ s + 2`. | `intervalPrime_prime`, `intervalPrime_eq`, `exists_interval`, `calPrime_prime`, `calPrime_eq`, `calPrime_le` | `Parameters.lean` |
| Lemma 2 | Pool parameters: `K` a power of `p`, `P ∣ K`, `M` a power of 2, `K < M ≤ 2K`, `K + 2P ≤ M`, `K ≤ p³P`. | `poolP_gt`, `poolP_le`, `poolK_pow`, `poolM_pow`, `poolP_dvd_poolK`, `poolK_lt_poolM`, `poolM_le_two_mul`, `pool_slack`, `poolK_le` | `Parameters.lean` |
| Lemma 5(a), Lemma 7 | The arithmetic only: `3·contacts + 4 = 4^(s+1)`, `contacts < P_s`, the free-set bound; `d < P_s` on the window. | `three_mul_contacts`, `contacts_lt_poolP`, `free_pool`, `degree_lt_poolP` | `Parameters.lean` |
| Lemma 8, Theorem 2 | `C(c, p^i) ≡ i`-th digit; `1 - ∏(1 - C(c,p^i)^(p-1)) ≡ [p^h ∤ c]`; a prime power is not divisible by `m` with two prime factors. | `choose_prime_pow_digit`, `prime_pow_dvd_iff_digits`, `prime_power_decision`, `not_dvd_prime_pow` | `Counting.lean` |
| Corollary 1, Theorem 3 | Residues of supported targets; base changes; `b ∣ c^b` when `supp b ⊆ supp c`. | `residue_ne_zero_of_support`, `power_target_ne_zero`, `pow_base_change`, `pow_base_change'`, `dvd_pow_of_support` | `Counting.lean` |
| Theorem 4(b), Lemma 10 | Mean-sign amplitude `1 - k/K`; the rotation amplitudes of the exact `p`-digit preparation. | `mean_sign`, `mean_sign_endpoints`, `digit_rotation` | `Counting.lean` |

All listed theorems use only `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`,
no added axiom and no `native_decide`.

Not formalized: oracle machines and the complexity classes; the construction of `A` (Lemma 5(b),
Lemma 6, the reduction from legal leaves to admissible trees in Lemma 7); Lemma 9 and Theorem 4(a);
the quantum circuits beyond their amplitude arithmetic; computability claims and the bounds
`r_s, t_s = O(s)` of Lemma 2; the claim of Lemma 5(a) that at most `contacts(s)` addresses of
level `s` are locked before the level is installed; the eventual inequalities for polynomial clocks. These proofs are given in full in the paper.

## Building

```
lake build
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
