import Mathlib

/-!
# The layer identity (Lemma 3)

For a prime `p`, a power `P = p ^ a` and a positive multiple `K` of `P`, every polynomial `F` over
`ZMod p` of total degree less than `P` satisfies, for every pool `U` of exactly `K + P - 1`
variables and every point `c` vanishing on `U`,

  `∑_{S ⊆ U, |S| = K} F(c + 1_S) = F(c)`.

* `choose_modEq_pow`: Lucas' theorem for the modulus `p ^ a`.
* `layer_coeff`: `C(K + P - 1 - j, K - j) ≡ [j = 0] (mod p)` for `j < P`.
* `layer_coeff_at_P`: the cutoff is sharp, the coefficient at `j = P` is `1`.
* `card_superset`: the number of `K`-subsets of `U` containing `T`.
* `layer_identity`: the identity above.
* `layer_constant`: if `F(c + 1_S) = b` for every `K`-subset `S` of `U`, then `F(c) = b`.
-/

namespace LwppOracle

open Finset MvPolynomial

/-- Lucas' theorem for a prime power modulus:
`C(n, k) ≡ C(n mod p^a, k mod p^a) * C(n / p^a, k / p^a) (mod p)`. -/
theorem choose_modEq_pow (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    ∀ n k : ℕ, n.choose k ≡ (n % p ^ a).choose (k % p ^ a) * (n / p ^ a).choose (k / p ^ a)
      [MOD p] := by
  induction a with
  | zero => intro n k; simp [Nat.ModEq, Nat.mod_one, Nat.div_one]
  | succ a ih =>
    intro n k
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    have h2 := ih (n / p) (k / p)
    have h3 := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n % p ^ (a + 1)) (k := k % p ^ (a + 1)) (p := p)
    have hdvd : p ∣ p ^ (a + 1) := dvd_pow_self p (Nat.succ_ne_zero a)
    have e1 : n % p ^ (a + 1) % p = n % p := Nat.mod_mod_of_dvd n hdvd
    have e2 : k % p ^ (a + 1) % p = k % p := Nat.mod_mod_of_dvd k hdvd
    have e3 : n % p ^ (a + 1) / p = n / p % p ^ a := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have e4 : k % p ^ (a + 1) / p = k / p % p ^ a := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have e5 : n / p ^ (a + 1) = n / p / p ^ a := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have e6 : k / p ^ (a + 1) = k / p / p ^ a := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e1, e2, e3, e4] at h3
    rw [e5, e6]
    calc n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p] := h1
      _ ≡ (n % p).choose (k % p) * ((n / p % p ^ a).choose (k / p % p ^ a) *
            (n / p / p ^ a).choose (k / p / p ^ a)) [MOD p] := Nat.ModEq.mul_left _ h2
      _ = ((n % p).choose (k % p) * (n / p % p ^ a).choose (k / p % p ^ a)) *
            (n / p / p ^ a).choose (k / p / p ^ a) := by ring
      _ ≡ (n % p ^ (a + 1)).choose (k % p ^ (a + 1)) *
            (n / p / p ^ a).choose (k / p / p ^ a) [MOD p] := Nat.ModEq.mul_right _ h3.symm

/-- The multiplicity of a monomial on `j` pool variables in the layer sum:
`C(K + P - 1 - j, K - j) ≡ [j = 0] (mod p)` for `P = p ^ a`, `P ∣ K`, `0 < K` and `j < P`. -/
theorem layer_coeff (p : ℕ) [hp : Fact p.Prime] (a K j : ℕ) (hK : p ^ a ∣ K) (hKpos : 0 < K)
    (hj : j < p ^ a) :
    (((K + p ^ a - 1 - j).choose (K - j) : ℕ) : ZMod p) = if j = 0 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hK
  set P := p ^ a with hP
  have hPpos : 0 < P := pow_pos hp.out.pos a
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at hKpos
    · exact h
  have key := choose_modEq_pow p a (P * m + P - 1 - j) (P * m - j)
  rw [← hP] at key
  by_cases hj0 : j = 0
  · subst hj0
    have en : P * m + P - 1 - 0 = (P - 1) + P * m := by omega
    have ek : P * m - 0 = 0 + P * m := by omega
    rw [en, ek, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hPpos, Nat.add_mul_div_left _ _ hPpos,
      Nat.mod_eq_of_lt (by omega : P - 1 < P), Nat.zero_mod, Nat.zero_div,
      Nat.div_eq_of_lt (by omega : P - 1 < P)] at key
    simp only [Nat.choose_zero_right, zero_add, Nat.choose_self, mul_one] at key
    rw [en, ek, zero_add, (ZMod.natCast_eq_natCast_iff _ _ _).mpr key]
    simp
  · have en : P * m + P - 1 - j = (P - 1 - j) + P * m := by omega
    have ek : P * m - j = (P - j) + P * (m - 1) := by
      have : P * m = P * (m - 1) + P := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [en, ek, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : P - 1 - j < P), Nat.mod_eq_of_lt (by omega : P - j < P),
      Nat.choose_eq_zero_of_lt (by omega : P - 1 - j < P - j), zero_mul] at key
    rw [en, ek, (ZMod.natCast_eq_natCast_iff _ _ _).mpr key]
    simp [hj0]

/-- The cutoff in `layer_coeff` is sharp: at `j = P` the multiplicity is `1` modulo `p`. -/
theorem layer_coeff_at_P (p : ℕ) [hp : Fact p.Prime] (a K : ℕ) (hK : p ^ a ∣ K)
    (hKpos : 0 < K) :
    (((K + p ^ a - 1 - p ^ a).choose (K - p ^ a) : ℕ) : ZMod p) = 1 := by
  obtain ⟨m, rfl⟩ := hK
  set P := p ^ a with hP
  have hPpos : 0 < P := pow_pos hp.out.pos a
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at hKpos
    · exact h
  have key := choose_modEq_pow p a (P * m + P - 1 - P) (P * m - P)
  rw [← hP] at key
  have hPm : P * m = P * (m - 1) + P := by
    rw [← Nat.mul_succ]; congr 1; omega
  have en : P * m + P - 1 - P = (P - 1) + P * (m - 1) := by omega
  have ek : P * m - P = 0 + P * (m - 1) := by omega
  rw [en, ek, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hPpos, Nat.add_mul_div_left _ _ hPpos,
    Nat.mod_eq_of_lt (by omega : P - 1 < P), Nat.zero_mod, Nat.zero_div,
    Nat.div_eq_of_lt (by omega : P - 1 < P)] at key
  simp only [Nat.choose_zero_right, zero_add, Nat.choose_self, mul_one] at key
  rw [en, ek, zero_add, (ZMod.natCast_eq_natCast_iff _ _ _).mpr key]
  simp

/-- The number of `K`-subsets of `U` that contain a given `T ⊆ U` with `|T| ≤ K`. -/
theorem card_superset {σ : Type*} [DecidableEq σ] (U T : Finset σ) (hTU : T ⊆ U) (K : ℕ)
    (hTK : T.card ≤ K) :
    ((U.powersetCard K).filter (fun S => T ⊆ S)).card = (U.card - T.card).choose (K - T.card) := by
  rw [← card_sdiff_of_subset hTU, ← card_powersetCard]
  refine card_nbij' (fun S => S \ T) (fun R => R ∪ T) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    rw [mem_coe, mem_powersetCard]
    obtain ⟨⟨hSU, hSK⟩, hTS⟩ := hS
    refine ⟨?_, ?_⟩
    · exact sdiff_subset_sdiff hSU (le_refl T)
    · rw [card_sdiff_of_subset hTS, hSK]
  · intro R hR
    rw [mem_coe, mem_powersetCard] at hR
    rw [mem_coe, mem_filter, mem_powersetCard]
    obtain ⟨hRU, hRK⟩ := hR
    have hdisj : Disjoint R T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      have := hRU hx
      rw [mem_sdiff] at this
      exact this.2 hxT
    refine ⟨⟨?_, ?_⟩, subset_union_right⟩
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact (mem_sdiff.mp (hRU h)).1
      · exact hTU h
    · rw [card_union_of_disjoint hdisj, hRK]; omega
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    exact sdiff_union_of_subset hS.2
  · intro R hR
    rw [mem_coe, mem_powersetCard] at hR
    have hdisj : Disjoint R T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      have := hR.1 hx
      rw [mem_sdiff] at this
      exact this.2 hxT
    exact union_sdiff_cancel_right hdisj

/-- The point `c + 1_S`. -/
def shift {σ : Type*} {R : Type*} [AddCommMonoid R] [One R] [DecidableEq σ] (c : σ → R)
    (S : Finset σ) : σ → R :=
  fun i => c i + if i ∈ S then 1 else 0

/-- The layer identity for a single monomial. -/
theorem monomial_layer {σ : Type*} [DecidableEq σ] (p : ℕ) [hp : Fact p.Prime] (a K : ℕ)
    (hK : p ^ a ∣ K) (hKpos : 0 < K) (m : σ →₀ ℕ) (hm : m.support.card < p ^ a)
    (U : Finset σ) (hU : U.card = K + p ^ a - 1) (c : σ → ZMod p) (hc : ∀ i ∈ U, c i = 0) :
    ∑ S ∈ U.powersetCard K, ∏ i ∈ m.support, (shift c S i) ^ (m i)
      = ∏ i ∈ m.support, (c i) ^ (m i) := by
  classical
  set T := m.support.filter (fun i => i ∈ U) with hT
  set κ := ∏ i ∈ m.support.filter (fun i => i ∉ U), (c i) ^ (m i) with hκ
  have hTU : T ⊆ U := fun x hx => (mem_filter.mp hx).2
  have hTcard : T.card < p ^ a := lt_of_le_of_lt (card_filter_le _ _) hm
  have hPK : p ^ a ≤ K := Nat.le_of_dvd hKpos hK
  -- the summand for a fixed `S`
  have hsum : ∀ S ∈ U.powersetCard K,
      ∏ i ∈ m.support, (shift c S i) ^ (m i) = κ * (if T ⊆ S then 1 else 0) := by
    intro S hS
    have hSU : S ⊆ U := (mem_powersetCard.mp hS).1
    rw [← prod_filter_mul_prod_filter_not m.support (fun i => i ∈ U), mul_comm]
    congr 1
    · apply prod_congr rfl
      intro i hi
      have hiU : i ∉ U := (mem_filter.mp hi).2
      have hiS : i ∉ S := fun h => hiU (hSU h)
      simp [shift, hiS]
    · calc ∏ x ∈ m.support.filter (fun i => i ∈ U), shift c S x ^ m x
            = ∏ x ∈ T, (if x ∈ S then (1 : ZMod p) else 0) := by
              apply prod_congr rfl
              intro i hi
              obtain ⟨hism, hiU⟩ := mem_filter.mp hi
              have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hism
              simp only [shift, hc i hiU, zero_add]
              split_ifs <;> simp [hmi]
          _ = if T ⊆ S then 1 else 0 := by
              rw [prod_boole]
              exact if_congr (by simp [subset_iff]) rfl rfl
  rw [sum_congr rfl hsum, ← mul_sum, sum_boole, card_superset U T hTU K (by omega), hU]
  -- the right-hand side
  have hrhs : ∏ i ∈ m.support, (c i) ^ (m i) = κ * (if T = ∅ then 1 else 0) := by
    rw [← prod_filter_mul_prod_filter_not m.support (fun i => i ∈ U), mul_comm]
    congr 1
    split_ifs with hT0
    · rw [← hT, hT0, prod_empty]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hT0
      obtain ⟨hism, hiU⟩ := mem_filter.mp hi
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hism
      apply prod_eq_zero hi
      rw [hc i hiU]
      exact zero_pow hmi
  rw [hrhs]
  congr 1
  have e : K + p ^ a - 1 - T.card = K + p ^ a - 1 - T.card := rfl
  rw [layer_coeff p a K T.card hK hKpos hTcard]
  simp [card_eq_zero]

/-- The number of variables of a monomial is at most its degree. -/
theorem card_support_le_degree {σ : Type*} (m : σ →₀ ℕ) :
    m.support.card ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum, card_eq_sum_ones]
  apply sum_le_sum
  intro i hi
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- **Layer identity.** -/
theorem layer_identity {σ : Type*} [DecidableEq σ] (p : ℕ) [hp : Fact p.Prime] (a K : ℕ)
    (hK : p ^ a ∣ K) (hKpos : 0 < K) (F : MvPolynomial σ (ZMod p))
    (hF : F.totalDegree < p ^ a) (U : Finset σ) (hU : U.card = K + p ^ a - 1)
    (c : σ → ZMod p) (hc : ∀ i ∈ U, c i = 0) :
    ∑ S ∈ U.powersetCard K, eval (shift c S) F = eval c F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, eval_monomial, Finsupp.prod]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [← mul_sum]
  congr 1
  apply monomial_layer p a K hK hKpos m _ U hU c hc
  exact lt_of_le_of_lt (le_trans (card_support_le_degree m) (le_totalDegree hm)) hF

/-- **Elimination step.** If `F(c + 1_S) = b` for every `K`-subset `S` of the pool, then
`F(c) = b`. -/
theorem layer_constant {σ : Type*} [DecidableEq σ] (p : ℕ) [hp : Fact p.Prime] (a K : ℕ)
    (hK : p ^ a ∣ K) (hKpos : 0 < K) (F : MvPolynomial σ (ZMod p))
    (hF : F.totalDegree < p ^ a) (U : Finset σ) (hU : U.card = K + p ^ a - 1)
    (c : σ → ZMod p) (hc : ∀ i ∈ U, c i = 0) (b : ZMod p)
    (hb : ∀ S ∈ U.powersetCard K, eval (shift c S) F = b) :
    eval c F = b := by
  rw [← layer_identity p a K hK hKpos F hF U hU c hc, sum_congr rfl hb, sum_const,
    card_powersetCard, hU, nsmul_eq_mul]
  have := layer_coeff p a K 0 hK hKpos (pow_pos hp.out.pos a)
  simp only [Nat.sub_zero] at this
  rw [this]
  simp

end LwppOracle

#print axioms LwppOracle.layer_identity
#print axioms LwppOracle.layer_constant
#print axioms LwppOracle.layer_coeff_at_P
