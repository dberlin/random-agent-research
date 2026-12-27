import Mathlib
import OutputGate.Headline

/-!
# Accepting sets for squarefree moduli: boxes under the Chinese remainder isomorphism

For squarefree `m`, a *box* is a set of the form
`{r : ZMod m | ∀ prime q ∣ m, (r mod q) ∈ B q}` for arbitrary sets `B q ⊆ ZMod q`.

`box_poly`: the complement of every box is the nonzero set of a polynomial over `ZMod m` whose
degree is at most `q - 1` for the largest prime `q ∣ m`; in particular the degree is below `m`.
So `headline_outSet` applies to output gates accepting a box or the complement of a box
(`headline_box`), and in particular to an output gate that tests whether the top residue modulo
a divisor `m'` of `m` differs from a value `a` (`headline_mod_divisor`).
-/

namespace DepthThree

open Finset Polynomial

/-- For squarefree `m`, an element of `ZMod m` is zero iff it is zero modulo every prime divisor
of `m`. -/
theorem zmod_eq_zero_iff_of_squarefree {m : ℕ} (hm : Squarefree m) (x : ZMod m) :
    x = 0 ↔ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast x : ZMod q) = 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have : NeZero m := ⟨hm0⟩
  constructor
  · rintro rfl q hq hqm
    have : NeZero q := ⟨hq.ne_zero⟩
    simp
  · intro h
    have hdvd : ∀ q ∈ m.primeFactors, q ∣ x.val := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.dvd_of_mem_primeFactors hq
      have h1 := h q hqp hqm
      rw [← ZMod.natCast_val] at h1
      exact (ZMod.natCast_eq_zero_iff _ _).1 h1
    have h2 : ∏ q ∈ m.primeFactors, q ∣ x.val :=
      Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hdvd
    rw [Nat.prod_primeFactors_of_squarefree hm] at h2
    have h3 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt x)
    exact (ZMod.val_eq_zero x).1 h3

/-- The polynomial over `ZMod m` that, modulo the prime `q`, is the indicator of
`(r mod q) ∉ B`. -/
noncomputable def boxFactor (m q : ℕ) (B : Set (ZMod q)) : (ZMod m)[X] := by
  classical
  exact ∑ a ∈ (range q).filter (fun a : ℕ => ((a : ZMod q)) ∉ B),
    (1 - (X - C ((a : ℕ) : ZMod m)) ^ (q - 1))

theorem boxFactor_natDegree_le (m q : ℕ) (B : Set (ZMod q)) :
    (boxFactor m q B).natDegree ≤ q - 1 := by
  classical
  unfold boxFactor
  refine natDegree_sum_le_of_forall_le _ _ (fun a _ => ?_)
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_pow_le.trans ?_
  have h1 : (X - C ((a : ℕ) : ZMod m)).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
  calc (q - 1) * (X - C ((a : ℕ) : ZMod m)).natDegree ≤ (q - 1) * 1 := Nat.mul_le_mul_left _ h1
    _ = q - 1 := Nat.mul_one _

open Classical in
theorem boxFactor_eval {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) (B : Set (ZMod q)) (r : ZMod m) :
    ZMod.castHom hqm (ZMod q) ((boxFactor m q B).eval r) =
      if ZMod.castHom hqm (ZMod q) r ∈ B then 0 else 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  set φ := ZMod.castHom hqm (ZMod q) with hφ
  unfold boxFactor
  rw [eval_finsetSum, map_sum]
  have hterm : ∀ a : ℕ, φ ((1 - (X - C ((a : ℕ) : ZMod m)) ^ (q - 1)).eval r) =
      if φ r = (a : ZMod q) then 1 else 0 := by
    intro a
    simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
    simp only [map_sub, map_one, map_pow, map_natCast]
    by_cases h : φ r = (a : ZMod q)
    · rw [ite_eq_left h, h, sub_self, zero_pow (by have := hq.two_le; omega), sub_zero]
    · rw [ite_eq_right h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 h), sub_self]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  have hval : φ r = ((φ r).val : ZMod q) := (ZMod.natCast_zmod_val _).symm
  by_cases hB : φ r ∈ B
  · rw [ite_eq_left hB]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    rw [ite_eq_right]
    rintro h
    exact (Finset.mem_filter.1 ha).2 (h ▸ hB)
  · rw [ite_eq_right hB]
    rw [Finset.sum_eq_single_of_mem (φ r).val
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), by rw [← hval]; exact hB⟩)]
    · rw [ite_eq_left hval]
    · intro a ha hne
      rw [ite_eq_right]
      intro h
      apply hne
      have ha' := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt ha']

/-- The polynomial whose nonzero set is the complement of the box given by `B`. -/
noncomputable def boxPoly (m : ℕ) (B : ∀ q : ℕ, Set (ZMod q)) : (ZMod m)[X] :=
  ∑ q ∈ m.primeFactors, C (((m / q : ℕ)) : ZMod m) * boxFactor m q (B q)

theorem boxPoly_natDegree_le (m : ℕ) (B : ∀ q : ℕ, Set (ZMod q)) (D : ℕ)
    (hD : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ D + 1) : (boxPoly m B).natDegree ≤ D := by
  unfold boxPoly
  refine natDegree_sum_le_of_forall_le _ _ (fun q hq => ?_)
  refine (natDegree_C_mul_le _ _).trans ((boxFactor_natDegree_le m q (B q)).trans ?_)
  have := hD q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  omega

theorem boxPoly_eval {m : ℕ} (hm : Squarefree m) (B : ∀ q : ℕ, Set (ZMod q)) {q : ℕ}
    (hq : q.Prime) (hqm : q ∣ m) (r : ZMod m) :
    ZMod.castHom hqm (ZMod q) ((boxPoly m B).eval r) ≠ 0 ↔
      ZMod.castHom hqm (ZMod q) r ∉ B q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : m ≠ 0 := hm.ne_zero
  unfold boxPoly
  rw [eval_finsetSum, map_sum]
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqm, hm0⟩
  rw [Finset.sum_eq_single_of_mem q hqmem]
  · rw [eval_mul, eval_C, map_mul, map_natCast, boxFactor_eval hq hqm]
    have hunit : ((m / q : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have hmq : m = q * (m / q) := (Nat.mul_div_cancel' hqm).symm
      have hsq : q * q ∣ m := ⟨t, by rw [hmq, ht]; ring⟩
      exact hq.not_isUnit (hm q hsq)
    by_cases hB : ZMod.castHom hqm (ZMod q) r ∈ B q
    · rw [ite_eq_left hB, mul_zero]
      exact ⟨fun h => absurd rfl h, fun h => absurd hB h⟩
    · rw [ite_eq_right hB, mul_one]
      exact ⟨fun _ => hB, fun _ => hunit⟩
  · intro q' hq' hne
    have hq'p := Nat.prime_of_mem_primeFactors hq'
    have hq'm := Nat.dvd_of_mem_primeFactors hq'
    rw [eval_mul, eval_C, map_mul, map_natCast]
    have hz : ((m / q' : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have hmq : m = q' * (m / q') := (Nat.mul_div_cancel' hq'm).symm
      have h1 : q ∣ q' * (m / q') := hmq ▸ hqm
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hq'p).1 h2).symm hne
      · exact h2
    rw [hz, zero_mul]

/-- **Boxes.**  Let `m` be squarefree and let `B q ⊆ ZMod q` be arbitrary.  There is a polynomial
over `ZMod m`, of degree at most `D` whenever every prime divisor of `m` is at most `D + 1`,
whose nonzero set is exactly the complement of the box `{r | ∀ prime q ∣ m, (r mod q) ∈ B q}`. -/
theorem box_poly {m : ℕ} (hm : Squarefree m) (B : ∀ q : ℕ, Set (ZMod q)) :
    ∃ pol : (ZMod m)[X],
      (∀ D : ℕ, (∀ q : ℕ, q.Prime → q ∣ m → q ≤ D + 1) → pol.natDegree ≤ D) ∧
      ∀ r : ZMod m, pol.eval r ≠ 0 ↔
        ¬ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast r : ZMod q) ∈ B q := by
  refine ⟨boxPoly m B, boxPoly_natDegree_le m B, fun r => ?_⟩
  rw [Ne, zmod_eq_zero_iff_of_squarefree hm]
  refine not_congr (forall_congr' (fun q => forall_congr' (fun hq => forall_congr' (fun hqm => ?_))))
  have h := boxPoly_eval hm B hq hqm r
  rw [ZMod.castHom_apply, ZMod.castHom_apply] at h
  constructor
  · intro h0
    by_contra hB
    exact (h.2 hB) h0
  · intro hB
    by_contra h0
    exact (h.1 h0) hB

/-- The degree of the polynomial of `box_poly` is below `m` (for `m ≥ 1`), and at most `m - 1`. -/
theorem box_poly_lt {m : ℕ} (hm : Squarefree m) (B : ∀ q : ℕ, Set (ZMod q)) :
    ∃ pol : (ZMod m)[X], pol.natDegree ≤ m - 1 ∧
      ∀ r : ZMod m, pol.eval r ≠ 0 ↔
        ¬ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast r : ZMod q) ∈ B q := by
  obtain ⟨pol, hdeg, hpol⟩ := box_poly hm B
  refine ⟨pol, hdeg (m - 1) (fun q _ hqm => ?_), hpol⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hqm
  omega

/-- **Counting modulo a divisor.**  For squarefree `m`, a divisor `m'` of `m` and `a : ZMod m'`,
the set of `r : ZMod m` with `r mod m' ≠ a` is the nonzero set of a polynomial over `ZMod m` of
degree at most `D` whenever every prime divisor of `m` is at most `D + 1`. -/
theorem mod_divisor_poly {m m' : ℕ} (hm : Squarefree m) (hm' : m' ∣ m) (a : ZMod m') :
    ∃ pol : (ZMod m)[X],
      (∀ D : ℕ, (∀ q : ℕ, q.Prime → q ∣ m → q ≤ D + 1) → pol.natDegree ≤ D) ∧
      ∀ r : ZMod m, pol.eval r ≠ 0 ↔ (ZMod.cast r : ZMod m') ≠ a := by
  classical
  have hsq' : Squarefree m' := hm.squarefree_of_dvd hm'
  obtain ⟨pol, hdeg, hpol⟩ := box_poly hm
    (fun q => {t : ZMod q | m' ∣ m → q ∣ m' → t = (ZMod.cast a : ZMod q)})
  refine ⟨pol, hdeg, fun r => ?_⟩
  rw [hpol]
  refine not_congr ?_
  rw [← sub_eq_zero, zmod_eq_zero_iff_of_squarefree hsq']
  have key : ∀ q : ℕ, ∀ hqm' : q ∣ m',
      (ZMod.cast ((ZMod.cast r : ZMod m') - a) : ZMod q) =
        (ZMod.cast r : ZMod q) - (ZMod.cast a : ZMod q) := by
    intro q hqm'
    change ZMod.castHom hqm' (ZMod q) (ZMod.castHom hm' (ZMod m') r - a) =
      ZMod.castHom (hqm'.trans hm') (ZMod q) r - ZMod.castHom hqm' (ZMod q) a
    rw [map_sub]
    congr 1
    exact RingHom.congr_fun (Subsingleton.elim
      ((ZMod.castHom hqm' (ZMod q)).comp (ZMod.castHom hm' (ZMod m'))) _) r
  constructor
  · intro h q hq hqm'
    have h1 : (ZMod.cast r : ZMod q) = (ZMod.cast a : ZMod q) :=
      h q hq (hqm'.trans hm') hm' hqm'
    rw [key q hqm', h1, sub_self]
  · intro h q hq _ _ hqm'
    have h1 := h q hq hqm'
    rw [key q hqm', sub_eq_zero] at h1
    exact h1

/-! ### The wire bound for boxes -/

/-- **The wire bound for output gates accepting a box or the complement of a box.**  For a
squarefree modulus `m ≥ 2` and `d ≥ 1` there are `c > 0` and `n₀` such that the bound of
Theorem 2 holds for every circuit whose output gate accepts a set `A ⊆ ZMod m` that is a box
`{r | ∀ prime q ∣ m, (r mod q) ∈ B q}` or the complement of a box. -/
theorem headline_box (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ (A : Set (ZMod m)) [DecidablePred (· ∈ A)]
        (B : ∀ q : ℕ, Set (ZMod q)),
      ((∀ r, r ∈ A ↔ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast r : ZMod q) ∈ B q) ∨
        (∀ r, r ∉ A ↔ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast r : ZMod q) ∈ B q)) →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.outSet A w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_outSet m hm d hd (m - 1)
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn f hf A _ B hAB Γ hloc hΓ
  obtain ⟨pol, hdeg, hpol⟩ := box_poly_lt hsq B
  refine h n hn f hf A ⟨pol, hdeg, ?_⟩ Γ hloc hΓ
  rcases hAB with hAB | hAB
  · exact Or.inr (fun r => by rw [hpol, hAB])
  · refine Or.inl (fun r => ?_)
    rw [hpol, ← hAB, not_not]

/-- **The wire bound for an output gate counting modulo a divisor of `m`.**  For a squarefree
modulus `m ≥ 2`, a divisor `m'` of `m` and `d ≥ 1` there are `c > 0` and `n₀` such that the bound
of Theorem 2 holds for every circuit whose output is "the top residue modulo `m'` differs from
`a`", for any `a : ZMod m'`. -/
theorem headline_mod_divisor (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (m' : ℕ) (hm' : m' ∣ m)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ (a : ZMod m')
        (Γ : GCircuit m (Fin n → alternatingGroup (Fin 5))), Γ.Local d →
        (∀ w, decide ((ZMod.cast (Γ.topRes w) : ZMod m') ≠ a) = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_outSet m hm d hd (m - 1)
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn f hf a Γ hloc hΓ
  obtain ⟨pol, hdeg, hpol⟩ := mod_divisor_poly hsq hm' a
  have hdeg' : pol.natDegree ≤ m - 1 := hdeg (m - 1) (fun q _ hqm => by
    have := Nat.le_of_dvd (by omega) hqm
    omega)
  exact @h n hn f hf {r : ZMod m | (ZMod.cast r : ZMod m') ≠ a}
    (fun r => inferInstanceAs (Decidable ((ZMod.cast r : ZMod m') ≠ a)))
    ⟨pol, hdeg', Or.inl hpol⟩ Γ hloc (fun w => by rw [← hΓ]; rfl)

end DepthThree
