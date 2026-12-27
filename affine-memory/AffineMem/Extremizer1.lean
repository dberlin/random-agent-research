module

public import AffineMem.Grouping
public import AffineMem.Lower1

/-! # Entropy tools for finite laws

Push-forwards, the chain rule, "conditioning on more reduces entropy", additivity on
products, the equality case of Gibbs' inequality and of subadditivity, continuity.
Random variables are modelled concretely: a law is a function `Ω → ℝ`, the law of a
function of the outcome is `pushLaw`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section EntTools

variable {Ω Ω' A A' B : Type*} [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype A'] [Fintype B]

omit [Fintype A] in
open Classical in
/-- The push-forward as a sum with indicators. -/
theorem ent_pushLaw_apply (f : Ω → A) (P : Ω → ℝ) (a : A) :
    pushLaw f P a = ∑ ω, P ω * (if f ω = a then 1 else 0) := by
  unfold pushLaw
  rw [Finset.sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  split <;> simp

omit [Fintype A'] in
/-- Push-forwards compose. -/
theorem ent_pushLaw_comp (f : Ω → A) (g : A → A') (P : Ω → ℝ) :
    pushLaw g (pushLaw f P) = pushLaw (fun ω => g (f ω)) P := by
  classical
  funext c
  rw [ent_pushLaw_apply g, sum_pushLaw_mul, ent_pushLaw_apply]

omit [Fintype A] in
theorem ent_pushLaw_injective_apply {f : Ω → A} (hf : Function.Injective f) (P : Ω → ℝ)
    (ω : Ω) : pushLaw f P (f ω) = P ω := by
  classical
  rw [ent_pushLaw_apply, Finset.sum_eq_single ω]
  · simp
  · intro ω' _ h
    simp [hf.ne h]
  · simp

omit [Fintype A] in
theorem ent_pushLaw_notMem_range {f : Ω → A} (P : Ω → ℝ) {a : A} (ha : a ∉ Set.range f) :
    pushLaw f P a = 0 := by
  classical
  rw [ent_pushLaw_apply]
  refine Finset.sum_eq_zero fun ω _ => ?_
  have : f ω ≠ a := fun h => ha ⟨ω, h⟩
  simp [this]

/-- Entropy is invariant under injective maps. -/
theorem entropyBits_pushLaw_injective {f : Ω → A} (hf : Function.Injective f) (P : Ω → ℝ) :
    entropyBits (pushLaw f P) = entropyBits P := by
  unfold entropyBits
  congr 2
  symm
  refine Finset.sum_of_injOn f hf.injOn (by intro x _; simp) ?_ ?_
  · intro a _ ha
    rw [ent_pushLaw_notMem_range P (fun ⟨ω, h⟩ => ha ⟨ω, by simp, h⟩)]
    simp
  · intro ω _
    rw [ent_pushLaw_injective_apply hf]

/-- Entropy is invariant under relabelling. -/
theorem entropyBits_comp_equiv (e : A ≃ Ω) (P : Ω → ℝ) :
    entropyBits (fun a => P (e a)) = entropyBits P := by
  unfold entropyBits
  congr 2
  exact Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype A] in
theorem ent_pos_of_pushLaw_pos (f : Ω → A) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {a : A}
    (h : 0 < pushLaw f P a) : ∃ ω, f ω = a ∧ 0 < P ω := by
  obtain ⟨ω, h1, h2⟩ := exists_of_pushLaw_pos f h
  exact ⟨ω, h1, (hP ω).lt_of_ne h2.symm⟩

/-- Chain rule for a joint mass function on a product:
`H(A,B) = H(A) + ∑_a P(a) H(B | A = a)`. -/
theorem ent_chain_prod {J : A × B → ℝ} (hJ : ∀ p, 0 ≤ J p) :
    entropyBits J = entropyBits (fun a => ∑ b, J (a, b)) +
      ∑ a, (∑ b, J (a, b)) * entropyBits (fun b => J (a, b) / ∑ b', J (a, b')) := by
  have key : ∀ a, ∑ b, J (a, b) * Real.log (J (a, b)) =
      (∑ b, J (a, b)) * Real.log (∑ b, J (a, b)) +
        (∑ b, J (a, b)) * ∑ b, (J (a, b) / ∑ b', J (a, b')) *
          Real.log (J (a, b) / ∑ b', J (a, b')) := by
    intro a
    obtain ⟨m, hm⟩ : ∃ m, m = ∑ b, J (a, b) := ⟨_, rfl⟩
    rw [← hm]
    have hm0 : 0 ≤ m := hm ▸ sum_nonneg fun b _ => hJ (a, b)
    rcases hm0.eq_or_lt with h0 | hpos
    · have hz : ∀ b, J (a, b) = 0 := fun b =>
        (sum_eq_zero_iff_of_nonneg fun b _ => hJ (a, b)).1 (hm.symm.trans h0.symm) b (mem_univ b)
      simp [hz, ← h0]
    · rw [mul_sum]
      have : m * Real.log m = ∑ b, J (a, b) * Real.log m := by rw [← sum_mul, ← hm]
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rcases (hJ (a, b)).eq_or_lt with hz | hb
      · simp [← hz]
      · rw [Real.log_div hb.ne' hpos.ne']
        field_simp
        ring
  unfold entropyBits
  rw [Fintype.sum_prod_type]
  simp only [key]
  rw [sum_add_distrib, neg_add, add_div]
  congr 1
  rw [eq_comm, ← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun a _ => by ring

open Classical in
/-- The conditional law of `P` given `f = a`. -/
noncomputable def condOn (f : Ω → A) (P : Ω → ℝ) (a : A) (ω : Ω) : ℝ :=
  if f ω = a then P ω / pushLaw f P a else 0

omit [Fintype A] in
theorem condOn_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → A) (a : A) (ω : Ω) :
    0 ≤ condOn f P a ω := by
  unfold condOn
  split
  · exact div_nonneg (hP ω) (pushLaw_nonneg f hP a)
  · exact le_rfl

omit [Fintype A] in
theorem condOn_isLaw {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → A) {a : A}
    (ha : 0 < pushLaw f P a) : IsLaw (condOn f P a) := by
  classical
  refine ⟨condOn_nonneg hP f a, ?_⟩
  have : ∑ ω, condOn f P a ω =
      (∑ ω, P ω * (if f ω = a then 1 else 0)) / pushLaw f P a := by
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    unfold condOn
    split <;> simp
  rw [this, ← ent_pushLaw_apply, div_self ha.ne']

omit [Fintype A] in
theorem condOn_pos {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → A) {a : A} {ω : Ω}
    (h : 0 < condOn f P a ω) : f ω = a ∧ 0 < P ω := by
  unfold condOn at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    rcases (hP ω).eq_or_lt with h0 | h1
    · rw [← h0, zero_div] at h
      exact absurd h (lt_irrefl _)
    · exact h1
  · exact absurd h (lt_irrefl _)

omit [Fintype A] in
/-- The first marginal of the law of a pair. -/
theorem ent_sum_pushLaw_pair (f : Ω → A) (h : Ω → B) (P : Ω → ℝ) (a : A) :
    ∑ b, pushLaw (fun ω => (f ω, h ω)) P (a, b) = pushLaw f P a := by
  classical
  simp only [ent_pushLaw_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum]
  congr 1
  by_cases hf : f ω = a
  · simp [hf]
  · simp [hf]

omit [Fintype A] [Fintype B] in
theorem ent_pushLaw_condOn (f : Ω → A) (h : Ω → B) (P : Ω → ℝ) (a : A) :
    (fun b => pushLaw (fun ω => (f ω, h ω)) P (a, b) / pushLaw f P a) =
      pushLaw h (condOn f P a) := by
  classical
  funext b
  rw [ent_pushLaw_apply (fun ω => (f ω, h ω)), ent_pushLaw_apply h, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  unfold condOn
  by_cases hf : f ω = a <;> by_cases hh : h ω = b <;> simp [hf, hh]

/-- Chain rule: `H(f, h) = H(f) + ∑_a P(f = a) H(h | f = a)`. -/
theorem ent_chain {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → A) (h : Ω → B) :
    entropyBits (pushLaw (fun ω => (f ω, h ω)) P) = entropyBits (pushLaw f P) +
      ∑ a, pushLaw f P a * entropyBits (pushLaw h (condOn f P a)) := by
  rw [ent_chain_prod (fun p => pushLaw_nonneg _ hP p)]
  simp only [ent_sum_pushLaw_pair, ent_pushLaw_condOn]

/-- Conditioning on more reduces entropy: `H(h | f) ≤ H(h | g ∘ f)`. -/
theorem ent_data_processing {P : Ω → ℝ} (hP : IsLaw P) (f : Ω → A) (g : A → A') (h : Ω → B) :
    entropyBits (pushLaw (fun ω => (f ω, h ω)) P) - entropyBits (pushLaw f P) ≤
      entropyBits (pushLaw (fun ω => (g (f ω), h ω)) P) -
        entropyBits (pushLaw (fun ω => g (f ω)) P) := by
  classical
  have hJl : IsLaw (pushLaw (fun ω => (f ω, h ω)) P) := pushLaw_isLaw _ hP
  have hml : IsLaw (pushLaw f P) := pushLaw_isLaw _ hP
  have hJ'l : IsLaw (pushLaw (fun ω => (g (f ω), h ω)) P) := pushLaw_isLaw _ hP
  have hm'l : IsLaw (pushLaw (fun ω => g (f ω)) P) := pushLaw_isLaw _ hP
  set J := pushLaw (fun ω => (f ω, h ω)) P with hJ
  set m := pushLaw f P with hm
  set J' := pushLaw (fun ω => (g (f ω), h ω)) P with hJ'
  set m' := pushLaw (fun ω => g (f ω)) P with hm'
  have pos : ∀ p : A × B, 0 < J p → 0 < m p.1 ∧ 0 < J' (g p.1, p.2) ∧ 0 < m' (g p.1) := by
    intro p hp
    obtain ⟨ω, hω, hPω⟩ := ent_pos_of_pushLaw_pos _ hP.nonneg hp
    subst hω
    exact ⟨hPω.trans_le (le_pushLaw f hP.nonneg ω),
      hPω.trans_le (le_pushLaw (fun ω => (g (f ω), h ω)) hP.nonneg ω),
      hPω.trans_le (le_pushLaw (fun ω => g (f ω)) hP.nonneg ω)⟩
  have posm' : ∀ a, 0 < m a → 0 < m' (g a) := by
    intro a ha
    obtain ⟨ω, hω, hPω⟩ := ent_pos_of_pushLaw_pos _ hP.nonneg ha
    subst hω
    exact hPω.trans_le (le_pushLaw (fun ω => g (f ω)) hP.nonneg ω)
  obtain ⟨Q, hQ⟩ : ∃ Q : A × B → ℝ, ∀ p, Q p = m p.1 * J' (g p.1, p.2) / m' (g p.1) :=
    ⟨_, fun _ => rfl⟩
  have Qnonneg : ∀ p, 0 ≤ Q p := fun p => by
    rw [hQ]
    exact div_nonneg (mul_nonneg (hml.nonneg _) (hJ'l.nonneg _)) (hm'l.nonneg _)
  have Qsum : ∑ p, Q p = 1 := by
    rw [Fintype.sum_prod_type, ← hml.sum_one]
    refine sum_congr rfl fun a _ => ?_
    simp only [hQ]
    rw [← sum_div, ← mul_sum]
    have : ∑ b, J' (g a, b) = m' (g a) := ent_sum_pushLaw_pair (fun ω => g (f ω)) h P (g a)
    rw [this]
    rcases (hml.nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [mul_div_assoc, div_self (posm' a hpos).ne', mul_one]
  have hs : ∀ p, 0 < J p → 0 < Q p := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := pos p hp
    rw [hQ]
    exact div_pos (mul_pos h1 h2) h3
  have hkl := finiteKL_nonneg hJl.nonneg hJl.sum_one Qnonneg Qsum hs
  have hadd := finiteKL_add_entropy hJl.nonneg hs
  have hterm : ∀ p, J p * Real.log (Q p) = J p * Real.log (m p.1) +
      J p * Real.log (J' (g p.1, p.2)) - J p * Real.log (m' (g p.1)) := by
    intro p
    rcases (hJl.nonneg p).eq_or_lt with hz | hp
    · simp [← hz]
    · obtain ⟨h1, h2, h3⟩ := pos p hp
      rw [hQ, Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  have t1 : ∑ p, J p * Real.log (m p.1) = ∑ a, m a * Real.log (m a) :=
    (sum_pushLaw_mul (fun ω => (f ω, h ω)) P (fun p => Real.log (m p.1))).trans
      (sum_pushLaw_mul f P (fun a => Real.log (m a))).symm
  have t2 : ∑ p, J p * Real.log (J' (g p.1, p.2)) = ∑ q, J' q * Real.log (J' q) :=
    (sum_pushLaw_mul (fun ω => (f ω, h ω)) P (fun p => Real.log (J' (g p.1, p.2)))).trans
      (sum_pushLaw_mul (fun ω => (g (f ω), h ω)) P (fun q => Real.log (J' q))).symm
  have t3 : ∑ p, J p * Real.log (m' (g p.1)) = ∑ a', m' a' * Real.log (m' a') :=
    (sum_pushLaw_mul (fun ω => (f ω, h ω)) P (fun p => Real.log (m' (g p.1)))).trans
      (sum_pushLaw_mul (fun ω => g (f ω)) P (fun a' => Real.log (m' a'))).symm
  have hlog : ∑ p, J p * Real.log (Q p) = ∑ a, m a * Real.log (m a) +
      ∑ q, J' q * Real.log (J' q) - ∑ a', m' a' * Real.log (m' a') := by
    rw [sum_congr rfl fun p _ => hterm p, sum_sub_distrib, sum_add_distrib, t1, t2, t3]
  have e : -(∑ p, J p * Real.log (Q p)) / Real.log 2 =
      entropyBits m + entropyBits J' - entropyBits m' := by
    unfold entropyBits
    rw [hlog]
    ring
  rw [e] at hadd
  linarith

/-- Entropy is additive on product laws. -/
theorem entropyBits_prod {P : A → ℝ} {Q : B → ℝ} (sP : ∑ a, P a = 1) (sQ : ∑ b, Q b = 1) :
    entropyBits (fun p : A × B => P p.1 * Q p.2) = entropyBits P + entropyBits Q := by
  unfold entropyBits
  rw [← add_div, ← neg_add]
  congr 2
  rw [Fintype.sum_prod_type]
  have : ∀ a b, P a * Q b * Real.log (P a * Q b) =
      (P a * Real.log (P a)) * Q b + P a * (Q b * Real.log (Q b)) := by
    intro a b
    by_cases ha : P a = 0
    · simp [ha]
    by_cases hb : Q b = 0
    · simp [hb]
    rw [Real.log_mul ha hb]
    ring
  simp only [this, sum_add_distrib, ← mul_sum, sQ, mul_one]
  rw [← sum_mul, sP, one_mul]

omit [Fintype A] [Fintype B] in
/-- The push-forward of a product law along a product map. -/
theorem ent_pushLaw_prodMap (f : Ω → A) (g : Ω' → B) (P : Ω → ℝ) (Q : Ω' → ℝ) :
    pushLaw (fun p : Ω × Ω' => (f p.1, g p.2)) (fun p => P p.1 * Q p.2) =
      fun q : A × B => pushLaw f P q.1 * pushLaw g Q q.2 := by
  classical
  funext ⟨a, b⟩
  simp only [ent_pushLaw_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h1 : f x = a <;> by_cases h2 : g y = b <;> simp [h1, h2]

/-- Equality in Gibbs' inequality: zero divergence forces equal laws. -/
theorem finiteKL_eq_of_nonpos {R P : Ω → ℝ} (hr : ∀ x, 0 ≤ R x) (sr : ∑ x, R x = 1)
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (hs : ∀ x, 0 < R x → 0 < P x)
    (h : finiteKL R P ≤ 0) : R = P := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : ∑ x, R x * Real.log (R x / P x) ≤ 0 := by
    unfold finiteKL at h
    have := (div_le_iff₀ h2).1 h
    simpa using this
  have hd : ∀ x, 0 ≤ R x * Real.log (R x / P x) - (R x - P x) := by
    intro x
    rcases (hr x).eq_or_lt with hz | hx
    · simp [← hz, hp x]
    have hy := hs x hx
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one, Real.log_div hy.ne' hx.ne'] at h
    rw [Real.log_div hx.ne' hy.ne']
    linarith only [h]
  have hsum : ∑ x, (R x * Real.log (R x / P x) - (R x - P x)) =
      ∑ x, R x * Real.log (R x / P x) := by
    rw [sum_sub_distrib, sum_sub_distrib, sr, sp]
    ring
  have hzero : ∀ x, R x * Real.log (R x / P x) - (R x - P x) = 0 := by
    have : ∑ x, (R x * Real.log (R x / P x) - (R x - P x)) = 0 :=
      le_antisymm (by rw [hsum]; exact hnum) (sum_nonneg fun x _ => hd x)
    intro x
    exact (sum_eq_zero_iff_of_nonneg fun x _ => hd x).1 this x (mem_univ x)
  funext x
  rcases (hr x).eq_or_lt with hz | hx
  · have := hzero x
    rw [← hz] at this
    simp at this
    rw [← hz, this]
  · have hy := hs x hx
    by_contra hne
    have hne' : P x / R x ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq hx.ne'] at h1
      exact hne h1.symm
    have h := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hy hx) hne') hx
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one, Real.log_div hy.ne' hx.ne'] at h
    have := hzero x
    rw [Real.log_div hx.ne' hy.ne'] at this
    linarith

/-- Equality in subadditivity: if `H(A) + H(B) ≤ H(A,B)` the joint law is the product of
its marginals. -/
theorem ent_indep_of_entropy_le {J : A × B → ℝ} (hJ : IsLaw J) {m₁ : A → ℝ} {m₂ : B → ℝ}
    (h₁ : ∀ a, ∑ b, J (a, b) = m₁ a) (h₂ : ∀ b, ∑ a, J (a, b) = m₂ b)
    (hH : entropyBits m₁ + entropyBits m₂ ≤ entropyBits J) :
    ∀ a b, J (a, b) = m₁ a * m₂ b := by
  have n₁ : ∀ a, 0 ≤ m₁ a := fun a => h₁ a ▸ sum_nonneg fun b _ => hJ.nonneg _
  have n₂ : ∀ b, 0 ≤ m₂ b := fun b => h₂ b ▸ sum_nonneg fun a _ => hJ.nonneg _
  have s₁ : ∑ a, m₁ a = 1 := by
    rw [← hJ.sum_one, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => (h₁ a).symm
  have s₂ : ∑ b, m₂ b = 1 := by
    rw [← hJ.sum_one, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun b _ => (h₂ b).symm
  have le₁ : ∀ a b, J (a, b) ≤ m₁ a := fun a b => by
    rw [← h₁ a]
    exact single_le_sum (f := fun b => J (a, b)) (fun b _ => hJ.nonneg _) (mem_univ b)
  have le₂ : ∀ a b, J (a, b) ≤ m₂ b := fun a b => by
    rw [← h₂ b]
    exact single_le_sum (f := fun a => J (a, b)) (fun a _ => hJ.nonneg _) (mem_univ a)
  have hs : ∀ p : A × B, 0 < J p → 0 < m₁ p.1 * m₂ p.2 := fun p hp =>
    mul_pos (hp.trans_le (le₁ p.1 p.2)) (hp.trans_le (le₂ p.1 p.2))
  have hkl := finiteKL_add_entropy (P := fun p : A × B => m₁ p.1 * m₂ p.2) hJ.nonneg hs
  have hlog : ∑ p, J p * Real.log (m₁ p.1 * m₂ p.2) =
      ∑ a, m₁ a * Real.log (m₁ a) + ∑ b, m₂ b * Real.log (m₂ b) := by
    have : ∀ p : A × B, J p * Real.log (m₁ p.1 * m₂ p.2) =
        J p * Real.log (m₁ p.1) + J p * Real.log (m₂ p.2) := by
      intro p
      rcases (hJ.nonneg p).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [Real.log_mul (hp.trans_le (le₁ p.1 p.2)).ne' (hp.trans_le (le₂ p.1 p.2)).ne']
        ring
    simp only [this, sum_add_distrib]
    congr 1
    · simp only [Fintype.sum_prod_type, ← sum_mul, h₁]
    · rw [Fintype.sum_prod_type_right]
      simp only [← sum_mul, h₂]
  have hKL0 : finiteKL J (fun p => m₁ p.1 * m₂ p.2) ≤ 0 := by
    have : -(∑ p, J p * Real.log (m₁ p.1 * m₂ p.2)) / Real.log 2 =
        entropyBits m₁ + entropyBits m₂ := by
      unfold entropyBits
      rw [hlog]
      ring
    linarith
  have hsum : ∑ p : A × B, m₁ p.1 * m₂ p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, s₂, mul_one, s₁]
  have := finiteKL_eq_of_nonpos hJ.nonneg hJ.sum_one (fun p => mul_nonneg (n₁ _) (n₂ _))
    hsum hs hKL0
  intro a b
  exact congrFun this (a, b)

/-- Entropy is continuous in the law. -/
theorem continuous_entropyBits : Continuous (fun R : Ω → ℝ => entropyBits R) := by
  unfold entropyBits
  exact ((continuous_finsetSum _ fun x _ =>
    Real.continuous_mul_log.comp (continuous_apply x)).neg).div_const _

omit [Fintype A] in
theorem continuous_pushLaw (f : Ω → A) : Continuous (fun P : Ω → ℝ => pushLaw f P) := by
  classical
  refine continuous_pi fun a => ?_
  unfold pushLaw
  exact continuous_finsetSum _ fun x _ => continuous_apply x

end EntTools

end AffineMemory

end
