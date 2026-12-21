module

public import Model

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X U V R : Type} {B : ℕ}

private theorem run_layer {W : Set (Table X)} {t m a : Table X} {s : ℕ}
    (h : Run W s a) (ht : t ∈ W) (hm : m ∈ W) :
    Run W (s + 5) (bx m (fun x => t x && a x)) := by
  induction h with
  | @output W s a ha =>
    let b : Table X := fun x => t x && a x
    have heq : bx m b = fun x => (m x || b x) && !(m x && b x) := by
      funext x
      unfold bx
      cases m x <;> cases b x <;> rfl
    rw [heq]
    refine .step (.and ht ha) ?_
    have hb : b ∈ insert b W := Set.mem_insert ..
    have hm' := Set.mem_insert_of_mem b hm
    refine .step (.or hm' hb) ?_
    refine .step (.and (Set.mem_insert_of_mem _ hm') (Set.mem_insert_of_mem _ hb)) ?_
    refine .step (.not (Set.mem_insert ..)) ?_
    refine .step (.and (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ..)))
      (Set.mem_insert ..)) ?_
    exact .output (Set.mem_insert ..)
  | step hg _ ih =>
    rw [Nat.succ_add]
    exact .step hg (ih (Set.mem_insert_of_mem _ ht) (Set.mem_insert_of_mem _ hm))

private def kept (S : Finset X) (t : Table X) : Finset X := S.filter fun x => t x

private theorem walsh_layer (S : Finset X) (m t a : Table X) :
    walsh S (bx m (fun x => t x && a x)) = walsh S m * walsh (kept S t) a := by
  unfold walsh kept
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  change sg (m x ^^ (t x && a x)) = sg (m x) * (if t x then sg (a x) else 1)
  cases m x <;> cases t x <;> cases a x <;> simp [sg]

private theorem abs_walsh_avg [Fintype R] [Nonempty R] (A : R → Table X) (S : Finset X) :
    |𝔼 r, walsh S (A r)| ≤ 1 := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun r _ => ?_)
  rw [walsh, abs_prod]
  exact le_of_eq (prod_eq_one fun x _ => by cases A r x <;> simp [sg])

private theorem layer_average [Fintype U] [Fintype V] [Fintype R]
    (T : U → Table X) (M : V → Table X) (A : R → Table X) (S : Finset X) :
    (𝔼 z : V × U × R, walsh S (bx (M z.1) (fun x => T z.2.1 x && A z.2.2 x))) =
      (𝔼 v, walsh S (M v)) * (𝔼 u, 𝔼 r, walsh (kept S (T u)) (A r)) := by
  rw [Fintype.expect_mul_expect]
  simp only [← univ_product_univ, expect_product, walsh_layer, mul_expect]

variable [Fintype U] {T : U → Table X}

private theorem kept_mean (ht : Thin T B) (S : Finset X) :
    (𝔼 u, ((kept S (T u)).card : ℝ)) = (S.card : ℝ) / (B : ℝ)^2 := by
  simp only [kept, natCast_card_filter, expect_sum_comm, ht.1, sum_const, nsmul_eq_mul]
  ring

private theorem kept_second (ht : Thin T B) (S : Finset X) :
    (𝔼 u, ((kept S (T u)).card : ℝ)^2) ≤
      (S.card : ℝ) / (B : ℝ)^2 + ((S.card : ℝ) / (B : ℝ)^2)^2 +
      ((S.card : ℝ) / (B : ℝ)^2)^2 / (B : ℝ)^2 := by
  let q := 1 / (B : ℝ)^4 + 1 / (B : ℝ)^6
  let p (u : U) (x : X) : ℝ := if T u x then 1 else 0
  have pair (x y : X) : (𝔼 u, p u x * p u y) ≤
      (if x = y then 1 / (B : ℝ)^2 else 0) + q := by
    have eq (u : U) : p u x * p u y = if T u x && T u y then 1 else 0 := by
      unfold p
      cases T u x <;> cases T u y <;> simp
    simp only [eq]
    by_cases h : x = y
    · subst y
      simp only [Bool.and_self, ht.1, ite_true]
      exact le_add_of_nonneg_right (by unfold q; positivity)
    · simpa [h, q] using ht.2 x y h
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, 𝔼 u, p u x * p u y := by
      simp only [kept, natCast_card_filter, sq, sum_mul]
      simp only [mul_sum, expect_sum_comm, p]
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, ((if x = y then 1 / (B : ℝ)^2 else 0) + q) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => pair x y
    _ = ∑ _x ∈ S, (1 / (B : ℝ)^2 + S.card * q) := by
      refine sum_congr rfl fun x hx => ?_
      simp [sum_add_distrib, hx]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      unfold q
      ring

variable [Nonempty U]

private theorem scaled_variance {Z : U → ℝ} {μ b : ℝ} (hb : 1 ≤ b) (hμ : b < μ)
    (hmean : (𝔼 u, Z u) = μ) (hsecond : (𝔼 u, Z u ^ 2) ≤ μ + μ^2 + μ^2 / b^2) :
    (𝔼 u, (Z u - μ)^2 / μ^2) ≤ 2 / b := by
  have hb' : 0 < b := by linarith
  have hμ' : 0 < μ := hb'.trans hμ
  have var : (𝔼 u, (Z u - μ)^2) ≤ μ + μ^2 / b^2 := by
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      ← mul_expect, hmean, Fintype.expect_const]
    linarith
  rw [← expect_div]
  calc
    _ ≤ (μ + μ^2 / b^2) / μ^2 := div_le_div_of_nonneg_right var (sq_nonneg _)
    _ = 1 / μ + 1 / b^2 := by field_simp
    _ ≤ 1 / b + 1 / b := add_le_add (one_div_le_one_div_of_le hb' hμ.le)
      (one_div_le_one_div_of_le hb' (by nlinarith))
    _ = _ := by ring

-- The two penalties majorize the empty and overflowing survivor events separately.
private theorem dense_average [Fintype R] [Nonempty R] {A : R → Table X} {i : ℕ} {ε : ℝ}
    (hB : 4 ≤ B) (ht : Thin T B) (hε : 0 ≤ ε)
    (ha : ∀ S : Finset X, S.Nonempty → S.card ≤ B^(i+3) → |𝔼 r, walsh S (A r)| ≤ ε)
    (S : Finset X) (hlo : B^3 < S.card) (hhi : S.card ≤ B^(i+1+3)) :
    |𝔼 u, 𝔼 r, walsh (kept S (T u)) (A r)| ≤ ε + 3 / (B : ℝ) := by
  let Z (u : U) : ℝ := (kept S (T u)).card
  let μ := (S.card : ℝ) / (B : ℝ)^2
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hb' : 0 < (B : ℝ) := by linarith
  have hμ : (B : ℝ) < μ := by
    unfold μ
    rw [lt_div_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast hlo
  have hμ' := hb'.trans hμ
  have mean : (𝔼 u, Z u) = μ := kept_mean ht S
  have var := scaled_variance hb hμ mean (kept_second ht S)
  have markov : (𝔼 u, Z u / (B * μ)) = 1 / (B : ℝ) := by
    rw [← expect_div, mean]
    field_simp
  have cutoff : B * μ ≤ ((B^(i+3) : ℕ) : ℝ) := by
    unfold μ
    field_simp
    rw [show i + 1 + 3 = (i + 3) + 1 by omega, pow_succ'] at hhi
    exact_mod_cast hhi
  calc
    _ ≤ 𝔼 u, |𝔼 r, walsh (kept S (T u)) (A r)| := abs_expect_le _ _
    _ ≤ 𝔼 u, (ε + (Z u - μ)^2 / μ^2 + Z u / (B * μ)) := by
      refine expect_le_expect fun u _ => ?_
      have trivialBound := abs_walsh_avg A (kept S (T u))
      have hv : 0 ≤ (Z u - μ)^2 / μ^2 := by positivity
      have hz : 0 ≤ Z u / (B * μ) := by unfold Z; positivity
      by_cases hn : (kept S (T u)).Nonempty
      · by_cases hc : (kept S (T u)).card ≤ B^(i+3)
        · exact (ha _ hn hc).trans ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hz))
        · have over : 1 ≤ Z u / (B * μ) := by
            rw [le_div_iff₀ (by positivity), one_mul]
            exact cutoff.trans (by unfold Z; exact_mod_cast (not_le.mp hc).le)
          exact trivialBound.trans (over.trans (le_add_of_nonneg_left (add_nonneg hε hv)))
      · have zero : Z u = 0 := by simp [Z, not_nonempty_iff_eq_empty.mp hn]
        have penalty : (Z u - μ)^2 / μ^2 = 1 := by
          rw [zero, zero_sub, neg_sq, div_self (by positivity)]
        exact trivialBound.trans (by linarith)
    _ ≤ _ := by
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, markov]
      exact (add_le_add_left (add_le_add_right var ε) _).trans_eq (by ring)

private theorem scale_induction [Fintype V] [Nonempty V] {M : V → Table X}
    (hB : 4 ≤ B) (ht : Thin T B) (hm : SparseBias M B) (i : ℕ) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : R → Table X),
      (∀ r, Run (Set.range (Sum.elim T M)) (5*i) (A r)) ∧
      ∀ S : Finset X, S.Nonempty → S.card ≤ B^(i+3) →
        |𝔼 r, walsh S (A r)| ≤ ((4*i+2:ℕ):ℝ) / B := by
  induction i with
  | zero =>
    refine ⟨V, inferInstance, inferInstance, M, fun v => .output ⟨.inr v, rfl⟩, ?_⟩
    simpa [SparseBias] using hm
  | succ i ih =>
    obtain ⟨R, _, _, A, hr, ha⟩ := ih
    refine ⟨V × U × R, inferInstance, inferInstance,
      fun z => bx (M z.1) (fun x => T z.2.1 x && A z.2.2 x), ?_, ?_⟩
    · rintro ⟨v, u, r⟩
      rw [Nat.mul_succ]
      exact run_layer (hr r) ⟨.inl u, rfl⟩ ⟨.inr v, rfl⟩
    intro S hn hhi
    rw [layer_average, abs_mul]
    by_cases hs : S.card ≤ B^3
    · have bound : |𝔼 u, 𝔼 r, walsh (kept S (T u)) (A r)| ≤ 1 :=
        (abs_expect_le _ _).trans (expect_le univ_nonempty fun u _ => abs_walsh_avg A _)
      refine (mul_le_mul (hm S hn hs) bound (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_one]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    · have bound := dense_average hB ht (by positivity) ha S (not_le.mp hs) hhi
      refine (mul_le_mul (abs_walsh_avg M S) bound (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul, ← add_div]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)

theorem scales {B : ℕ} (hB : 4 ≤ B) {X U V : Type} [Fintype X] [Fintype U] [Nonempty U]
    [Fintype V] [Nonempty V] {T : U → Table X} {M : V → Table X} (ht : Thin T B)
    (hm : SparseBias M B) (i : ℕ) (hi : Fintype.card X ≤ B^(i+3)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : R → Table X),
      (∀ r, Run (Set.range (Sum.elim T M)) (5*i) (A r)) ∧ Biased A (((4*i+2:ℕ):ℝ) / B) := by
  obtain ⟨R, _, _, A, hr, ha⟩ := scale_induction hB ht hm i
  exact ⟨R, inferInstance, inferInstance, A, hr, fun S hn => ha S hn ((card_le_univ _).trans hi)⟩

end
end Probes
