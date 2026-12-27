import ListCore

/-!
# Finitely supported laws on auxiliary tests

* `fails`, `Law`, `Law.failP`: a law is a finite index type with nonnegative weights summing to one
  and an auxiliary test for each index; `failP x` is the probability that the drawn test fails at `x`.
* `Law.Good`: the hypotheses of Lemma 21 (validity, dimension at most `d`, list size at most `2^a`,
  pointwise failure probability at most `2^(-32a)`).
* `Law.pull`: restriction to a slice (Lemma 18(b)), `Law.Good.pull`.
* `Law.disjPow`: the disjunction of `t` independent draws (Lemma 18(c)), whose failure probability
  is the `t`-th power.
* `Law.avg_frac`: averaging a pointwise failure bound over a fiber.
* `Law.exists_accepting`: the terminal step of Theorem 5 (some test accepts everywhere).
-/

namespace AffineCoverRank.Flats

open Finset Module Classical Real

noncomputable section

variable {m n : ℕ}

/-- Failure indicator of an auxiliary test. -/
def fails (T : Aux m) (x : Cube m) : ℝ := if T.acc x then 0 else 1

lemma fails_nonneg (T : Aux m) (x : Cube m) : 0 ≤ fails T x := by
  unfold fails; split <;> norm_num

lemma fails_le_one (T : Aux m) (x : Cube m) : fails T x ≤ 1 := by
  unfold fails; split <;> norm_num

lemma fails_of_acc {T : Aux m} {x : Cube m} (h : T.acc x) : fails T x = 0 := by
  simp [fails, h]

lemma fails_of_not_acc {T : Aux m} {x : Cube m} (h : ¬ T.acc x) : fails T x = 1 := by
  simp [fails, h]

/-- A finitely supported law on auxiliary tests. -/
structure Law (m : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1
  T : Ω → Aux m

attribute [instance] Law.fin

/-- Probability that the drawn test fails at `x`. -/
def Law.failP (ν : Law m) (x : Cube m) : ℝ := ∑ ω, ν.p ω * fails (ν.T ω) x

lemma Law.failP_nonneg (ν : Law m) (x : Cube m) : 0 ≤ ν.failP x :=
  sum_nonneg fun ω _ => mul_nonneg (ν.nonneg ω) (fails_nonneg _ _)

/-- The hypotheses of Lemma 21 on a law. -/
structure Law.Good (ν : Law m) (g : Cube m → ℝ) (a d : ℝ) : Prop where
  valid : ∀ ω, (ν.T ω).Valid g
  dim_le : ∀ ω, (dim (ν.T ω).U : ℝ) ≤ d
  card_le : ∀ ω, ((ν.T ω).S.card : ℝ) ≤ (2 : ℝ) ^ a
  fail_le : ∀ x, ν.failP x ≤ (2 : ℝ) ^ (-(32 * a))

/-- Restriction of a law to the slice `y ↦ L y + b` (push forward, no conditioning). -/
def Law.pull (ν : Law m) (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) : Law n where
  Ω := ν.Ω
  p := ν.p
  nonneg := ν.nonneg
  total := ν.total
  T ω := (ν.T ω).pull L b

lemma Law.pull_failP (ν : Law m) (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) (y : Cube n) :
    (ν.pull L b).failP y = ν.failP (L y + b) := rfl

lemma Law.Good.pull {ν : Law m} {g : Cube m → ℝ} {a d : ℝ} (h : ν.Good g a d)
    (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) :
    (ν.pull L b).Good (fun y => g (L y + b)) a d where
  valid ω := Aux.pull_valid (h.valid ω) L b
  dim_le ω := (by exact_mod_cast Aux.pull_dim (ν.T ω) L b : (dim ((ν.T ω).pull L b).U : ℝ) ≤
    dim (ν.T ω).U).trans (h.dim_le ω)
  card_le ω := (by exact_mod_cast Aux.pull_card (ν.T ω) L b :
    (((ν.T ω).pull L b).S.card : ℝ) ≤ (ν.T ω).S.card).trans (h.card_le ω)
  fail_le y := h.fail_le (L y + b)

/-- The disjunction of `t` independent draws. -/
def Law.disjPow (ν : Law m) (t : ℕ) : Law m where
  Ω := Fin t → ν.Ω
  p ω := ∏ j, ν.p (ω j)
  nonneg ω := prod_nonneg fun j _ => ν.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin t) (j : ν.Ω) => ν.p j)]
    simp [ν.total]
  T ω := Aux.disj fun j => ν.T (ω j)

lemma fails_disj {κ : Type*} [Fintype κ] (T : κ → Aux m) (x : Cube m) :
    fails (Aux.disj T) x = ∏ j, fails (T j) x := by
  by_cases h : ∃ j, (T j).acc x
  · obtain ⟨j, hj⟩ := h
    rw [fails_of_acc ((Aux.disj_acc T x).mpr ⟨j, hj⟩)]
    exact (prod_eq_zero (mem_univ j) (fails_of_acc hj)).symm
  · push Not at h
    rw [fails_of_not_acc (fun h' => by obtain ⟨j, hj⟩ := (Aux.disj_acc T x).mp h'; exact h j hj)]
    exact (prod_eq_one fun j _ => fails_of_not_acc (h j)).symm

lemma Law.disjPow_failP (ν : Law m) (t : ℕ) (x : Cube m) :
    (ν.disjPow t).failP x = ν.failP x ^ t := by
  unfold Law.failP
  show ∑ ω : Fin t → ν.Ω, (∏ j, ν.p (ω j)) * fails (Aux.disj fun j => ν.T (ω j)) x = _
  simp only [fails_disj, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (j : ν.Ω) => ν.p j * fails (ν.T j) x)]
  simp

lemma Law.disjPow_dim (ν : Law m) (t : ℕ) {d : ℝ} (h : ∀ ω, (dim (ν.T ω).U : ℝ) ≤ d)
    (ω : (ν.disjPow t).Ω) : (dim ((ν.disjPow t).T ω).U : ℝ) ≤ t * d := by
  have h1 := Aux.disj_dim (fun j => ν.T (ω j))
  calc (dim ((ν.disjPow t).T ω).U : ℝ) ≤ ∑ j, (dim (ν.T (ω j)).U : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _j : Fin t, d := sum_le_sum fun j _ => h (ω j)
    _ = t * d := by simp

lemma Law.disjPow_card (ν : Law m) (t : ℕ) {c : ℝ} (h : ∀ ω, ((ν.T ω).S.card : ℝ) ≤ c)
    (ω : (ν.disjPow t).Ω) : (((ν.disjPow t).T ω).S.card : ℝ) ≤ t * c := by
  have h1 := Aux.disj_card (fun j => ν.T (ω j))
  calc (((ν.disjPow t).T ω).S.card : ℝ) ≤ ∑ j, ((ν.T (ω j)).S.card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _j : Fin t, c := sum_le_sum fun j _ => h (ω j)
    _ = t * c := by simp

lemma Law.disjPow_valid (ν : Law m) (t : ℕ) {g : Cube m → ℝ} (h : ∀ ω, (ν.T ω).Valid g)
    (ω : (ν.disjPow t).Ω) : ((ν.disjPow t).T ω).Valid g :=
  Aux.disj_valid _ fun j => h (ω j)

/-! ## Fibers -/

lemma card_fiber (z : Cube m) (H : Space m) :
    ((univ.filter fun x => x + z ∈ H).card : ℝ) = 2 ^ dim H := by
  have h := cnt_param (fun _ => True) z H (inc H) (inc_inj H) (inc_range H)
  simp only [cnt, and_true, filter_true, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h
  rw [h]; push_cast; rfl

lemma cnt_eq_sum (T : Aux m) (z : Cube m) (H : Space m) :
    (cnt (fun x => ¬ T.acc x) z H : ℝ) = ∑ x ∈ univ.filter (fun x => x + z ∈ H), fails T x := by
  unfold cnt fails
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  convert rfl using 3
  ext x
  simp only [mem_filter]

lemma Law.avg_frac (ν : Law m) {ε : ℝ} (hε : ∀ x, ν.failP x ≤ ε) (z : Cube m) (H : Space m) :
    ∑ ω, ν.p ω * frac (fun x => ¬ (ν.T ω).acc x) z H ≤ ε := by
  set F := univ.filter fun x => x + z ∈ H
  have hpos : (0 : ℝ) < 2 ^ dim H := by positivity
  have e : ∑ ω, ν.p ω * frac (fun x => ¬ (ν.T ω).acc x) z H =
      (∑ x ∈ F, ν.failP x) / 2 ^ dim H := by
    simp only [frac, cnt_eq_sum, Law.failP, mul_div_assoc', ← sum_div]
    congr 1
    simp only [mul_sum]
    exact sum_comm
  rw [e, div_le_iff₀ hpos]
  calc ∑ x ∈ F, ν.failP x ≤ ∑ _x ∈ F, ε := sum_le_sum fun x _ => hε x
    _ = ε * 2 ^ dim H := by rw [sum_const, nsmul_eq_mul, card_fiber, mul_comm]

/-! ## The terminal step -/

/-- A valid test failing somewhere fails on a whole fiber of its scope. -/
lemma fails_sum_ge {g : Cube m → ℝ} {T : Aux m} (hT : T.Valid g) {x0 : Cube m}
    (hx0 : ¬ T.acc x0) : (2 : ℝ) ^ (m - dim T.U) ≤ ∑ x, fails T x := by
  have hd := dim_perp T.U
  have e : m - dim T.U = dim (perp T.U) := by omega
  rw [e, ← card_fiber x0 (perp T.U)]
  calc ((univ.filter fun x => x + x0 ∈ perp T.U).card : ℝ)
      = ∑ x ∈ univ.filter (fun x => x + x0 ∈ perp T.U), fails T x := by
        rw [sum_congr rfl fun x hx => fails_of_not_acc (fun h =>
          hx0 ((hT.1 x x0 (mem_filter.mp hx).2).mp h))]
        simp
    _ ≤ ∑ x, fails T x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun x _ _ => fails_nonneg _ _

/-- **Terminal step (Theorem 5).** If `d ≤ a`, `0 < a` and the failure probability is at most
`2^(-32a)` everywhere, some test accepts everywhere. -/
theorem Law.exists_accepting {ν : Law m} {g : Cube m → ℝ} {a d : ℝ} (h : ν.Good g a d)
    (hda : d ≤ a) (ha : 0 < a) : ∃ ω, ∀ x, (ν.T ω).acc x := by
  by_contra hc
  push Not at hc
  have hlow : ∀ ω, (2 : ℝ) ^ ((m : ℝ) - d) ≤ ∑ x, fails (ν.T ω) x := by
    intro ω
    obtain ⟨x0, hx0⟩ := hc ω
    refine le_trans ?_ (fails_sum_ge (h.valid ω) hx0)
    have hle : dim (ν.T ω).U ≤ m := dim_le _
    rw [← rpow_natCast, Nat.cast_sub hle]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.dim_le ω])
  have hsum : ∑ x, ν.failP x = ∑ ω, ν.p ω * ∑ x, fails (ν.T ω) x := by
    simp only [Law.failP, mul_sum]; exact sum_comm
  have h1 : (2 : ℝ) ^ ((m : ℝ) - d) ≤ ∑ x, ν.failP x := by
    rw [hsum]
    calc (2 : ℝ) ^ ((m : ℝ) - d) = ∑ ω, ν.p ω * (2 : ℝ) ^ ((m : ℝ) - d) := by
          rw [← sum_mul, ν.total, one_mul]
      _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hlow ω) (ν.nonneg ω)
  have h2 : ∑ x, ν.failP x ≤ (2 : ℝ) ^ ((m : ℝ) - 32 * a) := by
    calc ∑ x, ν.failP x ≤ ∑ _x : Cube m, (2 : ℝ) ^ (-(32 * a)) := sum_le_sum fun x _ => h.fail_le x
      _ = (2 : ℝ) ^ ((m : ℝ) - 32 * a) := by
          rw [sum_const, card_univ, nsmul_eq_mul, sub_eq_add_neg, rpow_add (by norm_num),
            rpow_natCast]
          simp [ZMod.card]
  have h3 : (2 : ℝ) ^ ((m : ℝ) - 32 * a) < (2 : ℝ) ^ ((m : ℝ) - d) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

end

end AffineCoverRank.Flats
