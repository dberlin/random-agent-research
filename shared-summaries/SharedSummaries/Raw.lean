module

public import SharedSummaries.Counting
public import SharedSummaries.Rademacher
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sampling with replacement and the raw-probe weighted moment. -/
@[expose] public section
namespace SharedSummaries
open Finset Real Filter
noncomputable section
namespace Raw
variable {b k t : ℕ}

/-- Survival after sampling `k` positions, with replacement. -/
def keep (A : Finset (Fin b)) (T : Fin k → Fin b) : ℝ :=
  ∏ d, if T d ∈ A then (0 : ℝ) else 1

theorem keep_cases (A : Finset (Fin b)) (T : Fin k → Fin b) :
    keep A T = 0 ∨ keep A T = 1 := by
  by_cases h : ∃ d, T d ∈ A
  · obtain ⟨d, hd⟩ := h
    exact Or.inl (prod_eq_zero (mem_univ d) (by simp [hd]))
  · push Not at h
    right
    simp [keep, h]

theorem sum_keep (A : Finset (Fin b)) :
    ∑ T : Fin k → Fin b, keep A T = ((b : ℝ) - A.card)^k := by
  unfold keep
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i : Fin b => if i ∈ A then (0:ℝ) else 1)]
  have count : (∑ i : Fin b, if i ∈ A then (0:ℝ) else 1) = (b : ℝ) - A.card := by
    have h : (∑ i : Fin b, if i ∈ Aᶜ then (1:ℝ) else 0) = (b : ℝ) - A.card := by
      rw [← sum_filter]
      have sub := card_le_univ A
      simp only [Fintype.card_fin] at sub
      rw [show univ.filter (fun i => i ∈ Aᶜ) = Aᶜ by ext; simp, sum_const, nsmul_eq_mul,
        mul_one, card_compl, Fintype.card_fin, Nat.cast_sub sub]
    simpa [ite_not] using h
  simp [count]

/-- Coordinates unprobed by the entire moment tuple. -/
def free (J : Fin b → Finset (Fin b)) (I : Fin (2*k) → Fin b) :=
  univ.filter (fun j => ∀ l, j ∉ J (I l))

theorem sum_joint_keep (J : Fin b → Finset (Fin b)) (I : Fin (2*k) → Fin b) :
    ∑ T : Fin k → Fin b, ∏ l, keep (J (I l)) T = ((free J I).card : ℝ)^k := by
  have one (i : Fin b) : (∏ l, if i ∈ J (I l) then (0:ℝ) else 1) =
      if i ∈ free J I then 1 else 0 := by
    by_cases hi : ∀ l, i ∉ J (I l)
    · simp [hi, free]
    · have hn : i ∉ free J I := by simp [free, hi]
      rw [ite_eq_right hn]
      push Not at hi
      obtain ⟨l, hl⟩ := hi
      exact prod_eq_zero (mem_univ l) (by simp [hl])
  unfold keep
  have each (T : Fin k → Fin b) :
      (∏ l, ∏ d, if T d ∈ J (I l) then (0:ℝ) else 1) =
        ∏ d, if T d ∈ free J I then (1:ℝ) else 0 := by
    rw [Finset.prod_comm]
    exact prod_congr rfl fun d _ => one _
  simp_rw [each]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i : Fin b => if i ∈ free J I then (1:ℝ) else 0)]
  simp

/-- Even powers admit Jensen on the full real line, including negative scores. -/
theorem jensen (hb : 0 < b) (f : (Fin k → Fin b) → ℝ) :
    ((∑ T, f T) / (b:ℝ)^k)^(2*k) ≤ (∑ T, (f T)^(2*k)) / (b:ℝ)^k := by
  have cv : ConvexOn ℝ Set.univ (fun x : ℝ => x^(2*k)) := (even_two_mul k).convexOn_pow
  have mass : ∑ _T : Fin k → Fin b, ((b:ℝ)^k)⁻¹ = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (by positivity)
  have h := cv.map_sum_le (fun _ _ => inv_nonneg.mpr (by positivity)) mass
    (fun T _ => Set.mem_univ (f T))
  simpa only [smul_eq_mul, ← mul_sum, div_eq_mul_inv, mul_comm _ (((b:ℝ)^k)⁻¹)] using h

/-- The masking probability turns exponential cell decay into a power saving. -/
theorem damp {a γ : ℝ} (ha : 0 < a) (he : γ = exp (-a)) (hb : 0 < b)
    (hk : 0 < k) (u : ℕ) :
    ((u:ℝ) / b)^k * γ^u ≤ ((k:ℝ) / (a * b))^k := by
  have kp : (0:ℝ) < k := by positivity
  have bp : (0:ℝ) < b := by positivity
  have step : (u:ℝ) / b * exp (-(a*u/k)) ≤ k / (a * b) := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have h : a*u/k ≤ exp (a*u/k) := by linarith [add_one_le_exp (a*u/k)]
    field_simp at h ⊢
    linarith
  have id : γ^u = exp (-(a*u/k))^k := by
    rw [he, ← exp_nat_mul, ← exp_nat_mul]
    congr 1
    field_simp
  rw [id, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) step _

/-- Parameters for the final exponential tail. -/
def scale (a : ℝ) (b t : ℕ) : ℝ := a * b * log ((t:ℝ)+4) / ((t:ℝ)+4)

theorem scale_large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 2*t ≤ b → 1 ≤ scale a b t := by
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop ⌈exp (1/a)⌉₊] with b hb hb'
  intro t ht
  let z : ℝ := t+4
  have hz : 0 < z := by unfold z; positivity
  have zb : z ≤ b := by unfold z; exact_mod_cast (show t+4 ≤ b by omega)
  have bp := hz.trans_le zb
  have lg : 1 ≤ log z := by
    have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    have m := log_le_log (show (0:ℝ) < 2 * 2 by norm_num)
      (show 2*2 ≤ z by unfold z; linarith [Nat.cast_nonneg (α:=ℝ) t])
    rw [log_mul (by norm_num) (by norm_num)] at m
    linarith
  have upper : 1/a ≤ log b := (le_log_iff_exp_le bp).mpr (Nat.ceil_le.mp hb')
  have ratio : 1 ≤ (b:ℝ) / z := (one_le_div hz).mpr zb
  have l := log_le_sub_one_of_pos (div_pos bp hz)
  rw [log_div bp.ne' hz.ne'] at l
  have le : 1/a ≤ (b:ℝ)/z * log z := by nlinarith
  change 1 ≤ a * b * log z / z
  field_simp at le ⊢
  linarith

end Raw

/-- At a fixed summary, coordinate `i` depends on at most `t` digits. -/
def RawReads {b : ℕ} (t : ℕ) (y : Word (2*b) → Word b) : Prop :=
  ∀ i, ∃ A : Finset (Fin (2*b)), A.card ≤ t ∧
    ∀ x z, (∀ j ∈ A, x j = z j) → y x i = y z i

namespace Raw
variable {b t k : ℕ} {δ : ℝ}

/-- Pad the set of even positions read by each output, retaining full access
to all odd positions for this upper bound on information. -/
theorem pad (ht : t ≤ b) (y : Word (2*b) → Word b) (hy : RawReads t y) :
    ∃ J : Fin b → Finset (Fin b), (∀ i, (J i).card = t) ∧
      ∀ i x z, (∀ j, j ∉ (J i)ᶜ.image evenPos → x j = z j) → y x i = y z i := by
  choose A size dep using hy
  have sub (i : Fin b) : ∃ s : Finset (Fin b), (univ.filter fun j => evenPos j ∈ A i) ⊆ s ∧
      s ⊆ univ ∧ s.card = t := by
    apply exists_subsuperset_card_eq (subset_univ _) _ (by simpa)
    have inj : Function.Injective (@evenPos b) := by
      intro u v e
      have hv := congrArg Fin.val e
      simp [evenPos] at hv
      exact Fin.ext hv
    rw [← card_image_of_injective _ inj]
    exact (card_le_card (image_subset_iff.mpr fun j hj => (mem_filter.mp hj).2)).trans (size i)
  choose J hJ using sub
  refine ⟨J, fun i => (hJ i).2.2, ?_⟩
  intro i x z h
  apply dep
  intro j hj
  apply h
  intro he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  exact (mem_compl.mp ha) ((hJ i).1 (mem_filter.mpr ⟨mem_univ _, hj⟩))

def score (J : Fin b → Finset (Fin b)) (T : Fin k → Fin b) (y p : Word b) : ℝ :=
  (∑ i, (keep (J i) T * sign (y i)) * sign (p i)) / b

def test (k : ℕ) (J : Fin b → Finset (Fin b)) (y p : Word b) : ℝ :=
  (∑ T : Fin k → Fin b, score J T y p ^ (2*k)) / (b:ℝ)^k

theorem test_nonneg (J : Fin b → Finset (Fin b)) (y p : Word b) :
    0 ≤ test k J y p := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _

theorem signed_agreement (y p : Word b) (h : agrees δ y p) :
    2*δ*b ≤ ∑ i, sign (y i) * sign (p i) := by
  have e (i : Fin b) : sign (y i) * sign (p i) =
      2 * (if y i = p i then (1:ℝ) else 0) - 1 := by
    rcases bit_cases (y i) with e|e <;> rcases bit_cases (p i) with f|f <;>
      norm_num [e, f, sign]
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  unfold agrees at h
  linarith

/-- Jensen's lower bound uses the same survival probability for every output. -/
theorem test_pass (hb : 0 < b) (ht : t ≤ b) (hd : 0 < δ)
    (J : Fin b → Finset (Fin b)) (hJ : ∀ i, (J i).card = t)
    (y p : Word b) (h : agrees δ y p) :
    (2*δ*(1-(t:ℝ)/b)^k)^(2*k) ≤ test k J y p := by
  have bp : (0:ℝ) < b := by positivity
  have tb : (t:ℝ) ≤ b := by exact_mod_cast ht
  have nn : 0 ≤ 1-(t:ℝ)/b := sub_nonneg.mpr ((div_le_one bp).mpr tb)
  apply le_trans _ (jensen hb (fun T : Fin k → Fin b => score J T y p))
  apply pow_le_pow_left₀ (by positivity)
  simp only [score, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_keep, hJ]
  calc
    _ = (2*δ*b) * ((b:ℝ)-t)^k * (b:ℝ)⁻¹ * ((b:ℝ)^k)⁻¹ := by
      rw [show 1-(t:ℝ)*(b:ℝ)⁻¹ = ((b:ℝ)-t) * (b:ℝ)⁻¹ by field_simp, mul_pow, inv_pow]
      field_simp
    _ ≤ (∑ i, sign (y i)*sign (p i)) * ((b:ℝ)-t)^k * (b:ℝ)⁻¹ * ((b:ℝ)^k)⁻¹ := by
      have := sub_nonneg.mpr tb
      gcongr
      exact signed_agreement y p h
    _ = _ := by simp only [sum_mul]; apply sum_congr rfl; intros; ring

/-- Comparison term on independent uniform words. -/
theorem test_uniform (hb : 0 < b) (J : Fin b → Finset (Fin b)) (y : Word b) :
    (∑ p, test k J y p) / (2:ℝ)^b ≤ (2*(k:ℝ)/b)^k := by
  have bp : (0:ℝ) < b := by positivity
  have h (T : Fin k → Fin b) :
      (∑ p, score J T y p ^ (2*k)) ≤ (2:ℝ)^b * (2*(k:ℝ)/b)^k := by
    have hc (i : Fin b) : |keep (J i) T * sign (y i)| ≤ 1 := by
      rcases keep_cases (J i) T with e|e <;> simp [e, abs_sign]
    simp only [score, div_pow]
    simp only [div_eq_mul_inv, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right (rademacher_moment _ hc k)
      (show 0 ≤ ((b:ℝ)^(2*k))⁻¹ by positivity)).trans_eq ?_
    rw [pow_mul, mul_assoc, ← inv_pow, ← mul_pow]
    congr 2
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  simp only [test, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sum_le_sum (s := univ) fun T _ => h T) (by positivity)) (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  field_simp

def outProd (I : Fin (2*k) → Fin b) (y : Word b) : ℝ := ∏ l, sign (y (I l))

theorem abs_outProd (I : Fin (2*k) → Fin b) (y : Word b) : |outProd I y| = 1 := by
  simp [outProd, Finset.abs_prod, abs_sign]

theorem test_expand (J : Fin b → Finset (Fin b)) (y p : Word b) :
    test k J y p = (∑ I : Fin (2*k) → Fin b,
      (((free J I).card:ℝ)/b)^k * (outProd I y * outProd I p)) / (b:ℝ)^(2*k) := by
  have expand (T : Fin k → Fin b) : score J T y p^(2*k) =
      (∑ I : Fin (2*k) → Fin b, (∏ l, keep (J (I l)) T) *
        (outProd I y * outProd I p)) / (b:ℝ)^(2*k) := by
    unfold score outProd
    rw [div_pow]
    have h := Fintype.prod_sum (fun _ : Fin (2*k) => fun i : Fin b =>
      keep (J i) T * sign (y i) * sign (p i))
    simp only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, mul_assoc] at h
    simpa only [mul_assoc] using congrArg (fun v : ℝ => v/(b:ℝ)^(2*k)) h
  unfold test
  simp_rw [expand]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_joint_keep]
  simp only [sum_mul]
  apply sum_congr rfl
  intros
  ring

def mass (F : Word (2*b) → Word b → ℝ) :=
  (∑ x, ∑ p ∈ primes b, if p ∣ value x then F x (bits b p) else 0) / (2:ℝ)^(2*b)

def centered (F : Word (2*b) → Word b → ℝ) :=
  (∑ x, ∑ p ∈ primes b, F x (bits b p) *
    ((if p ∣ value x then (1:ℝ) else 0) - 1/(p:ℝ))) / (2:ℝ)^(2*b)

/-- Expand before applying the cell estimate: the free set is determined
by the moment tuple, not by the sampled input. -/
theorem centered_expand (k : ℕ) (J : Fin b → Finset (Fin b)) (y : Word (2*b) → Word b) :
    centered (fun x => test k J (y x)) =
      (∑ I : Fin (2*k) → Fin b, (((free J I).card:ℝ)/b)^k *
        discrepancy b (fun x => outProd I (y x)) (fun p => outProd I (bits b p))) /
          (b:ℝ)^(2*k) := by
  unfold centered discrepancy
  simp_rw [test_expand]
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  rw [sum_comm (t := (univ : Finset (Word (2*b))))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := (primes b))]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro p _
  ring

def Cells (b : ℕ) (C : ℝ) : Prop :=
  ∀ (S : Finset (Fin b)) (f : Word (2*b) → ℝ) (g : ℕ → ℝ),
  (∀ x, |f x| ≤ 1) → (∀ p ∈ primes b, |g p| ≤ 1) →
  (∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → f x = f y) →
  |discrepancy b f g| ≤ C*b^2*γ^S.card

def Decay : ℝ := -log γ

theorem decay_pos : 0 < Decay := neg_pos.mpr (log_neg gamma_pos gamma_lt_one)

theorem centered_le {C : ℝ} (hc : 0 < C) (cells : Cells b C) (hb : 0 < b) (hk : 0 < k)
    (J : Fin b → Finset (Fin b)) (y : Word (2*b) → Word b)
    (dep : ∀ i x z, (∀ j, j ∉ (J i)ᶜ.image evenPos → x j = z j) → y x i = y z i) :
    centered (fun x => test k J (y x)) ≤ C*b^2 * ((k:ℝ)/(Decay*b))^k := by
  rw [centered_expand, div_le_iff₀ (by positivity), mul_comm _ ((b:ℝ)^(2*k))]
  have card : Fintype.card (Fin (2*k) → Fin b) = b^(2*k) := by simp
  have count : (b:ℝ)^(2*k) = ((univ : Finset (Fin (2*k) → Fin b)).card:ℝ) := by
    rw [card_univ, card, Nat.cast_pow]
  rw [count, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro I _
  have point := cells (free J I) (fun x => outProd I (y x)) (fun p => outProd I (bits b p))
    (fun _ => (abs_outProd ..).le) (fun _ _ => (abs_outProd ..).le) (by
      intro x z h
      apply prod_congr rfl
      intro l _
      apply congrArg sign
      apply dep
      intro i hi
      apply h
      apply mt _ hi
      apply image_mono
      intro d hd
      have hn : ∀ l, d ∉ J (I l) := (mem_filter.mp hd).2
      exact mem_compl.mpr (hn l))
  have dr := damp decay_pos (show γ = exp (-Decay) by simp [Decay, exp_log gamma_pos])
    hb hk (free J I).card
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans point) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left dr (by positivity)

theorem mass_bound {C : ℝ} (hc : 0 < C) (cells : Cells b C) (hb : 21 ≤ b) (hk : 0 < k)
    (J : Fin b → Finset (Fin b)) (y : Word (2*b) → Word b)
    (dep : ∀ i x z, (∀ j, j ∉ (J i)ᶜ.image evenPos → x j = z j) → y x i = y z i) :
    mass (fun x => test k J (y x)) ≤
      2 * (2*(k:ℝ)/b)^k + C*b^2 * ((k:ℝ)/(Decay*b))^k := by
  have bp : 0 < b := by omega
  let F := fun x => test k J (y x)
  have split : mass F = (∑ x, ∑ p ∈ primes b, F x (bits b p) / p) / (2:ℝ)^(2*b) +
      centered F := by
    unfold mass centered
    rw [← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> ring
  rw [split]
  apply add_le_add _ (centered_le hc cells bp hk J y dep)
  rw [div_le_iff₀ (by positivity), mul_comm _ ((2:ℝ)^(2*b))]
  have count : (2:ℝ)^(2*b) = ((univ : Finset (Word (2*b))).card:ℝ) := by
    rw [card_univ, card_word, Nat.cast_pow, Nat.cast_ofNat]
  rw [count, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => (majorize hb _ (test_nonneg J (y x))).trans
    (mul_le_mul_of_nonneg_left (test_uniform bp J (y x)) (by norm_num))

/-- A union over complete predictors. No input is conditioned on its summary. -/
theorem all_summaries {r : ℕ} {A B : ℝ} (hb : 21 ≤ b) (ha : 0 < A)
    (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b)
    (F : Word r → Word (2*b) → Word b → ℝ)
    (hn : ∀ s x p, 0 ≤ F s x p)
    (hp : ∀ s x p, agrees δ (y s x) p → A ≤ F s x p)
    (hm : ∀ s, mass (F s) ≤ B) :
    success b (fun x p => agrees δ (y (H x) x) p) ≤
      72*(b:ℝ)^2 * ((2:ℝ)^r * (B / A)) := by
  let G := fun x p => (∑ s, F s x p) / A
  have pass (x p) (h : agrees δ (y (H x) x) p) : 1 ≤ G x p := by
    exact (one_le_div ha).mpr ((hp _ _ _ h).trans
      (single_le_sum (f := fun s => F s x p) (fun s _ => hn _ _ _) (mem_univ _)))
  refine (success_le hb _ G (fun x p =>
    div_nonneg (sum_nonneg fun s _ => hn _ _ _) ha.le) pass).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have id : mass G = ∑ s, mass (F s) / A := by
    unfold mass G
    have aux (x : Word (2*b)) (p : ℕ) :
        (if p ∣ value x then (∑ s, F s x (bits b p))/A else 0) =
          ∑ s, (if p ∣ value x then F s x (bits b p) else 0) / A := by
      split <;> simp [div_eq_mul_inv, sum_mul, *]
    simp_rw [aux]
    simp only [div_eq_mul_inv, sum_mul]
    rw [sum_comm (s := (univ : Finset (Word r)))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := primes b)]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro p _
    ring
  change mass G ≤ _
  rw [id]
  refine (sum_le_sum (s := univ) (fun s _ => div_le_div_of_nonneg_right (hm s) ha.le)).trans_eq ?_
  rw [sum_const, card_univ, card_word, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Survival is at least `exp(-2kt/b)` in the half-width range. -/
theorem survival (hb : 0 < b) (ht : 2*t ≤ b) (k : ℕ) :
    exp (-2*(k:ℝ)*t/b) ≤ (1-(t:ℝ)/b)^k := by
  have bp : (0:ℝ) < b := by positivity
  have htb : 2*(t:ℝ) ≤ b := by exact_mod_cast ht
  let z := (t:ℝ)/b
  have small : z ≤ 1/2 := by unfold z; rw [div_le_iff₀ bp]; linarith
  have zn : 0 ≤ z := by unfold z; positivity
  have pos : 0 < 1-z := by linarith
  have hl : -(2*z) ≤ log (1-z) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [log_inv] at h
    have hi : (1-z)⁻¹ ≤ 1+2*z := by
      rw [inv_le_iff_one_le_mul₀ pos]
      nlinarith
    linarith
  rw [show -2*(k:ℝ)*t/b = k * (-(2*z)) by unfold z; ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le ((le_log_iff_exp_le pos).mp hl) _

def price : ℝ := 2 + 1/Decay

theorem price_pos : 0 < price := by unfold price; have := decay_pos; positivity

/-- The finite weighted moment bound, with no distributional assumptions
after the summary is observed. -/
theorem finite_bound {C : ℝ} (hc : 0 < C) (cells : Cells b C)
    (hb : 21 ≤ b) (hk : 0 < k) (ht : 2*t ≤ b) (hd : 0 < δ)
    {r : ℕ} (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b)
    (hy : ∀ s, RawReads t (y s)) :
    success b (fun x p => agrees δ (y (H x) x) p) ≤
      72*(b:ℝ)^2 * ((2:ℝ)^r * ((2+C*b^2) *
        (price/(2*δ)^2 * (k/b : ℝ) * exp (4*k*t/b))^k)) := by
  have bp : 0 < b := by omega
  have br : (0:ℝ) < b := by positivity
  have ht' : t ≤ b := by omega
  have pd := decay_pos
  have pp := price_pos
  choose J size dep using fun s => pad ht' (y s) (hy s)
  let A := (2*δ*exp (-2*(k:ℝ)*t/b))^(2*k)
  let B := (2+C*b^2)*(price*((k:ℝ)/b))^k
  have bound (s) : mass (fun x => test k (J s) (y s x)) ≤ B := by
    refine (mass_bound hc cells hb hk (J s) (y s) (dep s)).trans ?_
    unfold B
    rw [add_mul]
    have h1 : 2 ≤ price := le_add_of_nonneg_right (by positivity)
    have h2 : 1/Decay ≤ price := le_add_of_nonneg_left (by norm_num)
    rw [mul_div_assoc (2:ℝ), show (k:ℝ)/(Decay*b) = 1/Decay * (k/b : ℝ) by field_simp]
    gcongr
  have pass (s x p) (h : agrees δ (y s x) p) : A ≤ test k (J s) (y s x) p := by
    refine le_trans ?_ (test_pass bp ht' hd (J s) (size s) (y s x) p h)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (survival bp ht k) (by positivity)) _
  refine (all_summaries hb (show 0 < A by unfold A; positivity) H y
    (fun s x => test k (J s) (y s x)) (fun _ _ _ => test_nonneg ..) pass bound).trans_eq ?_
  have id : B/A = (2+C*b^2) * (price/(2*δ)^2 * (k/b : ℝ) * exp (4*k*t/b))^k := by
    unfold A B
    rw [pow_mul, mul_div_assoc, ← div_pow]
    have e : exp (4*(k:ℝ)*t/b) = (exp (-2*(k:ℝ)*t/b)^2)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg]
      congr 1
      push_cast
      ring
    rw [e]
    congr 2
    rw [mul_pow]
    ring
  rw [id]

/-- Choose a moment order with a power-saving bracket, including bounded t. -/
theorem choose_moment {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (ha' : a ≤ 1/32) (hD' : 4*D*a ≤ 1)
    (hb : 0 < b) (ht : 1 ≤ t) (hscale : 1 ≤ scale a b t) :
    ∃ k : ℕ, 0 < k ∧ (D*((k:ℝ)/b)*exp (4*k*t/b))^k ≤
      exp (-(a/20)*b/t * log ((t:ℝ)+2)^2) := by
  let z := (t:ℝ)+4
  let L := log z
  let k := ⌊scale a b t⌋₊ + 1
  have bp : (0:ℝ) < b := by positivity
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tp' : (0:ℝ) < t := by linarith
  have zp : 0 < z := by unfold z; positivity
  have lp : 0 < L := log_pos (by unfold z; linarith)
  have low : a*b*L/z ≤ k := by
    simpa only [k, Nat.cast_add, Nat.cast_one, scale, z, L] using (Nat.lt_floor_add_one (scale a b t)).le
  have top : (k:ℝ) ≤ 2*(a*b*L/z) := by
    have hf := Nat.floor_le (show 0 ≤ scale a b t by linarith)
    change (k:ℝ) ≤ 2 * scale a b t
    unfold k
    push_cast
    linarith
  have kbound : (k:ℝ)/b ≤ 2*a*L/z := by
    field_simp at top ⊢
    linarith
  have time : 4*(k:ℝ)*t/b ≤ L/4 := by
    calc
      _ = 4 * ((k:ℝ)/b) * t := by ring
      _ ≤ 4 * (2*a*L/z) * z := by
        have tz : (t:ℝ) ≤ z := by unfold z; linarith
        gcongr
      _ = 8*a*L := by field_simp; ring
      _ ≤ _ := by nlinarith
  have cost : D*((k:ℝ)/b) ≤ exp (-(L/2)) := by
    have logbound : L ≤ 2*exp (L/2) := by linarith [add_one_le_exp (L/2)]
    calc
      _ ≤ D*(2*a*(2*exp (L/2))/z) := by
        apply mul_le_mul_of_nonneg_left (kbound.trans _) hD.le
        gcongr
      _ = (4*D*a) * (exp (L/2)/z) := by ring
      _ ≤ exp (L/2)/z := mul_le_of_le_one_left (by positivity) hD'
      _ = _ := by
        rw [show -(L/2) = L/2-L by ring, exp_sub, show exp L = z from exp_log zp]
  have one : D*((k:ℝ)/b)*exp (4*k*t/b) ≤ exp (-(L/4)) := by
    refine (mul_le_mul cost (exp_le_exp.mpr time) (exp_pos _).le (exp_pos _).le).trans_eq ?_
    rw [← exp_add]; congr 1; ring
  refine ⟨k, Nat.succ_pos _, (pow_le_pow_left₀ (by positivity) one k).trans ?_⟩
  rw [← exp_nat_mul, exp_le_exp]
  have lower : a*b*L^2/z ≤ k*L := by
    simpa only [div_mul_eq_mul_div, mul_assoc, sq] using mul_le_mul_of_nonneg_right low lp.le
  have tz : z ≤ 5*t := by unfold z; linarith
  have big : log ((t:ℝ)+2)^2 ≤ L^2 :=
    pow_le_pow_left₀ (log_nonneg (by linarith))
      (log_le_log (by positivity) (by unfold z; linarith)) _
  have ratio : a*b*log ((t:ℝ)+2)^2/(5*t) ≤ a*b*L^2/z := by gcongr
  have h := ratio.trans lower
  field_simp at h ⊢
  linarith

end Raw

open Raw

/-- Theorem 2a: many output positions may share an arbitrary summary,
but local nonadaptive reads alone leave an exponentially small upper bound. -/
theorem raw_tradeoff (hc : CellBound) {δ : ℝ} (hd : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ t r : ℕ, 1 ≤ t → 2*t ≤ b →
      ∀ (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b),
      (∀ s, RawReads t (y s)) → success b (fun x p => agrees δ (y (H x) x) p) ≤
        C*(b:ℝ)^4*2^r*exp (-c*b/t * log ((t:ℝ)+2)^2) := by
  obtain ⟨C, hC, cells⟩ := hc
  let D := price/(2*δ)^2
  let a := min (1/32) (1/(4*D))
  have hD : 0 < D := div_pos price_pos (by positivity)
  have ha : 0 < a := by unfold a; positivity
  have lim : 4*D*a ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 4*D)]
    exact min_le_right _ _
  refine ⟨a/20, 72*(2+C), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 21, scale_large ha] with b hb hs
  intro t r ht htb H y hy
  obtain ⟨k,hk,hk'⟩ := choose_moment ha hD (min_le_left _ _) lim (by omega : 0 < b) ht (hs t htb)
  refine (finite_bound hC (cells b hb) hb hk htb hd H y hy).trans ?_
  have br : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have coef : 2+C*b^2 ≤ (2+C)*b^2 := by nlinarith
  change 72*(b:ℝ)^2 * ((2:ℝ)^r * ((2+C*b^2) * (D*((k:ℝ)/b)*exp (4*k*t/b))^k)) ≤ _
  calc
    _ ≤ 72*(b:ℝ)^2 * ((2:ℝ)^r * (((2+C)*b^2) *
          exp (-(a/20)*b/t * log ((t:ℝ)+2)^2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul coef hk' (by positivity) (by positivity)
    _ = _ := by ring

/-- With inverse-polynomial success, the shared summary must supply
order `(b/t) log²(t+2)` bits up to the additive logarithmic loss. -/
theorem raw_summary_lower (hc : CellBound) {δ : ℝ} (hd : 0 < δ) (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ t r : ℕ, 1 ≤ t → 2*t ≤ b →
      ∀ (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b),
      (∀ s, RawReads t (y s)) →
      1 / (b:ℝ)^d ≤ success b (fun x p => agrees δ (y (H x) x) p) →
      c*b/t * log ((t:ℝ)+2)^2 - C*log b ≤ (r:ℝ) := by
  obtain ⟨c, A, pc, pa, bound⟩ := raw_tradeoff hc hd
  refine ⟨c, d+5, pc, by positivity, ?_⟩
  filter_upwards [bound, eventually_ge_atTop 1, eventually_ge_atTop ⌈A⌉₊] with b hb hb' hb''
  intro t r ht htb H y hy prob
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have l := log_le_log (show 0 < 1 / (b:ℝ)^d by positivity)
    (prob.trans (hb t r ht htb H y hy))
  rw [log_div (by norm_num) (by positivity), log_one, log_pow,
    log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by positivity) (by positivity),
    log_mul pa.ne' (by positivity), log_pow, log_pow] at l
  have la := log_le_log pa (Nat.ceil_le.mp hb'')
  have lr := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num))
    (Nat.cast_nonneg (α:=ℝ) r)
  push_cast at l
  rw [neg_mul, neg_div, neg_mul] at l
  linarith only [l, la, lr]

#print axioms raw_summary_lower
#print axioms Raw.test_pass
#print axioms Raw.test_expand
#print axioms Raw.mass_bound
#print axioms Raw.finite_bound
#print axioms raw_tradeoff
end
end SharedSummaries
