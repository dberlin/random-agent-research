module

public import Lemma3
public import Theorem5Statement
public import Circuit

/-! Lemma 3 with the maximum inside the expectation, its small-description
specialization, and the example with `b` whole free addresses. -/

@[expose] public section

namespace SelectiveLookup

open Finset Filter Real
open scoped Classical BigOperators Topology Asymptotics

noncomputable section

/-- The clipped right-hand side of Lemma 3, with description length in nats. -/
def lemma3Bound (k h : ℕ) (ρ D : ℝ) : ℝ :=
  min 1 ((2 : ℝ) ^ ((h : ℝ) / 2) *
    (2 * exp 1 * ρ * (3 + 2 * D / (k : ℝ))) ^ ((k : ℝ) / 2))

section Maximum

variable {I A P : Type*} [Fintype I] [Fintype A] [Fintype P]

/-- All available partitions of the tuple space, with their unique ownership maps.
Both the list and this set are fixed before the table is seen. -/
def listedPartitions (domain : P → Set (I → A)) (h : ℕ) :
    Finset (Finset P × ((I → A) → P)) :=
  univ.filter fun r => IsSelection domain (fun _ => r.1) (fun _ => r.2) h

variable (p : I → A → ℝ) (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
  {h : ℕ} (havail : (listedPartitions domain h).Nonempty)

/-- Best absolute conditional correlation for one table. -/
def partitionMaximum (g : A → Bool) : ℝ :=
  (listedPartitions domain h).sup' havail fun r =>
    |tupleCorr p (fun x => predict (r.2 x) x) g|

/-- A single table-dependent selection attains every pointwise maximum. -/
theorem partitionMaximum_attained :
    ∃ (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P),
      IsSelection domain selected owner h ∧
      ∀ g, partitionMaximum p domain predict havail g =
        |tupleCorr p (fun x => predict (owner g x) x) g| := by
  choose r hr he using fun g : A → Bool =>
    exists_mem_eq_sup' havail
      (fun r => |tupleCorr p (fun x => predict (r.2 x) x) g|)
  have hs (g : A → Bool) : IsSelection domain (fun _ => (r g).1) (fun _ => (r g).2) h :=
    (mem_filter.mp (hr g)).2
  exact ⟨fun g => (r g).1, fun g => (r g).2,
    ⟨fun g => (hs g).mem g, fun g => (hs g).part g, fun g => (hs g).card g⟩, he⟩

/-- Lemma 3, maximizing over the entire finite family separately at each table. -/
theorem lemma3_max [Nonempty I] (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {ρ D : ℝ} (hρ : 0 ≤ ρ) (hload : ∀ a, ∑ i, p i a ≤ ρ)
    (hD : 0 ≤ D) (hP : (Fintype.card P : ℝ) ≤ exp D) :
    (𝔼 g, partitionMaximum p domain predict havail g) ≤ lemma3Bound (Fintype.card I) h ρ D := by
  obtain ⟨selected, owner, sel, hmax⟩ := partitionMaximum_attained p domain predict havail
  simp only [hmax]
  exact lemma3 p hp hs hρ hload domain predict selected owner sel.mem sel.part sel.card hD hP

end Maximum

/-- An absolute choice: `256 e (3 λ + 2 λ) = exp (-2)`. -/
def lemma3Lambda : ℝ := exp (-3) / 1280

theorem lemma3Lambda_pos : 0 < lemma3Lambda := by unfold lemma3Lambda; positivity

/-- Finite threshold for the small-λ consequence. The hypotheses bound the load,
not any individual row's deviation from uniformity. -/
theorem lemma3Bound_small {k h : ℕ} {M ρ D : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hkM : (k : ℝ) ≤ lemma3Lambda * M) (hh : h ≤ k)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 64 * k / M) (hD : 0 ≤ D) (hD' : D ≤ lemma3Lambda * M) :
    lemma3Bound k h ρ D ≤ exp (-(k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase : 2 * (2 * exp 1 * ρ * (3 + 2 * D / k)) ≤ exp (-2) := by
    calc
      _ ≤ 2 * (2 * exp 1 * (64 * k / M) * (3 + 2 * D / k)) := by gcongr
      _ = 256 * exp 1 * ((3 * k + 2 * D) / M) := by field_simp; ring
      _ ≤ 256 * exp 1 * (5 * lemma3Lambda) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hM]
        linarith
      _ = exp (-2) := by
        rw [show (-2 : ℝ) = 1 + (-3) by norm_num, exp_add, lemma3Lambda]
        ring
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 * exp 1 * ρ * (3 + 2 * D / k)) ^ ((k : ℝ) / 2) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by gcongr)) (by positivity)
    _ = (2 * (2 * exp 1 * ρ * (3 + 2 * D / k))) ^ ((k : ℝ) / 2) := by
      exact (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ exp (-2) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = exp (-(k : ℝ)) := by rw [← Real.exp_mul]; congr 1; ring

/-- For `k = o(M)` the same cutoff works simultaneously for every list, every
partition budget `h ≤ k`, and every collection of independent, possibly distinct
row laws of load at most `64 k / M`. No bound on `k² / M` is needed. -/
theorem lemma3_small_lambda (k M : ℕ → ℕ)
    (hsmall : (fun n => (k n : ℝ)) =o[atTop] (fun n => (M n : ℝ))) :
    ∀ᶠ n in atTop, ∀ {I A P : Type*} [Fintype I] [Fintype A] [Fintype P] [Nonempty I],
      Fintype.card I = k n → Fintype.card A = M n →
      ∀ (p : I → A → ℝ) (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
        {h : ℕ} (havail : (listedPartitions domain h).Nonempty) {ρ D : ℝ},
      (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) → (∀ a, ∑ i, p i a ≤ ρ) →
      ρ ≤ 64 * k n / M n → h ≤ k n → D ≤ lemma3Lambda * M n →
      (Fintype.card P : ℝ) ≤ exp D →
      (𝔼 g, partitionMaximum p domain predict havail g) ≤ exp (-(k n : ℝ)) := by
  filter_upwards [hsmall.def lemma3Lambda_pos] with n hn
  intro I A P _ _ _ _ hI hA p domain predict h havail ρ D hp hs hload hρ hh hD hP
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hn
  have hk : 0 < k n := hI ▸ Fintype.card_pos (α := I)
  have hk' : (0 : ℝ) < k n := by exact_mod_cast hk
  have hM : (0 : ℝ) < M n := pos_of_mul_pos_right (hk'.trans_le hn) lemma3Lambda_pos.le
  have ha : Nonempty A := Fintype.card_pos_iff.mp (by rw [hA]; exact_mod_cast hM)
  obtain ⟨a⟩ := ha
  have hρ₀ := (sum_nonneg fun i _ => hp i a).trans (hload a)
  obtain ⟨r, hr⟩ := havail
  have hne : Nonempty P := ⟨r.2 (fun _ => a)⟩
  have hD₀ : 0 ≤ D := by
    rw [← Real.exp_le_exp, exp_zero]
    exact le_trans (by exact_mod_cast Fintype.card_pos (α := P)) hP
  refine (lemma3_max p domain predict ⟨r, hr⟩ hp hs hρ₀ hload hD₀ hP).trans ?_
  rw [hI]
  exact lemma3Bound_small hk hM hn hh hρ₀ hρ hD₀ hD

/-- The numerical Lemma 3 bound itself vanishes at `k = b`, `h = 0`, `ρ = b/M`,
`D = λ M`, `M = 2^b`, for any sufficiently small positive fixed `λ`. -/
theorem lemma3_free_bound_tendsto {c : ℝ} (hc : 0 < c) (hc' : c ≤ lemma3Lambda) :
    Tendsto (fun b : ℕ => lemma3Bound b 0 (b / (2 : ℝ)^b) (c * 2^b)) atTop (𝓝 0) := by
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1 (Real.log_pos one_lt_two)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def lemma3Lambda_pos
  have hexp : Tendsto (fun b : ℕ => exp (-(b : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hexp
  · exact Eventually.of_forall fun b => by unfold lemma3Bound; positivity
  filter_upwards [hsmall, eventually_gt_atTop 0] with b hb hb₀
  have h : |(b : ℝ) ^ 1| ≤ lemma3Lambda * |exp (log 2 * b)| := hb
  rw [pow_one, Nat.abs_cast, abs_of_pos (exp_pos _), mul_comm (log 2), exp_nat_mul,
    exp_log (by norm_num : (0 : ℝ) < 2)] at h
  exact lemma3Bound_small hb₀ (by positivity) h (Nat.zero_le _) (by positivity)
    (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_right hc' (by positivity))

/-- Independent whole free addresses on the actual binary words. -/
def wholeFreeLaw (b : ℕ) (_ : Fin b) (_ : Word b) : ℝ := ((2 : ℝ)^b)⁻¹

theorem wholeFreeLaw_load (b : ℕ) (u : Word b) :
    ∑ i, wholeFreeLaw b i u = b / (2 : ℝ)^b := by
  simp [wholeFreeLaw, div_eq_mul_inv]

/-- The expected optimum also vanishes, even allowing a different list at each
width and a fresh choice from that list after seeing the entire table. -/
theorem lemma3_free_max_tendsto {c : ℝ} (hc : 0 < c) (hc' : c ≤ lemma3Lambda)
    {P : ℕ → Type*} [∀ b, Fintype (P b)]
    (domain : ∀ b, P b → Set (Fin b → Word b))
    (predict : ∀ b, P b → (Fin b → Word b) → Bool)
    (havail : ∀ b, (listedPartitions (domain b) 0).Nonempty)
    (hP : ∀ᶠ b in atTop, (Fintype.card (P b) : ℝ) ≤ exp (c * 2^b)) :
    Tendsto (fun b => 𝔼 g, partitionMaximum (wholeFreeLaw b) (domain b) (predict b)
      (havail b) g) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (lemma3_free_bound_tendsto hc hc')
  · filter_upwards with b
    obtain ⟨_, _, _, he⟩ := partitionMaximum_attained (wholeFreeLaw b) (domain b) (predict b)
      (havail b)
    exact expect_nonneg fun g _ => by rw [he]; exact abs_nonneg _
  filter_upwards [hP, eventually_gt_atTop 0] with b hcard hb
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hs (i : Fin b) : ∑ u, wholeFreeLaw b i u = 1 := by
    simp only [wholeFreeLaw, sum_const, card_univ, Word, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have h := lemma3_max (wholeFreeLaw b) (domain b) (predict b)
    (havail b) (fun _ _ => by unfold wholeFreeLaw; positivity) hs
    (by positivity : 0 ≤ b / (2 : ℝ)^b) (fun u => (wholeFreeLaw_load b u).le) (by positivity) hcard
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  apply expect_congr _ (fun _ _ => rfl)
  congr 1
  exact Subsingleton.elim _ _

#print axioms partitionMaximum_attained
#print axioms lemma3_max
#print axioms lemma3Lambda_pos
#print axioms lemma3Bound_small
#print axioms lemma3_small_lambda
#print axioms lemma3_free_bound_tendsto
#print axioms wholeFreeLaw_load
#print axioms lemma3_free_max_tendsto

end

end SelectiveLookup
