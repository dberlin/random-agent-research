module

public import FormulaComposition.PoorGroups
public import FormulaComposition.BlockRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Real

/-- The exact leaf cutoff, with a real coefficient per table. -/
noncomputable def linearBudget (c : ℝ) (k u : ℕ) : ℝ := c * k * 2 ^ u / logb 2 u

/-- The fixed-size input to the partition argument. -/
def FixedPoor (s : ℕ) (c : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ u₀ : ℕ, ∀ u ≥ u₀,
    prob (Poor (s := s) (u := u) (linearBudget c s u)) ≤ exp (-(a * 2 ^ u))

/-- Exact parity alone suffices: the probability of a constant table is absorbed separately. -/
def FixedParity (s : ℕ) (c : ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ u₀ : ℕ, ∀ u ≥ u₀,
    prob (fun R : Tables s (Bits u) => Easy R (linearBudget c s u)) ≤
      (2 : ℝ) ^ (-α * 2 ^ u)

/-- Failure bounds for exact computation. The first rate and both thresholds for parity
are independent of δ. For each fixed δ, the second experiment samples the tables and
an independent uniform Boolean function on the whole cube, not just a random face. -/
def Growing (C : ℝ) : Prop :=
  (∃ b : ℝ, 0 < b ∧ ∃ k₁ u₁ : ℕ, ∀ k ≥ k₁, ∀ u ≥ u₁,
    prob (fun R : Tables k (Bits u) => Easy R (linearBudget C k u)) ≤
      (2 : ℝ) ^ (-b * k * 2 ^ u)) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ b : ℝ, 0 < b ∧ ∃ k₁ u₁ : ℕ, ∀ k ≥ k₁, ∀ u ≥ u₁,
    prob (fun p : Tables k (Bits u) × (Bits k → Bool) => Computes p.1 p.2 (linearBudget C k u)) ≤
      (2 : ℝ) ^ (-b * k * 2 ^ u) + (2 : ℝ) ^ (-((2 : ℝ) ^ ((1 - δ) * k)))

variable {s k u : ℕ} {c C δ : ℝ}

private theorem pow_threshold (x : ℝ) : ∃ n : ℕ, ∀ u ≥ n, x ≤ (2 : ℝ) ^ u := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, fun u hu => hn.le.trans ((Nat.cast_le.mpr hu).trans ?_)⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := u)).le

theorem FixedParity.poor (hf : FixedParity s c) : FixedPoor s c := by
  obtain ⟨α, hα, u₀, h⟩ := hf
  let a := log 2 * α
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 < a := mul_pos hl hα
  obtain ⟨n, hn⟩ := pow_threshold ((2 * (s : ℝ) + 1) / (min a (log 2) / 2))
  refine ⟨min a (log 2) / 2, by positivity, max u₀ n, fun u hu =>
    poor_bound ha (hn u (le_max_right _ _ |>.trans hu)) ((h u (le_max_left _ _ |>.trans hu)).trans ?_)⟩
  rw [rpow_def_of_pos (by norm_num), exp_le_exp]
  unfold a
  exact le_of_eq (by ring)

private theorem exp_to_two {x : ℝ} (hx : x ≤ 0) : exp x ≤ (2 : ℝ) ^ x := by
  rw [rpow_def_of_pos (by norm_num), exp_le_exp]
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using mul_le_mul_of_nonpos_right hl hx

/-- Use half of δ for the faces. The slack absorbs even the small fixed probability
of parity on a single s-face, giving an absolute second coefficient. -/
private theorem absorb_face {q : ℝ} (hq : 0 < q) (hd : 0 < δ)
    (hk : 2 / ((q / 2) * (log 2 * δ)) ≤ k) :
    exp (-(q / 2) * (2 : ℝ) ^ ((1 - δ / 2) * k)) ≤
      (2 : ℝ) ^ (-((2 : ℝ) ^ ((1 - δ) * k))) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := (div_le_iff₀ (by positivity)).mp hk
  have hz : 1 ≤ q / 2 * (2 : ℝ) ^ (δ / 2 * k) := by
    rw [rpow_def_of_pos (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (log 2 * (δ / 2 * k))) hq.le]
  refine le_trans (exp_le_exp.mpr ?_) (exp_to_two (neg_nonpos.mpr (by positivity)))
  rw [show (1 - δ / 2) * k = δ / 2 * k + (1 - δ) * k by ring,
    rpow_add (by norm_num), neg_mul, ← mul_assoc, neg_le_neg_iff]
  exact le_mul_of_one_le_left (by positivity) hz

private theorem lift_at_delta (hs : 1 ≤ s) (hc : 0 < c) (hC : C < c)
    (hf : FixedPoor s c) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∃ k₁ u₁ : ℕ, ∀ k ≥ k₁, ∀ u ≥ u₁,
      prob (fun R : Tables k (Bits u) => Easy R (linearBudget C k u)) ≤
        (2 : ℝ) ^ (-b * k * 2 ^ u) ∧
      prob (fun p : Tables k (Bits u) × (Bits k → Bool) => Computes p.1 p.2 (linearBudget C k u)) ≤
        (2 : ℝ) ^ (-b * k * 2 ^ u) + (2 : ℝ) ^ (-((2 : ℝ) ^ ((1 - δ) * k))) := by
  obtain ⟨a, ha, u₀, hp⟩ := hf
  let τ := min (δ / 2) ((c - C) / (2 * c))
  have ht : 0 < τ := lt_min (by positivity) (div_pos (sub_pos.mpr hC) (by positivity))
  have htd : τ ≤ δ / 2 := min_le_left _ _
  have ht' : δ / 2 < 1 := by linarith
  have htC : C ≤ c * (1 - τ) := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp
      (show τ ≤ (c - C) / (2 * c) from min_le_right _ _)
    linarith
  let q := 2 / (2 : ℝ) ^ (2 ^ s : ℕ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    unfold q
    apply (div_le_one (by positivity)).mpr
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 2 ^ s from Nat.one_le_two_pow)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (max (6 * (s : ℝ) / τ)
    (max (8 / (q * ((1 - δ / 2) * log 2) ^ 2)) (2 / ((q / 2) * (log 2 * δ)))))
  obtain ⟨n, hn⟩ := pow_threshold (4 * s / (a * τ))
  refine ⟨a * τ / (4 * s), by positivity, k₁, max 2 (max u₀ n), fun k hk u hu => ?_⟩
  obtain ⟨hu₂, hu⟩ := max_le_iff.mp hu
  obtain ⟨hu₀, hun⟩ := max_le_iff.mp hu
  obtain ⟨hk₀, hk'⟩ := max_le_iff.mp (hk₁.le.trans (Nat.cast_le.mpr hk))
  obtain ⟨hkf, hka⟩ := max_le_iff.mp hk'
  obtain ⟨m, r, ⟨E⟩, hr, hm, hface, hgroup⟩ := rounded_groups hs ht (htd.trans_lt ht') hk₀
  have hl : 0 < logb 2 u := logb_pos (by norm_num) (by exact_mod_cast (show 1 < u by omega))
  have hL : 0 ≤ linearBudget c s u := by unfold linearBudget; positivity
  have hsize : linearBudget C k u ≤ r * linearBudget c s u := by
    have hsr : (1 - τ) * k ≤ (r : ℝ) * s := hface.trans (by
      exact_mod_cast Nat.mul_le_mul_right s (Nat.sub_le r 1))
    have hck : C * k ≤ r * (c * s) := by
      linarith [mul_le_mul_of_nonneg_right htC (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_left hsr hc.le]
    unfold linearBudget
    rw [← mul_div_assoc, ← mul_assoc (r : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hck (by positivity)) hl.le
  obtain ⟨h₁, h₂⟩ := partition_lift E hL (hp u hu₀) (by positivity) hr
  have hg := (group_rate hs ht ha (hn u hun) hm hgroup).trans
    (exp_to_two (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity)))
  have hqf := (face_rate hq hq' ht' htd hkf hm hface).trans (absorb_face hq hd hka)
  constructor
  · refine le_trans (prob_mono ?_) (h₁.trans hg)
    rintro R ⟨f, h, he⟩
    exact ⟨f, h.trans hsize, he⟩
  · refine le_trans (prob_mono ?_) (h₂.trans (add_le_add hg hqf))
    rintro p ⟨f, h, he⟩
    exact ⟨f, h.trans hsize, he⟩

/-- Disjoint-block transfer with no upper cutoff on either dimension. -/
theorem growing_of_poor (hs : 1 ≤ s) (hc : 0 < c) (hC : C < c) (hf : FixedPoor s c) :
    Growing C := by
  constructor
  · obtain ⟨b, hb, k₁, u₁, h⟩ := lift_at_delta hs hc hC hf (δ := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨b, hb, k₁, u₁, fun k hk u hu => (h k hk u hu).1⟩
  · intro δ hd hd'
    obtain ⟨b, hb, k₁, u₁, h⟩ := lift_at_delta hs hc hC hf hd hd'
    exact ⟨b, hb, k₁, u₁, fun k hk u hu => (h k hk u hu).2⟩

/-- Lemma 7.2, starting from a fixed-size parity probability, not a face assumption. -/
theorem growing_of_fixed (hs : 2 ≤ s) (hc : 0 < c) (hf : FixedParity s c)
    (ε : ℝ) (hε : 0 < ε) : Growing (c - ε) :=
  growing_of_poor (by omega) hc (sub_lt_self c hε) hf.poor

end FormulaComposition.Blocks

#print axioms FormulaComposition.Blocks.growing_of_poor
#print axioms FormulaComposition.Blocks.growing_of_fixed
