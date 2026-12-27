module

public import FormulaComposition.CountCeiling
public import FormulaComposition.CountThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real Blocks
open scoped Classical
noncomputable section

variable {k m : ℕ} {d a b : ℝ}

/-- Exponential smallness at the table scale. -/
def Rare {k : ℕ} (P : ∀ u, Tables k (Bits u) → Prop) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℕ in atTop, prob (P u) ≤ exp (-c * 2 ^ u)

theorem Rare.union {P Q : ∀ u, Tables k (Bits u) → Prop} (hp : Rare P) (hq : Rare Q) :
    Rare (fun u R => P u R ∨ Q u R) := by
  obtain ⟨a, ha, hp⟩ := hp
  obtain ⟨b, hb, hq⟩ := hq
  let c := min a b / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp, hq, poly_pow (1/c) 0] with u hu hv hw
  rw [pow_zero, mul_one, div_le_iff₀ hc] at hw
  have hh : 2 ≤ exp (c * 2 ^ u) := by linarith [add_one_le_exp (c * 2 ^ u)]
  have h₁ : exp (-a * 2 ^ u) ≤ exp (-(2*c) * 2 ^ u) := by
    apply exp_le_exp.mpr; exact mul_le_mul_of_nonneg_right (by unfold c; linarith [min_le_left a b]) (by positivity)
  have h₂ : exp (-b * 2 ^ u) ≤ exp (-(2*c) * 2 ^ u) := by
    apply exp_le_exp.mpr; exact mul_le_mul_of_nonneg_right (by unfold c; linarith [min_le_right a b]) (by positivity)
  refine (Smooth.prob_split (P := P u) (Q := Q u) (fun _ h => h)).trans
    ((add_le_add (hu.trans h₁) (hv.trans h₂)).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_add]; congr 1; ring

theorem Rare.mono {P Q : ∀ u, Tables k (Bits u) → Prop} (hp : Rare P)
    (h : ∀ᶠ u : ℕ in atTop, ∀ R, Q u R → P u R) : Rare Q := by
  obtain ⟨c,hc,hp⟩ := hp
  refine ⟨c,hc,?_⟩
  filter_upwards [hp,h] with u hu hv
  exact (prob_mono hv).trans hu

theorem dense_rare {K : ℝ} (hK : K ≤ 2*k) (hs : 0 < slack k (K/2) 7 1)
    (hm : 0 < slack k (2*K/3) (15/4) 2) (hl : 0 < slack k (5*K/6) (41/25) m) :
    Rare (k := k) (fun _ R => ¬ Dense K R) := by
  have h1 : Rare (k := k) (fun _ R => ¬ Clean (K/2) 7 R) :=
    ⟨_,by positivity, clean_rate 1 (by linarith) hs⟩
  have h2 : Rare (k := k) (fun _ R => ¬ Clean (2*K/3) (15/4) R) :=
    ⟨_,by positivity, clean_rate 2 (by linarith) hm⟩
  have h3 : Rare (k := k) (fun _ R => ¬ Clean (5*K/6) (41/25) R) :=
    ⟨_,by positivity, clean_rate m (by linarith) hl⟩
  apply (h1.union (h2.union h3)).mono
  exact Eventually.of_forall fun _ _ h => by by_contra! hn; exact h ⟨hn.1,hn.2.1,hn.2.2⟩

theorem moderate (hk : 36 ≤ k) (hd : 0 < d) (h : Room k d m) : FixedParity k (2 + d) := by
  let A := (1+d)*k
  let ε := min (1/2) (min (slack k (A/2) 7 1 / 2) (min (slack k (2*A/3) (15/4) 2 / 2)
    (slack k (5*A/6) (41/25) m / 2)))
  obtain ⟨hd',hs,hm,hl⟩ := h
  have he : 0 < ε := by unfold ε A; positivity
  have hx : ε ≤ 1/2 ∧ ε ≤ slack k (A/2) 7 1 / 2 ∧ ε ≤ slack k (2*A/3) (15/4) 2 / 2 ∧
      ε ≤ slack k (5*A/6) (41/25) m / 2 := by
    simp only [← le_min_iff]; exact le_rfl
  have hu := mul_le_mul_of_nonneg_left log_two_lt_d9.le he.le
  have he' : ε < 1 := by linarith [hx.1]
  have hkp : (36 : ℝ) ≤ k := by exact_mod_cast hk
  have hdk := mul_lt_mul_of_pos_right hd' (show 0 < (k : ℝ) by linarith)
  have hK : A + ε ≤ 2*k := by unfold A; linarith
  have hr : Rare (k := k) (fun _ R => ¬Dense (A+ε) R) := by
    apply dense_rare (m := m) hK
    all_goals
      obtain ⟨_,h1,h2,h3⟩ := hx
      unfold slack at h1 h2 h3 ⊢
      linarith
  have hq : Rare (k := k) (fun _ R => ¬Safe ε R) := by
    have hp : 0 < log 2 := log_pos (by norm_num)
    refine ⟨ε/25 * log 2,by positivity, ?_⟩
    filter_upwards [shield_eventually (by omega : 5 ≤ k) he he'] with u hh
    convert hh using 2; unfold info; ring
  have hh : Rare (k := k) (fun u R => Easy R (linearBudget (2+d) k u)) := by
    apply (hr.union hq).mono
    filter_upwards [price_small k zero_lt_one, eventually_ge_atTop 4,
      size_convert (by omega : 1 ≤ k) ((2+d)*k) (show 0 < ε/4 by positivity)] with u hp hu ht
    rintro R ⟨f, hf, hF⟩
    by_contra! hn
    have hcap : f.leaves ≤ cap k u := by
      have hlow : 2 ≤ logb 2 u := by
        rw [logb, le_div_iff₀ (log_pos (by norm_num))]
        have h4 := log_le_log (by norm_num : (0 : ℝ) < 2^2) (by norm_num; exact hu : (2 : ℝ)^2 ≤ u)
        rw [log_pow] at h4; simpa using h4
      have hp' : (f.leaves : ℝ) ≤ 2 * k * 2 ^ u := by
        refine hf.trans ?_
        unfold linearBudget; rw [div_le_iff₀ (by linarith : 0 < logb 2 u)]
        have hv : (2+d)*k ≤ 2*k * (logb 2 u) := by
          linarith [mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α := ℝ) k)]
        linarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2 : ℝ)^u)]
      unfold cap; exact_mod_cast hp'
    refine ceiling hk (by omega) he he' hd hd' hp hn.2 hn.1 f.toNNF ?_ ?_ ?_
    · rwa [RawFormula.leaves_toNNF]
    · rw [RawFormula.leaves_toNNF]
      exact (mul_le_mul_of_nonneg_right hf (price_pos _ _).le).trans_lt ht
    · intro x; rw [ev, RawFormula.eval_toNNF]; exact hF x
  obtain ⟨a,ha,hh⟩ := hh
  obtain ⟨u₀,hu⟩ := eventually_atTop.mp hh
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨a / log 2, by positivity,u₀,fun u h' => ?_⟩
  rw [← failure_pow, info]
  convert hu u h' using 2; field_simp

/-- The elementary tilted-moment proof covers every grid entry, starting at 36. -/
theorem theorem4_fixed (hk : 36 ≤ k) (hd : 0 < d) (hu : d < deltaMax k) : FixedParity k (2+d) := by
  obtain ⟨m,hm⟩ := room_of_lt hk hu
  exact moderate hk hd hm

theorem theorem4_poor (hk : 36 ≤ k) (hd : 0 < d) (hu : d < deltaMax k) : FixedPoor k (2+d) :=
  (theorem4_fixed hk hd hu).poor

theorem theorem4_growing (ε : ℝ) (he : 0 < ε) : Growing (11/5-ε) := by
  refine Blocks.theorem4_growing ?_ ε he
  intro d hd hd'
  obtain ⟨m,hm⟩ := room_eventually hd'
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop (36 : ℕ)).and hm).exists
  exact ⟨k,hk,moderate hk hd h⟩

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.theorem4_fixed
#print axioms FormulaComposition.Count.theorem4_poor
#print axioms FormulaComposition.Count.theorem4_growing
