module

public import FormulaComposition.CountTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Real Finset Filter
open scoped Classical
noncomputable section

variable {k u : ℕ} {c z : ℝ}

def signTree (a : Tree k u) (x : Input k u) := boolSign (a.eval (flatten x))

def Clean (c z : ℝ) (R : Tables k (Bits u)) := ∀ a b : Tree k u,
  (a.leaves + (b.leaves : ℝ)) * price k u ≤ c →
    |corr R (fun x => signTree a x * signTree b x)| ≤ exp (-z)

def slack (k : ℕ) (c z : ℝ) (m : ℕ) := (k - c) * log 2 - (k : ℝ) * exp (-2 * m) - m * z

private theorem bounded {n : ℕ} (hn : n * price k u ≤ 2 * (k : ℝ)) : n ≤ cap k u := by
  have ha : (2 : ℝ) ≤ alpha k u := by unfold alpha; linarith [show 0 ≤ (k : ℝ) * u by positivity]
  have hh := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ha) (Nat.cast_nonneg (α := ℝ) n)
  rw [price, ← mul_div_assoc, div_le_iff₀ (info_pos u), info] at hn
  have ht : (n : ℝ) ≤ 2 * k * 2 ^ u := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2)); linarith
  unfold cap; exact_mod_cast ht

private def badPair (c z : ℝ) (p : ℕ × ℕ) (R : Tables k (Bits u)) :=
  (p.1 + (p.2 : ℝ)) * price k u ≤ c ∧
    ∃ a b : Tree k u, a.leaves = p.1 ∧ b.leaves = p.2 ∧
      exp (-z) < |corr R (fun x => signTree a x * signTree b x)|

private theorem bucket_tilt (k m : ℕ) (c z : ℝ) (p : ℕ × ℕ) (hu : 1 ≤ u) :
    prob (badPair (k := k) (u := u) c z p) ≤
      exp (2 * log (alpha k u) + k * log 2 - slack k c z m * 2 ^ u) := by
  by_cases h : (p.1 + (p.2 : ℝ)) * price k u ≤ c
  · let I := pieces k u p.1 ×ˢ pieces k u p.2
    let g (v : Piece k u × Piece k u) (x : Input k u) := boolSign (v.1 x false) * boolSign (v.2 x false)
    let P (v : Piece k u × Piece k u) (R : Tables k (Bits u)) := exp (-z) < |corr R (g v)|
    have hb := prob_union I P _ (fun v _ => tilt_tail m z hu (g v) (by simp [g, abs_mul]))
    refine (prob_mono ?_).trans (hb.trans ?_)
    · rintro R ⟨_,a,b,ha,hb,ht⟩
      refine ⟨(sub a, sub b), mem_product.mpr ⟨?_, ?_⟩, ht⟩
      · rw [← ha]; exact (can_sub a).mem
      · rw [← hb]; exact (can_sub b).mem
    · unfold I
      rw [card_product, Nat.cast_mul]
      have ha : 0 < alpha k u := zero_lt_one.trans (alpha_pos k u)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (pieces_card k u p.1)
        (pieces_card k u p.2) (by positivity) (by positivity)) (by positivity)).trans ?_
      rw [alpha_count, alpha_count, ← exp_add, ← exp_add, exp_le_exp]
      have hh := mul_le_mul_of_nonneg_right h (info_pos u).le
      unfold slack; unfold info at *; unfold penalty; linarith
  · have hh : badPair (k := k) (u := u) c z p = fun _ => False := funext fun _ =>
      propext (by simp [badPair, h])
    rw [hh]; simp [prob, expUnif, (exp_pos _).le]

theorem clean_rate (m : ℕ) (hc : c ≤ 2 * k) (hs : 0 < slack k c z m) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) => ¬Clean c z R) ≤
      exp (-(slack k c z m / 2) * 2 ^ u) := by
  let r := slack k c z m / (8 * log 2)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [log_alpha_small k hr, log_cap_small k hr, info_large (k * log 2) hr,
    eventually_ge_atTop 1] with u ha hb hd hu
  let I := range (cap k u + 1) ×ˢ range (cap k u + 1)
  have ht := prob_union I (badPair (k := k) (u := u) c z) _ (fun p _ => bucket_tilt k m c z p hu)
  refine (prob_mono ?_).trans (ht.trans ?_)
  · intro R hR
    unfold Clean at hR; push Not at hR
    obtain ⟨a,b,hp,hh⟩ := hR
    have hn : a.leaves + b.leaves ≤ cap k u := bounded (by rw [Nat.cast_add]; exact hp.trans hc)
    exact ⟨(a.leaves, b.leaves), by simp [I]; omega, hp, a,b,rfl,rfl,hh⟩
  · have hi : (I.card : ℝ) ≤ buckets k (cap k u) := by
      have he : (I.card : ℝ) = ((cap k u : ℝ) + 1) ^ 2 := by simp [I, sq]
      rw [he, buckets]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
    rw [← exp_log (show 0 < buckets k (cap k u) by unfold buckets; positivity), ← exp_add, exp_le_exp]
    have hinfo : r * info u = slack k c z m / 8 * 2 ^ u := by unfold r info; field_simp
    rw [hinfo] at ha hb hd
    linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.clean_rate
