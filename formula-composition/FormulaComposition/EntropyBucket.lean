module

public import FormulaComposition.EntropyLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β : Type} {k u : ℕ}

/-- The log loss under each finite pigeonhole step is at most the log of
the number of labels, even for a source of exponentially small density. -/
theorem bucket [Fintype α] {s : Finset Ω} (hs : s.Nonempty) (f : Ω → α) :
    ∃ a, (fiber s f a).Nonempty ∧ log s.card - log (Fintype.card α) ≤ log (fiber s f a).card := by
  have hk : (s.image f).Nonempty := hs.image f
  obtain ⟨a,ha,hm⟩ := exists_max_image (s.image f) (fun a => (fiber s f a).card) hk
  have hp : (fiber s f a).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨_,mem_fiber.mpr ⟨hx,rfl⟩⟩
  have h1 : ∀ b ∈ s.image f, ((fiber s f b).card : ℝ) ≤ (fiber s f a).card :=
    fun b hb => Nat.cast_le.mpr (hm b hb)
  have hh := sum_le_sum h1
  rw [fiber_mass,sum_const,nsmul_eq_mul] at hh
  have hi := hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity))
  have h0 : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have h2 := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hs)) hi
  rw [log_mul h0.ne' (Nat.cast_pos.mpr (card_pos.mpr hp) : 0 < ((fiber s f a).card : ℝ)).ne'] at h2
  exact ⟨a,hp,by linarith⟩

theorem pigeon [Fintype α] [Nonempty α] {s : Finset Ω} (hs : s.Nonempty) (P : α → Ω → Prop)
    (hp : ∀ x ∈ s, ∃ a, P a x) :
    ∃ (t : Finset Ω) (a : α), t.Nonempty ∧ t ⊆ s ∧ (∀ x ∈ t, P a x) ∧
      log s.card - log (Fintype.card α) ≤ log t.card := by
  choose! f hf using hp
  obtain ⟨a,ha,hh⟩ := bucket hs f
  refine ⟨_,a,ha,fun x hx => (mem_fiber.mp hx).1,?_,hh⟩
  intro x hx
  rw [← (mem_fiber.mp hx).2]; exact hf x (mem_fiber.mp hx).1

theorem prob_log {s : Finset (Tables k (Bits u))} {r : ℝ}
    (hs : exp (-r * info u) < (s.card : ℝ) / Fintype.card (Tables k (Bits u))) :
    s.Nonempty ∧ ((k : ℝ) - r) * info u < log s.card := by
  rw [show (Fintype.card (Tables k (Bits u)) : ℝ) = exp (k * info u) by
    simpa [Tables, Bits] using table_count k u, lt_div_iff₀ (exp_pos _),← exp_add] at hs
  have hp := lt_trans (exp_pos _) hs
  rw [show -r * info u + k * info u = ((k : ℝ) - r) * info u by ring] at hs
  exact ⟨card_pos.mp (Nat.cast_pos.mp hp),(lt_log_iff_exp_lt hp).mpr hs⟩

theorem bits_info (u : ℕ) : info u = (Fintype.card (Bits u) : ℝ) * log 2 := by
  simp [info,Bits,mul_comm]

theorem bits_volume (s : Finset Ω) (u : ℕ) : (s.card : ℝ) * info u = volume s (Bits u) * log 2 := by
  rw [bits_info,volume,mul_assoc]

theorem large_eventually : ∀ᶠ u : ℕ in atTop, Large (Bits u) := by
  filter_upwards [linear_info (10^344) (by norm_num : (0:ℝ) < 1),eventually_cast 1] with u hu h1
  have hn := one_le_pow₀ (n := u) (show (1:ℝ) ≤ 2 by norm_num)
  have hh := log_le_log (by positivity : 0 < (1:ℝ) + 2^u*2)
    (by linarith : (1:ℝ) + 2^u*2 ≤ 3 * 2^u)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hh
  have h2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) u)
  have h3 := mul_le_mul_of_nonneg_right log_two_lt_d9.le (show 0 ≤ (2:ℝ)^u by positivity)
  unfold Large; simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  unfold info at hu
  rw [show (10:ℝ)^344 = 10^172 * 10^172 from pow_add _ 172 172] at hu
  rw [show (10:ℝ)^300 = 10^150 * 10^150 from pow_add _ 150 150]
  norm_num at hu ⊢
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

def Price (r : ℝ) (P : Piece k u) := ∃ n : ℕ, Can n P ∧ n * price k u ≤ r

def menu (k u : ℕ) (r : ℝ) := pieces k u ⌊r / price k u⌋₊

theorem Price.mem {P : Piece k u} {r : ℝ} (h : Price r P) : P ∈ menu k u r := by
  obtain ⟨n,⟨t,ht,he⟩,hn⟩ := h
  have hh := Nat.le_floor ((le_div_iff₀ (price_pos k u)).mpr hn)
  exact Can.mem ⟨t,ht.trans (Nat.add_le_add_right hh 1),he⟩

theorem menu_le {r : ℝ} (k u : ℕ) (hr : 0 ≤ r) :
    ((menu k u r).card : ℝ) ≤ exp (r * info u + log (alpha k u)) := by
  have hi := pieces_card k u ⌊r / price k u⌋₊
  rw [alpha_count] at hi
  exact hi.trans (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (price_pos k u)).mp (Nat.floor_le (div_nonneg hr (price_pos k u).le)))
    (info_pos u).le) le_rfl))

theorem price_H {r : ℝ} (s : Finset Ω) (P : Ω → Piece k u) (hr : 0 ≤ r)
    (hP : ∀ x ∈ s, Price r (P x)) :
    H s P ≤ s.card * (r * info u + log (alpha k u)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp [H]
  have hp : 0 < ((menu k u r).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,(hP x hx).mem⟩)
  exact (H_range s P _ (fun x hx => (hP x hx).mem)).trans
    (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mpr (menu_le k u hr)) (by positivity))

theorem price_point {r : ℝ} (s : Finset Ω) (P : Ω → Piece k u) (hr : 0 ≤ r)
    (hP : ∀ x ∈ s, Price r (P x)) (F : Piece k u → β) {e : ℝ}
    (he : log (alpha k u) ≤ e * info u) :
    H s (fun x => F (P x)) ≤ (r + e) * volume s (Bits u) * log 2 := by
  have hf : Knows s P (fun x => F (P x)) := fun _ _ _ _ he => congrArg F he
  have hh := hf.le.trans (price_H s P hr hP)
  linarith [bits_volume s u,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s.card),
    congrArg (fun v => (r+e)*v) (bits_volume s u)]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.pigeon
#print axioms FormulaComposition.Entropy.price_point
