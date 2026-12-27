module

public import FormulaComposition.EntropyBucket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {u : ℕ}

abbrev Source (u : ℕ) := Tables 3 (Bits u)

abbrev Ticket (u : ℕ) := Piece 3 u × Plan 3 u (u^2)

def tickets (u : ℕ) : Finset (Ticket u) := menu 3 u (2+1/10^12) ×ˢ univ

def key (i : Fin 3) (R : Source u) := R i

def ticketKey (i : Fin 3) (z : Ticket u) := recover z.1 z.2 i

def room (i : Fin 3) (z : Row (Bits u)) := fiber (tickets u) (ticketKey i) z

/-- Both children use this same restricted alphabet. Its cardinal, unlike
conditional entropy, remains an upper bound after *any* further conditioning. -/
theorem room_mem {P : Piece 3 u} {R : Source u} {i : Fin 3}
    (hp : Price (2+1/10^12) P) (hi : Pins (u^2) R P i) : P ∈ (room i (R i)).image Prod.fst := by
  have hex : ExceptRows (u^2) R P (univ.erase i) := by
    intro j hj; simp at hj; subst j; exact hi
  obtain ⟨w,hw⟩ := plan_exists hex
  exact mem_image.mpr ⟨(P,w),mem_fiber.mpr ⟨mem_product.mpr ⟨hp.mem,mem_univ _⟩,hw i (by simp)⟩,rfl⟩

theorem tickets_eventually : ∀ᶠ u : ℕ in atTop,
    ((tickets u).card : ℝ) ≤ exp ((2+3/10^12) * info u) := by
  filter_upwards [log_alpha_small 3 (by norm_num : (0:ℝ) < 1/10^12),
    transcript_small 3 (by norm_num : (0:ℝ) < 1/10^12)] with u hh ht
  rw [tickets,card_product,card_univ,Nat.cast_mul]
  refine (mul_le_mul (menu_le 3 u (by norm_num : (0:ℝ) ≤ 2+1/10^12)) (plan_count 3 u (u^2))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,exp_le_exp]; linarith

theorem row_card (u : ℕ) : (Fintype.card (Row (Bits u)) : ℝ) = exp (info u) := by
  simpa [Row,Bits] using table_count 1 u

theorem fiber_two (s : Finset (Source u)) (i : Fin 3) (z : Row (Bits u)) :
    ((fiber s (key i) z).card : ℝ) ≤ exp (2 * info u) := by
  let J := univ.erase i
  have hJ : J.card = 2 := by simp [J]
  have hh := erase_fiber s J (fun j => if j = i then z else fun _ => false)
  rw [hJ,table_count] at hh
  norm_num only [Nat.cast_ofNat] at hh
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
  intro R hR
  obtain ⟨hs,he⟩ := mem_fiber.mp hR
  refine mem_fiber.mpr ⟨hs,?_⟩
  funext j
  by_cases h : j = i
  · subst j; simpa [eraseKey,J,key] using he
  simp [eraseKey,J,h]

/-- A short alphabet condition costs only the exceptional large fibers:
`|s| ≤ e^I L + e^(2I) |tickets|/M` if every key either occurs at most
`L` times or has at least `M` tickets. -/
theorem price_selection (s : Finset (Source u)) (i : Fin 3) (l m : ℝ)
    (h : ∀ z, ((fiber s (key i) z).card : ℝ) ≤ exp l ∨ exp m ≤ (room i z).card) :
    (s.card : ℝ) ≤ exp (info u + l) + exp (2 * info u - m) * (tickets u).card := by
  have hh (z : Row (Bits u)) (_ : z ∈ univ) : ((fiber s (key i) z).card : ℝ) ≤
      exp l + exp (2 * info u - m) * ((room i z).card : ℝ) := by
    rcases h z with h1 | h2
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    apply le_add_of_nonneg_of_le (exp_pos _).le
    refine (fiber_two s i z).trans ?_
    have he := mul_le_mul_of_nonneg_left h2 (exp_pos (2 * info u - m)).le
    rwa [← exp_add,sub_add_cancel] at he
  have hi := sum_le_sum hh
  rw [fiber_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,row_card,← exp_add,← mul_sum] at hi
  unfold room at hi
  rw [fiber_sum] at hi; exact hi

theorem select_fiber (s : Finset (Source u)) (i : Fin 3) (hs : (3-1/10^13) * info u < log s.card)
    (ht : ((tickets u).card : ℝ) ≤ exp ((2+3/10^12) * info u))
    (hl : log 2 ≤ 1/10^13 * info u) :
    ∃ z, (fiber s (key i) z).Nonempty ∧ (2-1/10^12)*info u < log (fiber s (key i) z).card ∧
      ((room i z).card : ℝ) ≤ exp ((1+1/10^10) * info u) := by
  by_contra! hn
  have hi := info_pos u
  have hh := price_selection s i ((2-1/10^12)*info u) ((1+1/10^10)*info u) (by
    intro z
    by_cases h : ((fiber s (key i) z).card : ℝ) ≤ exp ((2-1/10^12)*info u)
    · exact .inl h
    have he := lt_of_not_ge h
    have hp := (exp_pos _).trans he
    exact .inr (hn z (card_pos.mp (Nat.cast_pos.mp hp)) ((lt_log_iff_exp_lt hp).mpr he)).le)
  have hh' := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
  rw [← exp_add] at hh'
  have h0 : (0:ℝ) < s.card := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hs
    linarith
  rw [lt_log_iff_exp_lt h0] at hs
  apply (not_le.mpr hs)
  refine hh'.trans (le_trans (b := 2 * exp ((3-1/10^12)*info u)) ?_ ?_)
  · rw [two_mul (exp _)]
    apply add_le_add <;> rw [exp_le_exp] <;> linarith
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]; linarith

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.select_fiber
