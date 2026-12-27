module

public import FormulaComposition.EntropyLedger
public import FormulaComposition.EntropyPaint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype ι] [Nonempty ι]

/-- All entropies below are measured in nats. `volume` is the normalizing
factor (number of samples times the length of one table). -/
def volume (s : Finset Ω) (ι : Type) [Fintype ι] := (s.card : ℝ) * Fintype.card ι

omit [Nonempty ι] in
theorem volume_nn (s : Finset Ω) (ι : Type) [Fintype ι] : 0 ≤ volume s ι := by
  unfold volume; positivity

theorem volume_pos (ι : Type) [Fintype ι] [Nonempty ι] {s : Finset Ω} (hs : s.Nonempty) : 0 < volume s ι :=
  mul_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_pos.mpr Fintype.card_pos)

def Large (ι : Type) [Fintype ι] :=
  (10:ℝ)^300 * log (1 + Fintype.card ι * 2) ≤ Fintype.card ι / 10^40

abbrev Data (ι : Type) := ι → ι → Bool

def line (T : Data ι) (j : ι) (b : Bool) : Row ι := fun i => xor (T i j) b

def Recover (T : Data ι) (X : Row ι) (ε : ℝ) :=
  ∃ j b, prob (fun i => X i ≠ line T j b i) ≤ ε

theorem line_price (h : Large ι) : log (Fintype.card (ι × Bool)) ≤ Fintype.card ι / (10:ℝ)^40 := by
  have hp : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hl := log_le_log (by positivity : 0 < (Fintype.card ι : ℝ) * 2)
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  unfold Large at h
  exact hl.trans ((le_mul_of_one_le_left (log_nonneg (by linarith))
    (one_le_pow₀ (show (1 : ℝ) ≤ 10 by norm_num))).trans h)

theorem choose_line (s : Finset Ω) (f : Ω → α) (X : Ω → Row ι) (h : Large ι)
    (D : α → ι × Bool → Row ι) {ε : ℝ}
    (hx : ∀ x ∈ s, ∃ p, prob (fun i => X x i ≠ D (f x) p i) ≤ ε) :
    cost s f X ≤ (1/10^38 + 200 * ε) * volume s ι := by
  have ha (x : Ω) : ∃ p, x ∈ s → prob (fun i => X x i ≠ D (f x) p i) ≤ ε := by
    by_cases h' : x ∈ s
    · obtain ⟨p,hp⟩ := hx x h'; exact ⟨p,fun _ => hp⟩
    exact ⟨Classical.arbitrary _,fun h'' => (h' h'').elim⟩
  choose p hp using ha
  let Z (x : Ω) := D (f x) (p x)
  have hk : Knows s (join f p) Z := by
    intro x _ y _ hh
    have he : f x = f y := congrArg Prod.fst hh
    have hi : p x = p y := congrArg Prod.snd hh
    simp [Z, he, hi]
  let E (x : Ω) (i : ι) := xor (X x i) (Z x i)
  have he : H s E ≤ (1/10^45 + 200 * ε) * (s.card : ℝ) * Fintype.card ι := by
    have hr (x) (hx : x ∈ s) : mistakes (E x) (fun _ => false) ≤ ε * Fintype.card ι := by
      have hi := hp x hx
      rw [prob_card, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hi
      simpa [mistakes,E,Z] using hi
    simpa only [H_const,zero_add] using H_patch_bound s E (fun _ _ => false) hr
  have hhit : Knows s (join (join f p) E) X := by
    intro x hx y hy heq
    have hZ := hk x hx y hy (congrArg Prod.fst heq)
    have hE : E x = E y := congrArg Prod.snd heq
    funext i
    have hh := congrFun hE i
    simp only [E,hZ] at hh
    cases hz : Z y i <;> simp [hz] at hh <;> exact hh
  have hcost := cost_out hhit
  have hsize := (H_card s p).trans (mul_le_mul_of_nonneg_left (line_price h) (Nat.cast_nonneg _))
  have hi := cost_chain s f (join f p) X
  have hi' := cost_add s f f p
  rw [cost_self] at hi'
  unfold volume
  linarith [cost_lt s f p,cost_lt s (join f p) E, mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

theorem recover_cost (s : Finset Ω) (f : Ω → α) (X : Ω → Row ι) (h : Large ι)
    (T : α → Data ι) {ε : ℝ} (hx : ∀ x ∈ s, Recover (T (f x)) (X x) ε) :
    cost s f X ≤ (1/10^38 + 200 * ε) * volume s ι := by
  apply choose_line s f X h (fun a p => line (T a) p.1 p.2)
  intro x hx'
  obtain ⟨j,b,hj⟩ := hx x hx'
  exact ⟨(j,b),hj⟩

omit [Nonempty ι] in
theorem pick_line (P : ι → Prop) (E : ι → ι → Prop) {p q : ℝ}
    (hp : p ≤ prob P) (hq : 0 ≤ q) (he : avg E < q * p) :
    ∃ j, P j ∧ prob (fun i => E i j) ≤ q := by
  by_contra! hn
  have ht (j : ι) : q * bit (P j) ≤ prob (fun i => E i j) := by
    by_cases h : P j
    · simpa [bit,h] using (hn j h).le
    simpa [bit,h] using prob_nonneg (fun i => E i j)
  have hh := expUnif_mono ht
  rw [expUnif_mul, mean_bit P] at hh
  exact not_le.mpr he ((mul_le_mul_of_nonneg_left hp hq).trans hh)

omit [Fintype ι] [Nonempty ι] in
theorem xor_recover {x y z : Bool} (h : z = xor x y) : x = xor z y := by simp [h]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.choose_line
