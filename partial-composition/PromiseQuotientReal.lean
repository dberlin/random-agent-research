module

public import PromiseQuotientPanel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {K : Finset (Finset I)} {k : ℕ}

def entropyAt (k r : ℕ) := (k:ℝ) * (r:ℝ)^((k:ℝ)⁻¹)

lemma entropy_pow (hk : 0 < k) (r : ℕ) : (entropyAt k r)^k = (k:ℝ)^k * r := by
  rw [entropyAt,mul_pow,Real.rpow_inv_natCast_pow (by positivity) hk.ne']

lemma entropy_gap (k r : ℕ) : entropyAt k r = 0 ∨ 1 ≤ entropyAt k r := by
  by_cases z : k = 0
  · left; simp [z,entropyAt]
  by_cases a : r = 0
  · left
    rw [entropyAt,a,Nat.cast_zero,Real.zero_rpow (by positivity),mul_zero]
  right
  have kr : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  have rr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
  exact one_le_mul_of_one_le_of_one_le kr (Real.one_le_rpow rr (by positivity))

/-- Literal real maximum of k·R_k^(1/k); the zero-length term is zero,
so the definition also covers an empty alphabet or no active classes. -/
def realPrice (K : Finset (Finset I)) (live : Finset I → Prop) :=
  (range (Fintype.card I+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    (fun k => entropyAt k (representatives K live k).card)

lemma realPrice_gap (K : Finset (Finset I)) (live : Finset I → Prop) :
    realPrice K live = 0 ∨ 1 ≤ realPrice K live := by
  unfold realPrice
  obtain ⟨k,_,e⟩ := exists_mem_eq_sup' (s:=range (Fintype.card I+1))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (fun k => entropyAt k (representatives K live k).card)
  rw [e]
  exact entropy_gap ..

lemma realPrice_le {live : Finset I → Prop} {x : ℝ} (hx : 0 ≤ x) :
    realPrice K live ≤ x ↔ ∀ k : ℕ, 0 < k →
      (k:ℝ)^k * (representatives K live k).card ≤ x^k := by
  constructor
  · intro h k hk
    by_cases le : k ≤ Fintype.card I
    · have point : entropyAt k (representatives K live k).card ≤ realPrice K live :=
        le_sup' (fun j => entropyAt j (representatives K live j).card)
          (mem_range.mpr (Nat.lt_succ_of_le le))
      rw [← entropy_pow hk]
      exact pow_le_pow_left₀ (by unfold entropyAt; positivity) (point.trans h) _
    have empty : representatives K live k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      exact le ((rep_length hs).1 ▸ card_le_univ S)
    rw [empty,card_empty,Nat.cast_zero,mul_zero]
    exact pow_nonneg hx _
  intro h
  refine Finset.sup'_le (s:=range (Fintype.card I+1)) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    (fun k => entropyAt k (representatives K live k).card) ?_
  intro k _
  by_cases zero : k = 0
  · simpa only [zero,entropyAt,Nat.cast_zero,zero_mul] using hx
  have hk := Nat.pos_of_ne_zero zero
  apply le_of_pow_le_pow_left₀ zero hx
  rw [entropy_pow hk]
  exact h k hk

lemma validPrice_iff (K : Finset (Finset I)) (live : Finset I → Prop) (b : ℕ) :
    validPrice K live b ↔ realPrice K live ≤ b := by
  rw [realPrice_le (by positivity : 0 ≤ (b:ℝ))]
  constructor
  · intro v k hk; exact_mod_cast v k hk
  intro v k hk; exact_mod_cast v k hk

theorem panel_eq_ceil (c : Closed K) (live : Finset I → Prop) :
    panelPrice K live = ⌈realPrice K live⌉₊ := by
  apply le_antisymm
  · exact Nat.sInf_le (s:={b | validPrice K live b})
      ((validPrice_iff K live _).mpr (Nat.le_ceil _))
  exact Nat.ceil_le.mpr ((validPrice_iff K live _).mp (valid_panel c live))

theorem remove_rounding (c : Closed K) (live : Finset I → Prop) :
    (panelPrice K live:ℝ) ≤ 2*realPrice K live := by
  rw [panel_eq_ceil c]
  rcases realPrice_gap K live with e|e
  · simp [e]
  linarith only [e,Nat.ceil_lt_add_one (zero_le_one.trans e)]

theorem realPrice_letters (c : Closed K) (live : Finset I → Prop) {V : Finset I}
    (letters : Alphabet K V) : realPrice K live ≤ Real.exp 1 * V.card := by
  rw [realPrice_le (by positivity)]
  exact fun k hk => layer_entropy hk (rep_count c live letters k)

end PartialComposition.PriceQuotient
