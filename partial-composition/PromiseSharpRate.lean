module

public import PromiseSharpCost

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset
open scoped Classical
variable {G : ℕ}

def cut (r : Fin G) := (2:ℝ)^(100*G)/(64*Real.sqrt G*2^r.val)

def counts (r : Fin G) := ⌊cut r⌋₊

lemma cut_large (r : Fin G) : 4 ≤ cut r := by
  have pos : 0 < G := Nat.zero_lt_of_lt r.isLt
  have sq : Real.sqrt G ≤ G := Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast pos))
  have grow : (G:ℝ) ≤ 2^G := by exact_mod_cast (Nat.lt_two_pow_self (n:=G)).le
  rw [cut,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*(64*(2:ℝ)^G*2^r.val) := by gcongr; exact sq.trans grow
    _ = (2:ℝ)^(8+G+r.val) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

lemma scales (h : 0 < G) : Scale (100*G) (counts (G:=G)) := by
  refine ⟨h,by omega,fun r => Nat.le_floor (by norm_num; exact cut_large r),?_⟩
  intro r
  apply Nat.floor_le_of_le
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  unfold cut
  refine div_le_self (by positivity) ?_
  have sq : 1 ≤ Real.sqrt G := Real.one_le_sqrt.mpr (by exact_mod_cast h)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))

lemma charge_floor (r : Fin G) :
    (2:ℝ)^(100*G) ≤ 32000*Real.sqrt G*(2^r.val*(need counts r:ℝ)) := by
  have h : 0 < G := Nat.zero_lt_of_lt r.isLt
  have up : cut r ≤ 500*(need counts r:ℝ) := by
    apply le_trans (Nat.lt_floor_add_one (cut r)).le
    have a : counts r + 1 ≤ 500*need counts r := by unfold need; omega
    exact_mod_cast a
  rw [cut,div_le_iff₀ (by positivity)] at up
  exact up.trans_eq (by ring)

lemma cumulative_floor (h : 0 < G) :
    (2:ℝ)^(100*G)*Real.sqrt G ≤ 32000*((∑ r : Fin G, 2^r.val*need counts r : ℕ):ℝ) := by
  have s := sum_le_sum (s:=univ) (fun r _ => charge_floor (G:=G) r)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at s
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt G by positivity)
  push_cast
  calc
    _ = (G:ℝ)*2^(100*G) := by
      rw [← mul_assoc,mul_comm (Real.sqrt G) ((2:ℝ)^(100*G)),mul_assoc,← sq,
        Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
    _ ≤ _ := s.trans_eq (by ring)

/-- The concrete choice d=2^(100G) gives a numerical d√G lower bound
for the all-total price, with no informal asymptotics or side conditions
on the message widths. Physical degree still requires the selector. -/
theorem sharp_floor (h : 0 < G) :
    ∃ E : Example (100*G) (counts (G:=G)), ∀ M : ℕ,
      M*(2:ℝ)^(100*G)*Real.sqrt G ≤ 2304000*(E.W M:ℝ) := by
  obtain ⟨E⟩ := example_exists (scales h)
  refine ⟨E,fun M => ?_⟩
  have a : (M:ℝ)*((∑ r : Fin G, 2^r.val*need counts r : ℕ):ℝ) ≤ 72*(E.W M:ℝ) := by
    exact_mod_cast E.actual_lower M
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cumulative_floor h) (Nat.cast_nonneg M)).trans
    (by linarith only [a])

end PartialComposition.Sharp
