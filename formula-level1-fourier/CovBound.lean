module

public import CovPotential
public import CovCube

/-! Restriction and the random-order covariance inequality. -/

@[expose] public section
namespace LevelOne.Cov
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : ℝ}

/-- Constant propagation need not use a leaf to represent a constant. -/
theorem simplify_pin (S : Finset (Fin n)) (x : Cube n) (f : Formula n) :
    (∃ b : Bool, pin S x f.eval = fun _ => b) ∨
    ∃ g : Formula n, pin S x f.eval = g.eval ∧ g.leaves ≤ live f S := by
  induction f with
  | lit i p =>
    by_cases hi : i ∈ S
    · right; refine ⟨.lit i p, ?_, ?_⟩
      · funext y; simp [pin, mix, Formula.eval, hi]
      · simp [live, Formula.reads, Formula.leaves, hi]
    · left; exact ⟨x i == p, by funext y; simp [pin, mix, hi, Formula.eval]⟩
  | conj a b ha hb =>
    have e : pin S x (a.conj b).eval = fun y => pin S x a.eval y && pin S x b.eval y := rfl
    rw [e, show live (a.conj b) S = live a S + live b S by simp [live, Formula.reads, sum_add_distrib]]
    rcases ha with ⟨u,hu⟩ | ⟨u,hu,lu⟩ <;> rcases hb with ⟨v,hv⟩ | ⟨v,hv,lv⟩ <;> rw [hu,hv]
    · exact .inl ⟨_, rfl⟩
    · cases u
      · exact .inl ⟨false, by simp⟩
      · exact .inr ⟨v, by simp, by omega⟩
    · cases v
      · exact .inl ⟨false, by simp⟩
      · exact .inr ⟨u, by simp, by omega⟩
    · exact .inr ⟨u.conj v, rfl, Nat.add_le_add lu lv⟩
  | disj a b ha hb =>
    have e : pin S x (a.disj b).eval = fun y => pin S x a.eval y || pin S x b.eval y := rfl
    rw [e, show live (a.disj b) S = live a S + live b S by simp [live, Formula.reads, sum_add_distrib]]
    rcases ha with ⟨u,hu⟩ | ⟨u,hu,lu⟩ <;> rcases hb with ⟨v,hv⟩ | ⟨v,hv,lv⟩ <;> rw [hu,hv]
    · exact .inl ⟨_, rfl⟩
    · cases u
      · exact .inr ⟨v, by simp, by omega⟩
      · exact .inl ⟨true, by simp⟩
    · cases v
      · exact .inr ⟨u, by simp, by omega⟩
      · exact .inl ⟨true, by simp⟩
    · exact .inr ⟨u.disj v, rfl, Nat.add_le_add lu lv⟩

theorem restricted_level (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (S : Finset (Fin n)) (x : Cube n) : level (pin S x f.eval) ≤ C * phi (live f S) := by
  rcases simplify_pin S x f with ⟨b,hb⟩ | ⟨g,hg,hl⟩
  · have z (i : Fin n) : coeff (fun _ : Cube n => b) i = 0 := by
      change first (fun _ => sign b) i = 0
      simp [first_diff, diff]
    rw [hb]; simpa only [level, z, abs_zero, sum_const_zero] using mul_nonneg hc.le (phi_nn (live f S))
  · rw [hg]
    exact (h g).trans (mul_le_mul_of_nonneg_left (phi_mono (by positivity) (by exact_mod_cast hl)) hc.le)

/-- A common envelope for the restricted first coefficients, controlled in mean. -/
def Envelope (G : Cube n → ℝ) (B : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ q : Cube n → ℝ,
    (∀ x i, i ∈ S → |first (pin S x G) i| ≤ q x) ∧ (𝔼 x, q x) ≤ B

private theorem increment_bound (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (S : Finset (Fin n)) (hs : S.Nonempty) {G : Cube n → ℝ} {B : ℝ} (hg : Envelope G B) :
    (∑ i ∈ S, |𝔼 x, first (pin S x (val f.eval)) i * first (pin S x G) i|) ≤
      C * phi (live f S) * B := by
  obtain ⟨q,hq,hb⟩ := hg S hs
  obtain ⟨j,hj⟩ := hs
  calc
    _ ≤ ∑ i ∈ S, 𝔼 x, |first (pin S x (val f.eval)) i * first (pin S x G) i| :=
      sum_le_sum fun _ _ => abs_expect_le _ _
    _ ≤ 𝔼 x, C * phi (live f S) * q x := by
      rw [← expect_sum_comm]
      apply expect_le_expect
      intro x _
      have qn := (abs_nonneg _).trans (hq x j hj)
      calc
        _ ≤ ∑ i ∈ S, |coeff (pin S x f.eval) i| * q x := by
          apply sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hq x i hi) (abs_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          apply mul_le_mul_of_nonneg_right _ qn
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans
            (restricted_level h hc f S x)
    _ ≤ _ := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg hc.le (phi_nn _))

/-- Induction over live coordinates is the random-order martingale argument:
sum the one-step identity over all equally likely next choices. -/
theorem covariance_bound (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    {G : Cube n → ℝ} {B : ℝ} (hb : 0 ≤ B) (hg : Envelope G B) :
    |covariance (val f.eval) G| ≤ 3 * C * phi f.leaves * B := by
  suffices aux : ∀ S, |residual S (val f.eval) G| ≤ 3 * C * phi (live f S) * B by
    simpa only [residual_univ, live_univ] using aux univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [residual_empty, live, phi]
    have hp : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
    apply le_of_mul_le_mul_left _ hp
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ i ∈ S, (3 * C * phi (live f (S.erase i)) * B +
          |𝔼 x, first (pin S x (val f.eval)) i * first (pin S x G) i|) := by
        apply sum_le_sum
        intro i hi
        rw [residual_step _ _ _ hi]
        exact (abs_add_le _ _).trans (add_le_add_left (ih _ (erase_ssubset hi)) _)
      _ ≤ (∑ i ∈ S, 3 * C * phi (live f (S.erase i)) * B) + C * phi (live f S) * B := by
        rw [sum_add_distrib]
        exact add_le_add_right (increment_bound h hc f S hs hg) _
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_right (potential f S) (mul_nonneg hc.le hb)
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at e
        rw [← sum_mul, ← mul_sum]
        linarith only [e]

end
end LevelOne.Cov
