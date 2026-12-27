module

public import CovThreshold

/-! Majority, its exact tie bias, and the inversion for arbitrary advantage. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C γ : ℝ}

def majority (x : Cube n) := threshold 0 true x

def agreement (f g : Cube n → Bool) : ℝ := 𝔼 x, if f x = g x then (1 : ℝ) else 0

def tieMass (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

private def ones (x : Cube n) : Finset (Fin n) := univ.filter fun i => x i = true

private theorem total_ones (x : Cube n) : total x = 2 * (ones x).card - (n : ℝ) := by
  have e (i : Fin n) : sign (x i) = (if x i then (2 : ℝ) else 0) - 1 := by
    cases x i <;> norm_num [sign]
  unfold total
  simp_rw [e]
  rw [sum_sub_distrib, ← sum_filter]
  simp [ones, mul_comm]

private theorem tie_iff (x : Cube n) : total x = 0 ↔ 2 * (ones x).card = n := by
  rw [total_ones, sub_eq_zero]
  norm_cast

private theorem bias_eq : (𝔼 x : Cube n, val majority x) =
    𝔼 x : Cube n, if total x = 0 then (1 : ℝ) else 0 := by
  let neg := fun x : Cube n => fun i => !(x i)
  have hn : Involutive neg := by intro x; funext i; simp [neg]
  have et (x : Cube n) : total (neg x) = -total x := by
    unfold total
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases h : x i <;> simp [neg, sign, h]
  have point (x : Cube n) : val majority x + val majority (neg x) =
      2 * (if total x = 0 then (1 : ℝ) else 0) := by
    simp only [val, majority, threshold, test, et, ite_true]
    rcases lt_trichotomy (total x) 0 with h | h | h
    · split_ifs <;> norm_num [sign] <;> linarith
    · norm_num [sign, h]
    · split_ifs <;> norm_num [sign] <;> linarith
  have e : (𝔼 x, val majority (neg x)) = 𝔼 x : Cube n, val majority x :=
    Fintype.expect_bijective _ hn.bijective _ _ fun _ => rfl
  have a := expect_congr (s := univ) rfl (fun x _ => point x)
  rw [expect_add_distrib, e, ← mul_expect] at a
  linarith

theorem majority_mean_odd (ho : Odd n) : (𝔼 x : Cube n, val majority x) = 0 := by
  rw [bias_eq]
  apply expect_eq_zero
  intro x _
  have h : total x ≠ 0 := by
    rw [Ne, tie_iff]
    obtain ⟨k,hk⟩ := ho
    omega
  simp [h]

theorem majority_mean_even (he : Even n) : (𝔼 x : Cube n, val majority x) = tieMass n := by
  have hc : #{x : Cube n | total x = 0} = n.choose (n / 2) := by
    have hn : n = 2 * (n / 2) := by obtain ⟨k,hk⟩ := he; omega
    calc
      _ = #(univ.powersetCard (n / 2) : Finset (Finset (Fin n))) := by
        apply card_bij (fun x _ => ones x)
        · intro x hx
          have ht := (tie_iff x).mp (mem_filter.mp hx).2
          exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
        · intro x _ y _ hxy
          funext i
          have e : i ∈ ones x ↔ i ∈ ones y := by rw [hxy]
          cases a : x i <;> cases b : y i <;> simp [ones, a, b] at e ⊢
        · intro s hs
          let x := fun i => decide (i ∈ s)
          have h : ones x = s := by ext i; simp [ones, x]
          refine ⟨x, mem_filter.mpr ⟨mem_univ _, (tie_iff _).mpr ?_⟩, h⟩
          rw [h, (mem_powersetCard.mp hs).2]; exact hn.symm
      _ = _ := by simp [card_powersetCard]
  rw [bias_eq, Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, hc]
  simp [tieMass, Cube]

theorem correlation_agreement (f g : Cube n → Bool) :
    (𝔼 x, val f x * val g x) = 2 * agreement f g - 1 := by
  have e (x : Cube n) : val f x * val g x = 2 * (if f x = g x then (1 : ℝ) else 0) - 1 := by
    unfold val; cases f x <;> cases g x <;> norm_num [sign]
  simp only [e, expect_sub_distrib, ← mul_expect, Fintype.expect_const, agreement]

def advantageConstant (C : ℝ) : ℝ := 1 / ((3 * C)^2 * (1 + (3 * C)^2))

theorem advantageConstant_pos (hc : 0 < C) : 0 < advantageConstant C := by
  unfold advantageConstant; positivity

private theorem maj_lower (h : LevelBound C) (hc : 0 < C) (f : Formula n) (hg : 0 ≤ γ)
    (hb : (𝔼 x : Cube n, val majority x) ≤ γ) (hb' : 0 ≤ 𝔼 x : Cube n, val majority x)
    (ha : 1 / 2 + γ ≤ agreement f.eval majority) :
    advantageConstant C * (γ ^ 2 * n) * ell (γ ^ 2 * n) ≤ f.leaves := by
  have hf : (𝔼 x, val f.eval x) ≤ 1 :=
    expect_le univ_nonempty fun x _ => (le_abs_self _).trans_eq (sign_abs _)
  have low : γ ≤ |covariance (val f.eval) (val majority)| := by
    apply le_trans _ (le_abs_self _)
    unfold covariance
    rw [correlation_agreement]
    linarith [mul_le_mul_of_nonneg_right hf hb']
  have b := low.trans (threshold_covariance h hc f 0 true)
  apply invert_phi (K := (3 * C)^2) (by positivity) (by positivity) (by positivity)
  rw [phi_sq (by positivity)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [show (n : ℝ) = 0 by exact_mod_cast hn, mul_zero]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (ell_pos (by positivity)).le)
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have pe : 0 < ell f.leaves := ell_pos (by positivity)
  have bs := pow_le_pow_left₀ hg b 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)] at bs
  rw [← mul_div_assoc, le_div_iff₀ pe]
  linarith only [bs]

theorem majority_odd (h : LevelBound C) (hc : 0 < C) (f : Formula n) (ho : Odd n)
    (hg : γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 1 / 2 + γ ≤ agreement f.eval majority) :
    advantageConstant C * (γ ^ 2 * n) * ell (γ ^ 2 * n) ≤ f.leaves := by
  exact maj_lower h hc f hg.1.le (by rw [majority_mean_odd ho]; exact hg.1.le)
    (majority_mean_odd ho).ge ha

theorem majority_even (h : LevelBound C) (hc : 0 < C) (f : Formula n) (he : Even n)
    (hg : tieMass n ≤ γ) (ha : 1 / 2 + γ ≤ agreement f.eval majority) :
    advantageConstant C * (γ ^ 2 * n) * ell (γ ^ 2 * n) ≤ f.leaves := by
  have p : 0 ≤ tieMass n := by unfold tieMass; positivity
  exact maj_lower h hc f (p.trans hg) ((majority_mean_even he).le.trans hg)
    (p.trans_eq (majority_mean_even he).symm) ha

/-- Minimum number of literal leaves computing the same function. -/
def minimumLeaves (f : Formula n) : ℕ :=
  sInf {m | ∃ g : Formula n, g.eval = f.eval ∧ g.leaves = m}

theorem majority_minimum (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (hg : (Odd n ∧ γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∨ (Even n ∧ tieMass n ≤ γ))
    (ha : 1 / 2 + γ ≤ agreement f.eval majority) :
    advantageConstant C * (γ ^ 2 * n) * ell (γ ^ 2 * n) ≤ minimumLeaves f := by
  have ex : ∃ g : Formula n, g.eval = f.eval ∧ g.leaves = minimumLeaves f :=
    Nat.sInf_mem (s := {m | ∃ g : Formula n, g.eval = f.eval ∧ g.leaves = m})
      ⟨f.leaves, f, rfl, rfl⟩
  obtain ⟨g,he,hl⟩ := ex
  rw [← hl]
  rw [← he] at ha
  rcases hg with ⟨ho,hγ⟩ | ⟨hev,hγ⟩
  · exact majority_odd h hc g ho hγ ha
  · exact majority_even h hc g hev hγ ha

#print axioms restricted_level
#print axioms unate_covariance
#print axioms halfspace_covariance
#print axioms threshold_covariance
#print axioms majority_odd
#print axioms majority_even
#print axioms majority_minimum
#print axioms advantageConstant_pos

end
end LevelOne.Cov
