module

public import GapBridge
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Real

/-- Exact disjoint rank, with border membership tested on specified entries only. -/
def Result (F : Type*) [Field F] (r : ℕ) : Prop :=
  ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W) (T : I → I → W → W → F),
    CutBound T r ∧ (∀ t, CutBound T t → r ≤ t) ∧
    (∀ t, BorderAt T t → (r:ℝ)^(1+1/7000:ℝ) ≤ t) ∧
    ∀ t (a b : Fin t → I → F) (c d : Fin t → W → F),
      (∀ i j, i ≠ j → ∀ u v, T i j u v = ∑ l, a l i * b l j * c l u * d l v) → BorderAt T t

def idx (a : ℕ) := 2^(a+14)-1

theorem idx_step (a : ℕ) : idx (a+1) = 2*idx a + 1 := by
  unfold idx
  rw [show a+1+14 = a+14+1 by omega,pow_succ]
  have h : 0 < (2:ℕ)^(a+14) := by positivity
  omega

theorem idx_ge (a : ℕ) : 16383 ≤ idx a := by
  induction a with
  | zero => decide
  | succ a ih => rw [idx_step]; omega

private theorem high (A : ℝ) (hl : 2 ≤ A) (ha : A ≤ 2^1180) (k : ℕ) :
    2^26 * A^k ≤ 2^(26+1180*k) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) (by positivity)

private theorem step_bound (a : ℕ) : 26+1180*idx (a+1) ≤ 2400*idx a := by
  rw [idx_step]
  linarith only [idx_ge a]

private theorem scale {A r : ℝ} (ha : 2 ≤ A) (hu : A ≤ 2^1180) (hr : 2^20000000 ≤ r) :
    ∃ a m : ℕ, 0 < m ∧ m * (2^26*A^idx a) ≤ r ∧ r < 2*m*(2^26*A^idx a) ∧
      r < 2^(2400*idx a) := by
  have ha0 : 1 ≤ A := by linarith
  let R (a : ℕ) := 2^26 * A^idx a
  have rp (a : ℕ) : 0 < R a := by unfold R; positivity
  have ex : ∃ a, r < R a := by
    obtain ⟨a,ha'⟩ := pow_unbounded_of_one_lt r (show 1 < A by linarith)
    have le : a ≤ idx a := by
      unfold idx
      have := Nat.lt_two_pow_self (n := a+14)
      omega
    exact ⟨a,ha'.trans_le ((pow_le_pow_right₀ ha0 le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))⟩
  have z : R 0 ≤ r := (high A ha hu _).trans ((pow_le_pow_right₀ (by norm_num)
    (show 26+1180*idx 0 ≤ 20000000 by decide)).trans hr)
  have prev : ∃ a, R a ≤ r ∧ r < R (a+1) := by
    have lt := Nat.find_spec ex
    cases h : Nat.find ex with
    | zero => rw [h] at lt; exact (not_lt_of_ge z lt).elim
    | succ a => exact ⟨a,le_of_not_gt (Nat.find_min ex (show a < Nat.find ex by omega)),by rwa [h] at lt⟩
  obtain ⟨a,lo,hi⟩ := prev
  let m := ⌊r / R a⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (rp a)).mpr lo)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨a,m,hm,(le_div_iff₀ (rp a)).mp (Nat.floor_le (div_nonneg ((rp a).le.trans lo) (rp a).le)),?_,?_⟩
  · have lt : r / R a < m + (1:ℝ) := Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (rp a)).mp (lt.trans_le (by linarith))
  · exact hi.trans_le ((high A ha hu _).trans (pow_le_pow_right₀ (by norm_num)
      (step_bound a)))

private theorem margin (γ : ℝ) (hγ : 0 ≤ γ) (hg : 2^9 ≤ γ^26)
    (k : ℕ) (hk : 16383 ≤ k) (r : ℝ) (hr : 0 < r) (hr' : r < 2^(2400*k)) :
    2^29 * r^(1/7000:ℝ) ≤ γ^k := by
  have e : (2:ℝ)^(9/26:ℝ) ≤ γ := by
    apply le_of_pow_le_pow_left₀ (show (26:ℕ) ≠ 0 by decide) hγ
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num; norm_num at hg; exact hg
  have rle := Real.rpow_le_rpow hr.le hr'.le (show (0:ℝ) ≤ 1/7000 by norm_num)
  refine (mul_le_mul_of_nonneg_left rle (by positivity)).trans
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) e k))
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast (2:ℝ) 29,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hk' : (16383:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem every {F : Type*} [Field F] {A γ : ℝ} (ha : 2 ≤ A) (hu : A ≤ 2^1180)
    (hγ : 0 ≤ γ) (hg : 2^9 ≤ γ^26)
    (raw : ∀ a m : ℕ, 0 < m → Raw F (m * (2^26*A^idx a)) (m * A^idx a * γ^idx a / 4))
    (r : ℕ) (hr : 2^20000000 ≤ r) : Result F r := by
  have hr' : (2:ℝ)^20000000 ≤ r := by exact_mod_cast hr
  have pos : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr'
  obtain ⟨a,m,hm,le,lt,upper⟩ := scale ha hu hr'
  obtain ⟨I,W,hI,hW,T,t,i,j,ne,cut,price,border⟩ := raw a m hm
  have tr : t ≤ r := by exact_mod_cast price.trans le
  obtain ⟨V,hV,U,cu,exactD,keep⟩ := exact_budget ne (cut.mono tr)
  refine ⟨I,V,hI,hV,U,cu,exactD,?_,fun _ => border_of_words U⟩
  intro s hs
  refine le_trans ?_ (border s (keep s hs))
  have gain := margin γ hγ hg _ (idx_ge a) _ pos upper
  rw [Real.rpow_add pos,Real.rpow_one]
  have h1 := mul_le_mul_of_nonneg_right lt.le (Real.rpow_nonneg pos.le (1/7000:ℝ))
  have h2 := mul_le_mul_of_nonneg_left gain (show 0 ≤ (m:ℝ)*A^idx a by positivity)
  linarith only [h1,h2]

end PureWords.Gap
end
