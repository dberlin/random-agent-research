module
public import AdaptiveModel
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical

def q (k : ℕ) : ℝ := 1 / (2^50 * (k:ℝ)^4)
def unitRate (k : ℕ) := (q k)^(2*k^2)
def s0 (m k : ℕ) := m * unitRate k / 2
def bias (k l : ℕ) := (q k)^(2*(k-l))

variable {k l m : ℕ}
lemma q_pos (hk : 8 ≤ k) : 0 < q k := by
  have : 0 < k := by omega
  unfold q; positivity
lemma q_small (hk : 8 ≤ k) : q k * (k:ℝ)^4 = 1 / 2^50 := by
  have : 0 < k := by omega
  unfold q; field_simp
lemma q_bound (hk : 8 ≤ k) : q k * (k:ℝ)^2 ≤ 1/2^50 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (show 2 ≤ 4 by decide))
    (q_pos hk).le).trans_eq (q_small hk)
lemma kq_bound (hk : 8 ≤ k) : (k:ℝ) * q k ≤ 1/2^50 := by
  rw [mul_comm]; apply le_trans _ (q_bound hk)
  apply mul_le_mul_of_nonneg_left _ (q_pos hk).le
  exact_mod_cast (show k ≤ k^2 by nlinarith)
lemma q_tiny (hk : 8 ≤ k) : q k ≤ 1/2^50 :=
  (le_mul_of_one_le_left (q_pos hk).le (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))).trans (kq_bound hk)
lemma q_le (hk : 8 ≤ k) : q k ≤ 1 := by linarith [q_tiny hk]
lemma rate_pos (hk : 8 ≤ k) : 0 < unitRate k := pow_pos (q_pos hk) _
lemma rate_le (hk : 8 ≤ k) : unitRate k ≤ q k := by
  exact (pow_le_pow_of_le_one (q_pos hk).le (q_le hk) (show 1 ≤ 2*k^2 by nlinarith)).trans_eq (pow_one _)
lemma bias_le (hk : 8 ≤ k) (hl : l < k) : bias k l ≤ (q k)^2 :=
  pow_le_pow_of_le_one (q_pos hk).le (q_le hk) (by omega)

def freq (t : Fin m → ℕ) (a : ℕ) := ((univ.filter fun i => t i = a).card : ℝ)
def mass (t : Fin m → ℕ) (k l : ℕ) := freq t l * (bias k l)^l

def gap (i j : ℕ) := i-j + (j-i)

/-- A concave quadratic tilt replaces the consecutive-maximizer search. The
slope at the winning multiplicity leaves a geometric gap on *both* sides. -/
structure Peak (t : Fin m → ℕ) (k l : ℕ) : Prop where
  pos : 0 < l
  small : l < k
  large : (m:ℝ) * unitRate k ≤ mass t k l
  decay : ∀ a, freq t a * (bias k l)^a ≤ mass t k l * (q k)^gap a l

private lemma tilt (hl : l < k) (a : ℕ) :
    (k-l)^2 + 2*(k-l)*l + gap a l ≤ (k-a)^2 + 2*(k-l)*a := by
  unfold gap
  rcases le_total a l with h | h
  · have e : k-a = k-l + (l-a) := by omega
    rw [e,Nat.sub_eq_zero_of_le h]
    nlinarith [show l = a+(l-a) by omega, Nat.mul_le_mul_left (2*(k-l)) (show l ≤ a+(l-a) by omega),
      Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) (l-a)]
  · rw [Nat.sub_eq_zero_of_le h]
    by_cases ha : a ≤ k
    · have e : k-l = k-a + (a-l) := by omega
      have z := congrArg (fun u => 2*(k-l)*u) (show a = l+(a-l) by omega)
      rw [e] at z ⊢
      nlinarith [Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) (a-l)]
    · have z := congrArg (fun u => 2*(k-l)*u) (show a = l+(a-l) by omega)
      nlinarith [Nat.mul_le_mul_left (k-l) (show k-l ≤ a-l by omega),
        Nat.le_mul_of_pos_left (a-l) (show 0 < k-l by omega)]

lemma peak_exists (t : Fin m → ℕ) (hk : 8 ≤ k) (hm : 0 < m) (ht : ∀ i, 0 < t i)
    (hs : 2*(∑ i, t i) + m ≤ 2*(k*m)) : ∃ l, Peak t k l := by
  let score := fun a => freq t a / (q k)^((k-a)^2)
  have hp := q_pos hk
  have hm' : (0:ℝ) < m := by positivity
  obtain ⟨l,hl,win⟩ := exists_max_image (range k) score (nonempty_range_iff.mpr (by omega))
  have hl' := mem_range.mp hl
  have ls : 0 ≤ score l := by unfold score freq; positivity
  have big : (m:ℝ) < score l := by
    let S := univ.filter fun i => t i < k
    have h₁ : m ≤ 2*k*S.card := by
      have h : k*m ≤ (∑ i, t i) + k*S.card := by
        calc
          k*m = ∑ _ : Fin m, k := by simp [mul_comm]
          _ ≤ ∑ i, (t i + if t i < k then k else 0) := sum_le_sum fun i _ => by split <;> omega
          _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [S,mul_comm]
      rw [mul_assoc]; omega
    have h₂ : (S.card:ℝ) ≤ k*(score l * q k) := by
      have e : (S.card:ℝ) = ∑ a ∈ range k, freq t a := by
        have h := sum_fiberwise_of_maps_to (s:=S) (t:=range k) (g:=t)
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ => (1:ℝ))
        rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp,← h]
        apply sum_congr rfl
        intro a ha
        have e : S.filter (fun i => t i = a) = univ.filter (fun i => t i = a) := by
          ext i; simp only [S,mem_filter,mem_univ,true_and]; grind
        simp [e,freq]
      rw [e]
      apply le_trans (b := ∑ _ ∈ range k, score l * q k)
      · apply sum_le_sum; intro a ha
        apply ((div_le_iff₀ (pow_pos hp _)).mp (win a ha)).trans
        apply mul_le_mul_of_nonneg_left _ ls
        exact (pow_le_pow_of_le_one hp.le (q_le hk)
          (show 1 ≤ (k-a)^2 from Nat.pow_pos (Nat.sub_pos_of_lt (mem_range.mp ha)))).trans_eq (pow_one _)
      · simp
    have h₃ : (m:ℝ) ≤ 2*k*S.card := by exact_mod_cast h₁
    nlinarith only [h₃, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left (q_bound hk) ls, hm']
  have all (a : ℕ) : score a ≤ score l := by
    by_cases ha : a < k
    · exact win _ (mem_range.mpr ha)
    · apply le_trans _ big.le
      simpa [score,Nat.sub_eq_zero_of_le (le_of_not_gt ha),freq] using
        card_le_univ (univ.filter fun i => t i = a)
  have pos : 0 < l := by
    by_contra! h
    have e : (univ.filter fun i => t i = l) = ∅ := filter_eq_empty_iff.mpr (fun i _ => by have := ht i; omega)
    simp [score,freq,e] at big
    linarith
  refine ⟨l,pos,hl',?_,?_⟩
  · have hw := (lt_div_iff₀ (pow_pos hp _)).mp big
    unfold mass bias unitRate
    rw [← pow_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.le (pow_nonneg hp.le _))
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ hm'.le
    apply pow_le_pow_of_le_one hp.le (q_le hk)
    nlinarith [show k = k-l+l by omega, congrArg (fun i : ℕ => i^2) (show k = k-l+l by omega)]
  · intro a
    have hh := (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mp (all a)
    unfold mass bias
    rw [← pow_mul,← pow_mul,mul_assoc (freq t l),← pow_add]
    apply le_of_mul_le_mul_right _ (pow_pos hp ((k-l)^2))
    calc
      _ = freq t a * (q k)^((k-l)^2) * (q k)^(2*(k-l)*a) := by ring
      _ ≤ freq t l * (q k)^((k-a)^2) * (q k)^(2*(k-l)*a) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc (freq t l),mul_assoc (freq t l),← pow_add,← pow_add]
        apply mul_le_mul_of_nonneg_left _ (by unfold freq; positivity)
        exact pow_le_pow_of_le_one hp.le (q_le hk) (by have := tilt hl' a; omega)

lemma geometric (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) (s : Finset ℕ) (l : ℕ) :
    ∑ i ∈ s, (if i = l then (0:ℝ) else a^gap i l) ≤ 4*a := by
  have bound (u : Finset ℕ) (f : ℕ → ℕ) (hi : Set.InjOn f u) (hp : ∀ i ∈ u, 0 < f i) :
      ∑ i ∈ u, a^(f i) ≤ 2*a := by
    rw [← sum_image hi]
    let R := u.image f
    have h : R ⊆ Icc 1 (R.sup id) := by
      intro j hj
      refine mem_Icc.mpr ⟨?_,le_sup (f:=id) hj⟩
      obtain ⟨i,hu,rfl⟩ := mem_image.mp hj
      exact hp _ hu
    apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => pow_nonneg ha _)).trans
    generalize R.sup id = n
    have H (n : ℕ) : ∑ i ∈ Icc 1 n, a^i + 2*a^(n+1) ≤ 2*a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show Icc 1 n.succ = insert n.succ (Icc 1 n) by ext; simp; omega,
          sum_insert (by simp),pow_succ a (n.succ)]
        simp only [Nat.succ_eq_add_one]
        linarith only [ih,mul_le_mul_of_nonneg_left hb (pow_nonneg ha (n+1))]
    linarith [H n, pow_nonneg ha (n+1)]
  have e (i : ℕ) : (if i = l then (0:ℝ) else a^gap i l) =
      if i ≠ l then a^gap i l else 0 := by split <;> simp_all
  simp only [e,← sum_filter]
  rw [← sum_filter_add_sum_filter_not _ (· < l)]
  apply le_trans _ (show 2*a+2*a ≤ 4*a by linarith)
  apply add_le_add
  · apply bound _ (fun i => gap i l)
    · intro i hi j hj; simp [gap] at *; omega
    · intro i hi; simp [gap] at *; omega
  · apply bound _ (fun i => gap i l)
    · intro i hi j hj; simp [gap] at *; omega
    · intro i hi; simp [gap] at *; omega
end AdaptiveDivisorBounds
