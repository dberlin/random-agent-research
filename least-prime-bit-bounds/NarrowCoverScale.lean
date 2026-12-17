module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow.Cover
open Real Finset GrowingBudget AdaptiveDivisorBounds
open scoped Classical
variable {A k m i : ℕ}

/-- Round the exponent of the common ratio down. This avoids fractional powers
in the comparison of neighboring scales. -/
def step (A k : ℕ) : ℝ := 1/(2^(4*A/5)*(k:ℝ)^4)
def unit (A k : ℕ) := (rate A k)^(2*k^2)
def count (k : ℕ) := 5*k/2 - 2
def prob (A k i : ℕ) := (step A k)^(i+3)
def term (t : Fin m → ℕ) (p : ℝ) (l : ℕ) := freq t l * p^l

lemma step_pos (hk : 8 ≤ k) : 0 < step A k := by
  have : 0 < k := by omega
  unfold step; positivity
lemma rate_positive (hk : 8 ≤ k) : 0 < rate A k := by
  have : 0 < k := by omega
  unfold rate; positivity
lemma step_budget (hA : 100 ≤ A) (hk : 8 ≤ k) :
    (A:ℝ)*step A k*k^4 ≤ 1/2^40 := by
  have h : ∀ n : ℕ, 100 ≤ n → n ≤ 2^(n/2-40) := by
    intro n hn
    have aux (j : ℕ) : 101+2*j ≤ 2^(j+10) := by
      induction j with
      | zero => norm_num
      | succ j ih => rw [Nat.succ_add,pow_succ]; omega
    exact le_trans (show n ≤ 101+2*(n/2-50) by omega)
      (by simpa only [show n/2-50+10 = n/2-40 by omega] using aux (n/2-50))
  have he : (A:ℝ)*2^40 ≤ 2^(4*A/5) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^40) (h A hA)).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold step; field_simp; linarith

lemma step_small (hA : 100 ≤ A) (hk : 8 ≤ k) :
    step A k * (k:ℝ)^2 ≤ 1/2^40 := by
  have ha : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  apply le_trans _ (step_budget hA hk)
  exact mul_le_mul (le_mul_of_one_le_left (step_pos hk).le ha)
    (pow_le_pow_right₀ h (by decide)) (by positivity) (by have := step_pos (A:=A) hk; positivity)
lemma k_step (hA : 100 ≤ A) (hk : 8 ≤ k) :
    (k:ℝ) * step A k ≤ 1/2^40 := by
  rw [mul_comm]; apply le_trans _ (step_small hA hk)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k ≤ k^2 by nlinarith)) (step_pos hk).le
lemma tiny (hA : 100 ≤ A) (hk : 8 ≤ k) : step A k ≤ 1/2^40 :=
  (le_mul_of_one_le_left (step_pos hk).le (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))).trans (k_step hA hk)
lemma rate_tiny (hA : 100 ≤ A) (hk : 8 ≤ k) : rate A k ≤ 1/2^40 := by
  apply le_trans _ (tiny hA hk)
  have hp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold rate step
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_le_pow_right₀ hp (by decide)) (by positivity) (by positivity))
lemma unit_pos (hk : 8 ≤ k) : 0 < unit A k := pow_pos (rate_positive hk) _
lemma unit_tiny (hA : 100 ≤ A) (hk : 8 ≤ k) : unit A k ≤ 1/2^40 := by
  have h := rate_tiny hA hk
  exact (pow_le_pow_of_le_one (rate_positive hk).le (by linarith : rate A k ≤ 1)
    (show 1 ≤ 2*k^2 by nlinarith)).trans ((pow_one _).le.trans h)

lemma prob_bounds (hA : 100 ≤ A) (hk : 8 ≤ k) (hi : i < count k) :
    unit A k ≤ (prob A k i)^k ∧ prob A k i ≤ (rate A k)^2 := by
  have hp := step_pos (A:=A) hk
  have hq := rate_positive (A:=A) hk
  have hs : step A k ≤ 1 := by linarith [tiny hA hk]
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he : rate A k ^ 4 ≤ step A k ^ 5 := by
    unfold rate step
    rw [div_pow,div_pow,one_pow,one_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ h (by decide))
      (by positivity) (by positivity)
  constructor
  · have hp' : (rate A k)^(2*k) ≤ prob A k i := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by unfold prob; positivity) (show (2:ℕ) ≠ 0 by decide)).mp
      rw [← pow_mul,show 2*k*2 = 4*k by ring,pow_mul]
      apply (pow_le_pow_left₀ (by positivity) he k).trans
      unfold prob; rw [← pow_mul,← pow_mul]
      apply pow_le_pow_of_le_one hp.le hs
      unfold count at hi; omega
    simpa only [← pow_mul,show 2*k*k = 2*k^2 by ring,unit] using pow_le_pow_left₀ (by positivity) hp' k
  · apply (pow_le_pow_of_le_one hp.le hs (show 3 ≤ i+3 by omega)).trans
    unfold step rate
    rw [div_pow,div_pow,one_pow,one_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ h (by decide))
      (by positivity) (by positivity)

structure Dominant (t : Fin m → ℕ) (A k i l : ℕ) : Prop where
  pos : 0 < l
  small : l < k
  large : (m:ℝ)*unit A k ≤ term t (prob A k i) l
  decay : ∀ a, term t (prob A k i) a ≤ term t (prob A k i) l * (step A k)^gap a l

/-- The scan and nearly equal intervals leave a half-read of slack on average.
Thus at least m/(2k) digits have multiplicity strictly below k. -/
private lemma winner (t : Fin m → ℕ) (hk : 8 ≤ k) (hm : 0 < m) (ht : ∀ j, 0 < t j)
    (hs : 2*(∑ j, t j)+m ≤ 2*(k*m)) {p : ℝ} (hp : 0 < p) (hu : p*(k:ℝ)^2 ≤ 1/2^40) :
    ∃ l, 0 < l ∧ l < k ∧ (m:ℝ)*p^k ≤ term t p l ∧ ∀ a, term t p a ≤ term t p l := by
  obtain ⟨l,hl,win⟩ := exists_max_image (range k) (term t p) (nonempty_range_iff.mpr (by omega))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp' : p ≤ 1 := by nlinarith only [hu,le_mul_of_one_le_right hp.le (one_le_pow₀ hk' (n:=2))]
  let S := univ.filter fun j => t j < k
  have low : (m:ℝ) ≤ 2*k*S.card := by
    have h : k*m ≤ (∑ j, t j) + k*S.card := by
      calc
        k*m = ∑ _ : Fin m, k := by simp [mul_comm]
        _ ≤ ∑ j, (t j + if t j < k then k else 0) := sum_le_sum fun j _ => by split <;> omega
        _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [S,mul_comm]
    exact_mod_cast (show m ≤ 2*k*S.card by rw [mul_assoc]; omega)
  have high : (S.card:ℝ)*p^(k-1) ≤ k*term t p l := by
    have e : (S.card:ℝ) = ∑ a ∈ range k, freq t a := by
      have h := sum_fiberwise_of_maps_to (s:=S) (t:=range k) (g:=t)
        (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ => (1:ℝ))
      rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp,← h]
      apply sum_congr rfl; intro a ha
      have e : S.filter (fun j => t j = a) = univ.filter (fun j => t j = a) := by
        ext j; simp only [S,mem_filter,mem_univ,true_and]; grind
      simp [e,freq]
    rw [e,sum_mul]
    apply le_trans (b := ∑ _ ∈ range k, term t p l) _ (by simp)
    apply sum_le_sum; intro a ha; apply le_trans _ (win a ha)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp' (by have := mem_range.mp ha; omega))
      (by unfold freq; positivity)
  have big : (m:ℝ)*p^k ≤ term t p l := by
    have hn : 0 ≤ term t p l := by unfold term freq; positivity
    rw [show p^k = p^(k-1)*p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    linarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ p^(k-1)*p by positivity),
      mul_le_mul_of_nonneg_left high (show 0 ≤ (k:ℝ)*p by positivity),mul_le_mul_of_nonneg_right hu hn,hn]
  refine ⟨l,?_,mem_range.mp hl,big,fun a => ?_⟩
  · by_contra! h
    have e : (univ.filter fun j => t j = l) = ∅ := filter_eq_empty_iff.mpr (fun j _ => by have := ht j; omega)
    simp [term,freq,e] at big
    exact (not_lt_of_ge big) (by positivity)
  by_cases ha : a < k
  · exact win _ (mem_range.mpr ha)
  apply le_trans _ big
  exact mul_le_mul (by unfold freq; exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _))
    (pow_le_pow_of_le_one hp.le hp' (by omega)) (by positivity) (by positivity)

lemma many (t : Fin m → ℕ) (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : 0 < m) (ht : ∀ j, 0 < t j)
    (hs : 2*(∑ j, t j)+m ≤ 2*(k*m)) :
    count k ≤ 6*((range (count k)).filter fun i => ∃ l, Dominant t A k i l).card := by
  let p := fun i : ℕ => (step A k)^(i+2)
  have hw := step_pos (A:=A) hk
  have hw' : step A k < 1 := by linarith [tiny hA hk]
  have h (i : ℕ) := winner t hk hm ht hs (p:=p i) (by unfold p; positivity)
    ((mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hw.le hw'.le (show 1 ≤ i+2 by omega)).trans_eq
      (pow_one _)) (sq_nonneg _)).trans (step_small hA hk))
  choose f hf using h
  have shift (i : ℕ) (a) : term t (p (i+1)) a = term t (p i) a * step A k ^ a := by
    unfold term p; rw [show i+1+2 = i+2+1 by omega,pow_succ,mul_pow,mul_assoc]
  have mono (i : ℕ) : f (i+1) ≤ f i := by
    have h₁ := (hf i).2.2.2 (f (i+1))
    have h₂ := (hf (i+1)).2.2.2 (f i)
    rw [shift,shift] at h₂
    have hb : 0 < term t (p i) (f i) := lt_of_lt_of_le (by unfold p; positivity) (hf i).2.2.1
    by_contra! e
    have lt : step A k ^ f (i+1) < step A k ^ f i := by
      apply lt_of_le_of_lt (pow_le_pow_of_le_one hw.le hw'.le (show f i + 1 ≤ f (i+1) from e))
      rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hw _) hw'
    exact (not_lt_of_ge h₂) (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁ lt (by positivity) hb)
  have good (i) (hi : i < count k) (e : f i = f (i+2)) : ∃ l, Dominant t A k i l := by
    have e₁ : f i = f (i+1) := le_antisymm (e.le.trans (mono (i+1))) (mono i)
    have e₂ : f (i+2) = f (i+1) := e.symm.trans e₁
    obtain ⟨hl,hl',large,_⟩ := hf (i+1)
    refine ⟨f (i+1),hl,hl',le_trans (mul_le_mul_of_nonneg_left (prob_bounds hA hk hi).1 (by positivity)) large,?_⟩
    intro a
    change term t (p (i+1)) a ≤ term t (p (i+1)) (f (i+1)) * step A k ^ gap a (f (i+1))
    rcases le_total (f (i+1)) a with ha|ha
    · have h := (hf i).2.2.2 a
      rw [e₁] at h
      rw [shift,shift,mul_assoc,← pow_add,show f (i+1)+gap a (f (i+1)) = a by unfold gap; omega]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    · have h := (hf (i+2)).2.2.2 a
      rw [e₂,shift (i+1),shift (i+1)] at h
      apply le_of_mul_le_mul_right _ (pow_pos hw a)
      rw [mul_assoc _ (step A k ^ gap a (f (i+1))),← pow_add,show gap a (f (i+1))+a = f (i+1) by unfold gap; omega]
      exact h
  let ok := fun i => ∃ l, Dominant t A k i l
  have telescope (n : ℕ) (hn : n ≤ count k) :
      n+f n+f (n+1) ≤ ((range n).filter ok).card + f 0 + f 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      rw [range_add_one,filter_insert]
      have := mono n
      have := mono (n+1)
      split
      · rw [card_insert_of_notMem (by simp)]; omega
      · rename_i he
        have hne : f n ≠ f (n+1+1) := fun e => he (good n hn e)
        omega
  have bound := telescope (count k) le_rfl
  have h0 := (hf 0).2.1
  have h1 := (hf 1).2.1
  unfold ok at bound
  unfold count at *; omega

end LeastPrimeBitBounds.Narrow.Cover
