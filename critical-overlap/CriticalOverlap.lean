module
public import Average
public import Barrier
public import Transfer
public import Energy
public import HashFamily
public import Capacity

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset Filter
open scoped Classical Topology

variable {n : ℕ} (p : Source n) (μ : Mask n → ℝ)

def average (g : Mask n → ℝ) := ∑ m, μ m * g m

private theorem select {I : Type} [Fintype I] [Nonempty I]
    (hμ : ∀ m, 0 ≤ μ m) (g : I → Mask n → ℝ) (b : Mask n → ℝ)
    (h : ∀ m, (Fintype.card I : ℝ) * b m ≤ ∑ i, g i m) :
    ∃ i, average μ b ≤ average μ (g i) := by
  have hsum : (Fintype.card I : ℝ) * average μ b ≤ ∑ i, average μ (g i) := by
    unfold average
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [mul_left_comm,← mul_sum]; exact mul_le_mul_of_nonneg_left (h m) (hμ m)
  by_contra! he
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => he i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  exact hs.not_ge hsum

variable (hμ : ∀ m, 0 ≤ μ m)
include hμ

/-- A mask-dependent subdistribution can be selected in the proof. The
transmitted bit at run time does not depend on the mask. -/
theorem retained_mass (w : Mask n → Bits n → ℝ)
    (hw : ∀ m x, 0 ≤ w m x) (hp : ∀ m x, w m x ≤ mass p x) :
    ∃ f, Transmits f ∧ average μ (fun m => (∑ x, w m x) - energy m (w m)) ≤
      average μ (fun m => overlap p m f) := by
  obtain ⟨I,fi,ne,f,hf,h⟩ := family n
  let _ : Fintype I := fi
  let _ : Nonempty I := ne
  obtain ⟨i,hi⟩ := select μ hμ (fun i m => overlap p m (f i)) _
    (fun m => energy_bound p m (w m) (hw m) (hp m) f (h m))
  exact ⟨f i,hf i,hi⟩

/-- A common deterministic permutation attains a polynomial fraction of any
collection of feasible mask-wise prefix packings. -/
theorem packing_lower (w : Mask n → Bits n → ℝ) (hw : ∀ m, feasible p m (w m)) :
    ∃ f, Transmits f ∧ average μ (fun m => ∑ x, w m x) / (4*(n+1:ℝ)) ≤
      average μ (fun m => overlap p m f) := by
  let a := (2*(n+1:ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  obtain ⟨f,hf,he⟩ := retained_mass p μ hμ (fun m x => a*w m x)
    (fun m x => mul_nonneg ha.le ((hw m).1 x))
    (fun m x => (mul_le_of_le_one_left ((hw m).1 x) ha1).trans ((hw m).2.1 x))
  refine ⟨f,hf,le_trans ?_ he⟩
  unfold average
  rw [div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun m _ => ?_
  dsimp only
  rw [mul_assoc, ← mul_sum,energy_scale]
  apply mul_le_mul_of_nonneg_left _ (hμ m)
  have hb := mul_le_mul_of_nonneg_left (energy_feasible p m (hw m)) (sq_nonneg a)
  apply le_trans _ (sub_le_sub_left hb _)
  apply le_of_eq; unfold a; field_simp; ring

omit hμ in
theorem packing_upper {f : Bits n → Bits n} (hf : Causal f) :
    ∃ w : Mask n → Bits n → ℝ, (∀ m, feasible p m (w m)) ∧
      average μ (fun m => ∑ x, w m x) = average μ (fun m => overlap p m f) := by
  have h := fun m => exists_packing p m hf
  choose w hw he using h
  exact ⟨w,hw,congrArg (average μ) (funext he)⟩

/-- A finite sandwich for the best KL divergence. No limiting distribution
or stationarity assumption on the mask or on the source is used. -/
theorem entropy_sandwich :
    (∀ f, Causal f → average μ (fun m => expect p (fun x => peak p m x +
      log (survival p m (tau p m x)))) ≤ average μ (fun m => divergence p m f)) ∧
    ∃ f, Transmits f ∧ average μ (fun m => divergence p m f) ≤
      average μ (fun m => expect p (peak p m) + log (n+1:ℝ)) := by
  constructor
  · exact fun _ hf => sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (shared_mask_converse p m hf) (hμ m)
  obtain ⟨I,fi,ne,f,hf,h⟩ := family n
  let _ : Fintype I := fi
  let _ : Nonempty I := ne
  obtain ⟨i,hi⟩ := select μ hμ (fun i m => -divergence p m (f i))
    (fun m => -(expect p (peak p m) + log (n+1:ℝ))) (by
      intro m; rw [sum_neg_distrib,mul_neg,neg_le_neg_iff]; exact entropy_average p m f h)
  simp only [average,mul_neg,sum_neg_distrib,neg_le_neg_iff] at hi
  exact ⟨f i,hf i,hi⟩

omit hμ in
theorem attained :
    ∃ f : Bits n → Bits n, Transmits f ∧ ∀ g, Transmits g →
      average μ (fun m => overlap p m g) ≤ average μ (fun m => overlap p m f) := by
  let s := (univ : Finset (Bits n → Bits n)).filter Transmits
  have h : s.Nonempty := by
    refine ⟨id,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i x y _; simp
  obtain ⟨f,hf,he⟩ := exists_max_image s (fun f => average μ (fun m => overlap p m f)) h
  exact ⟨f,(mem_filter.mp hf).2,fun g hg => he g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

def bestOverlap := average μ (fun m => overlap p m (attained p μ).choose)

/-- Bounds on the optimum using only events of the input and mask. In the
lower bound, each prefix can use a different suffix survival test. -/
theorem barrier_sandwich (b : Mask n → Barrier n) (A : Mask n → ℝ) (η : ℝ)
    (hc : ∀ m x, (b m).keep x → (b m).cost p m x ≤ η) :
    average μ (fun m => prob p (b m).keep) * (1-η) ≤ bestOverlap p μ ∧
    bestOverlap p μ ≤ average μ (fun m => prob p (fun x => peak p m x ≤ A m) + exp (-A m)) := by
  obtain ⟨f,hf,he⟩ := retained_mass p μ hμ (fun m => (b m).weight p)
    (fun m => (b m).nonneg p) (fun m => (b m).le_mass p)
  constructor
  · apply le_trans _ (he.trans ((attained p μ).choose_spec.2 f hf))
    unfold average; rw [sum_mul]
    refine sum_le_sum fun m _ => ?_
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (hμ m)
    have ht := (b m).energy_le p m (hc m)
    change prob p (b m).keep * (1-η) ≤ prob p (b m).keep - _
    linarith
  · unfold bestOverlap average
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hμ m)
    exact overlap_barrier p m (attained p μ).choose_spec.1.causal (A m)

omit hμ in
/-- Transfer of a common barrier asymptotic to an actual optimal causal encoder.
The probability estimates in the hypotheses involve no encoder variables. -/
theorem overlap_limit (P : ∀ n, Source n) (M : ∀ n, Mask n → ℝ)
    (hm : ∀ n m, 0 ≤ M n m) (b : ∀ n, Mask n → Barrier n)
    (A : ∀ n, Mask n → ℝ) (η scale : ℕ → ℝ) {c : ℝ}
    (hs : ∀ᶠ n in atTop, 0 ≤ scale n)
    (hc : ∀ᶠ n in atTop, ∀ m x, (b n m).keep x → (b n m).cost (P n) m x ≤ η n)
    (he : Tendsto η atTop (𝓝 0))
    (hl : Tendsto (fun n => scale n * average (M n)
      (fun m => prob (P n) (b n m).keep)) atTop (𝓝 c))
    (hu : Tendsto (fun n => scale n * average (M n)
      (fun m => prob (P n) (fun x => peak (P n) m x ≤ A n m) + exp (-A n m))) atTop (𝓝 c)) :
    Tendsto (fun n => scale n * bestOverlap (P n) (M n)) atTop (𝓝 c) := by
  have hl' := hl.mul ((tendsto_const_nhds (x := (1:ℝ))).sub he)
  rw [sub_zero,mul_one] at hl'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu
  · filter_upwards [hs,hc] with n hn ht
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (barrier_sandwich (P n) (M n) (hm n) (b n) (A n) _ ht).1 hn
  · filter_upwards [hs,hc] with n hn ht
    exact mul_le_mul_of_nonneg_left (barrier_sandwich (P n) (M n) (hm n) (b n) (A n) _ ht).2 hn

end
end CriticalOverlap
