import TreeModel

noncomputable section
namespace RestrictionEnvelope.Tree
open Real Finset
open scoped Classical
variable {Ω ι : Type} [Fintype ι] [DecidableEq ι]

private def kernel (S : Finset ι) (p : ℝ) (x y : ι → Bool) :=
  ∏ i, transition (if i ∈ S then p else 0) (x i) (y i)

private theorem kernel_nonneg (S : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x y : ι → Bool) : 0 ≤ kernel S p x y := by
  apply prod_nonneg
  intro i _
  unfold transition
  split_ifs <;> linarith

private theorem transition_sum (a : Bool) (p : ℝ) : ∑ b, transition p a b = 1 := by
  cases a <;> simp [transition]

private theorem kernel_sum (S : Finset ι) (p : ℝ) (x : ι → Bool) :
    ∑ y, kernel S p x y = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => transition (if i ∈ S then p else 0) (x i) b)]
  simp only [transition_sum, prod_const_one]

variable (w : Ω → ℝ) (X : Ω → ι → Bool) (J : Ω → Finset ι) {γ η : ℝ}

theorem outputLaw_nonneg (hw : ∀ x, 0 ≤ w x) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (z : Ω × (ι → Bool)) : 0 ≤ outputLaw w X J γ z :=
  mul_nonneg (hw z.1) (kernel_nonneg (J z.1) hg hg' (X z.1) z.2)

theorem outputLaw_sum (γ : ℝ) (x : Ω) : ∑ y, outputLaw w X J γ (x,y) = w x := by
  change ∑ y, w x * kernel (J x) γ (X x) y = w x
  rw [← mul_sum, kernel_sum, mul_one]

/-- Integrating a single coordinate against the entire product law. -/
private theorem outputLaw_bit (γ : ℝ) (x : Ω) (i : ι) (f : Bool → ℝ) :
    ∑ y, outputLaw w X J γ (x,y) * f (y i) =
      w x * ∑ b, transition (if i ∈ J x then γ else 0) (X x i) b * f b := by
  let g (k : ι) (b : Bool) := transition (if k ∈ J x then γ else 0) (X x k) b
  let t (k : ι) (b : Bool) := g k b * (if i = k then f b else 1)
  calc
    _ = w x * ∑ y : ι → Bool, ∏ k, t k (y k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      unfold t
      rw [prod_mul_distrib, Fintype.prod_ite_eq i (fun k => f (y k)), ← mul_assoc]
      rfl
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) t, prod_eq_single i]
      · simp [t, g]
      · intro k _ hk
        simp only [t, g, ite_eq_right (Ne.symm hk), mul_one, transition_sum]
      · simp

theorem outputLaw_flip (γ : ℝ) (x : Ω) (i : ι) :
    (∑ y, if y i ≠ X x i then outputLaw w X J γ (x,y) else 0) =
      if i ∈ J x then w x * γ else 0 := by
  have h := outputLaw_bit w X J γ x i (fun b => if b ≠ X x i then 1 else 0)
  cases hx : X x i <;> simpa [Fintype.sum_bool, transition, hx, mul_ite] using h

theorem agree_outside {x : Ω} {y : ι → Bool} (h : outputLaw w X J γ (x,y) ≠ 0)
    (i : ι) (hi : i ∉ J x) : y i = X x i := by
  by_contra hn
  apply h
  unfold outputLaw
  rw [prod_eq_zero (mem_univ i) (by simp [transition, hi, hn]), mul_zero]

variable [Fintype Ω]

/-- Cross-entropy against a product channel on a possibly larger set `K`.
The expected number of changes still comes from the actual channel on `J`. -/
private theorem expected_cost (K : Ω → Finset ι) (hK : ∀ x, J x ⊆ K x)
    (γ : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (∑ z, outputLaw w X J γ z * (-log (kernel (K z.1) p (X z.1) z.2))) / log 2 =
      volume w J * γ * (-logTwo p + logTwo (1-p)) + volume w K * (-logTwo (1-p)) := by
  let f (x : Ω) (i : ι) (b : Bool) :=
    -log (transition (if i ∈ K x then p else 0) (X x i) b)
  have expand (x : Ω) (y : ι → Bool) :
      outputLaw w X J γ (x,y) * (-log (kernel (K x) p (X x) y)) =
        ∑ i, outputLaw w X J γ (x,y) * f x i (y i) := by
    by_cases h : outputLaw w X J γ (x,y) = 0
    · simp [h]
    unfold kernel
    rw [log_prod, ← sum_neg_distrib, mul_sum]
    intro i _
    by_cases hi : i ∈ K x
    · rw [ite_eq_left hi]
      unfold transition
      split <;> linarith
    · rw [ite_eq_right hi, agree_outside w X J h i (fun hj => hi (hK x hj))]
      simp [transition]
  have bit (x : Ω) (i : ι) :
      ∑ y, outputLaw w X J γ (x,y) * f x i (y i) = w x *
        ((if i ∈ J x then γ * (-log p + log (1-p)) else 0) +
          (if i ∈ K x then -log (1-p) else 0)) := by
    rw [outputLaw_bit]
    congr 1
    by_cases hi : i ∈ J x
    · cases hx : X x i <;> simp [f, transition, hi, hK x hi, hx] <;> ring
    · cases hx : X x i <;> by_cases hk : i ∈ K x <;>
        simp [f, transition, hi, hk, hx]
  rw [Fintype.sum_prod_type]
  simp only [expand]
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [sum_comm]
  simp only [bit, ← mul_sum, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  unfold volume logTwo
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Conditioning on the word, rather than its sample index, preserves the
kernel because the mask is constant on each word fibre. -/
private theorem joint_mass (γ : ℝ) (hJ : ∀ x y, X x = X y → J x = J y)
    (x : Ω) (y : ι → Bool) :
    fibreMass (outputLaw w X J γ) (fun z => (X z.1, z.2)) (X x,y) =
      fibreMass (outputLaw w X J γ) (fun z => X z.1) (X x) * kernel (J x) γ (X x) y := by
  unfold fibreMass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro u _
  by_cases hu : X u = X x
  · simp only [Prod.mk.injEq, hu, true_and, ite_true, sum_ite_eq', mem_univ, outputLaw_sum]
    change w u * kernel (J u) γ (X u) y = _
    rw [hu, hJ u x hu]
  · simp [hu]

theorem outputLaw_forward (hw : ∀ x, 0 ≤ w x) (hg : 0 < γ) (hg' : γ < 1)
    (hJ : ∀ x y, X x = X y → J x = J y) :
    conditionalEntropy (outputLaw w X J γ) Prod.snd (fun z => X z.1) =
      volume w J * binary γ := by
  refine Eq.trans ?_ ((expected_cost w X J J (fun _ => Subset.rfl) γ hg hg').trans ?_)
  · unfold conditionalEntropy
    congr 1
    apply sum_congr rfl
    rintro ⟨x, y⟩ _
    rcases (outputLaw_nonneg w X J hw hg.le hg'.le (x,y)).eq_or_lt with h | h
    · simp [← h]
    have hm := h.trans_le (atom_le_mass (outputLaw_nonneg w X J hw hg.le hg'.le)
      (fun z => X z.1) (x,y))
    have hk : kernel (J x) γ (X x) y ≠ 0 := (mul_ne_zero_iff.mp h.ne').2
    rw [joint_mass w X J γ hJ, log_mul hm.ne' hk]
    ring
  · unfold binary
    ring

private theorem log2_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)

/-- The chord between 1 and 1/2 gives the factor two in bits. -/
private theorem stay_cost {p : ℝ} (hp : 0 < p) (hh : p ≤ 1/2) :
    -logTwo (1-p) ≤ 2*p := by
  have h : 0 < 1-p := by linarith
  have bound (t : ℝ) (ht : 0 < t) :
      (log t - log (1-p)) * (1-p) ≤ t - (1-p) := by
    have hl := log_le_sub_one_of_pos (div_pos ht h)
    rw [log_div ht.ne' h.ne'] at hl
    have := mul_le_mul_of_nonneg_right hl h.le
    rwa [sub_mul (t / (1-p)), div_mul_cancel₀ _ h.ne', one_mul] at this
  have a := bound 1 one_pos
  have b := bound (1/2) (by norm_num)
  rw [log_one] at a
  rw [log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one] at b
  unfold logTwo
  rw [← neg_div, div_le_iff₀ log2_pos]
  apply le_of_mul_le_mul_right _ h
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1-2*p by linarith),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 2*p by positivity)]

/-- Test the reverse channel with independent flips of probability `γ*η`
on all of `F`. Every positive joint atom agrees outside `F`. -/
theorem outputLaw_reverse (F : Finset ι) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hg : 0 < γ) (hg' : γ < 1) (hF : ∀ x, J x ⊆ F) (he : 0 < η) (he' : η ≤ 1)
    (hh : γ*η ≤ 1/2) :
    conditionalEntropy (outputLaw w X J γ) (fun z => X z.1) Prod.snd ≤
      volume w J * γ * (-logTwo (γ*η)) + 2*γ*η*F.card := by
  have hp := mul_pos hg he
  have hp' := (mul_le_of_le_one_right hg.le he').trans_lt hg'
  have hn := outputLaw_nonneg w X J hw hg.le hg'.le
  let q (y b : ι → Bool) := kernel F (γ*η) b y
  have norm (y : ι → Bool) : ∑ b, q y b ≤ 1 := by
    have eq (b : ι → Bool) : q y b = kernel F (γ*η) y b := by
      unfold q kernel
      apply prod_congr rfl
      intro i _
      simp only [transition, eq_comm]
    simp only [eq, kernel_sum, le_refl]
  have supp (y b : ι → Bool)
      (h : 0 < fibreMass (outputLaw w X J γ) (fun z => (z.2, X z.1)) (y,b)) :
      0 < q y b := by
    unfold fibreMass at h
    rw [sum_pos_iff_of_nonneg] at h
    · obtain ⟨⟨x, v⟩, _, hv⟩ := h
      split at hv
      next e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        apply prod_pos
        intro i _
        by_cases hi : i ∈ F
        · rw [ite_eq_left hi]
          unfold transition
          split <;> linarith
        · simp [transition, hi, agree_outside w X J hv.ne' i (fun hj => hi (hF x hj))]
      next => exact (lt_irrefl _ hv).elim
    · intro z _
      split
      · exact hn z
      · exact le_rfl
  refine (gibbs_finite _ _ _ univ (fun _ => mem_univ _) hn q
    (fun y b => kernel_nonneg F hp.le hp'.le b y) norm supp).trans ?_
  unfold q
  rw [expected_cost w X J (fun _ => F) hF γ hp hp']
  have vol : volume w (fun _ => F) = F.card := by
    unfold volume
    rw [← sum_mul, hs, one_mul]
  rw [vol]
  have hv : 0 ≤ volume w J := sum_nonneg fun x _ => mul_nonneg (hw x) (by positivity)
  have hl : logTwo (1-γ*η) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (log_nonpos (by linarith) (by linarith)) log2_pos.le
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hg.le) hl,
    mul_le_mul_of_nonneg_left (stay_cost hp hh) (Nat.cast_nonneg (α := ℝ) F.card)]

#print axioms outputLaw_nonneg
#print axioms outputLaw_sum
#print axioms outputLaw_flip
#print axioms agree_outside
#print axioms outputLaw_forward
#print axioms outputLaw_reverse
end RestrictionEnvelope.Tree
