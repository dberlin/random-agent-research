module

public import PromiseSuffixRepeat
public import PromiseTotalFibres
public import JointSupport

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset ProductLaw ParityReset Weighted FractionalPacking
open scoped Classical
variable {ι : Type} [Fintype ι] {φ : Cube ι → ℝ} {f : Promise (Cube ι)}
  {w b : ι → ℕ} {k : ℕ → ℕ}

lemma Aligned.cheap (h : Aligned f φ) (positive : ∀ i, 0 < w i) :
    ∃ S : Finset ι, (∑ z, φ z*walsh S z) ≠ 0 ∧ (∑ i ∈ S, w i) ≤ price w f := by
  obtain ⟨p,budget,_,margin⟩ := (fibres_iff positive f (price w f)).mp (price_eq positive f).ge
  have corr : 1/3 ≤ ∑ z, φ z*p z := by
    calc
      _ = ∑ z, |φ z| * (1/3) := by rw [← sum_mul,h.mass,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro z _
        by_cases e : φ z = 0
        · simp [e]
        obtain ⟨s,hs⟩ := h.legal z e
        have a := mul_le_mul_of_nonneg_left (margin z s hs) (abs_nonneg (φ z))
        apply a.trans_eq
        rw [← h.correct z s hs]
        calc
          _ = φ z*p z*(sgn s)^2 := by ring
          _ = _ := by rw [sgn_sq,mul_one]
  by_contra! miss
  have zero (S : Finset ι) : walshCoeff p S * (∑ z, φ z*walsh S z) = 0 := by
    by_cases a : walshCoeff p S = 0
    · exact mul_eq_zero_of_left a _
    have cost := JointProfile.support_cost budget (S:=S) (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun e => (miss S e).not_ge cost)
  have eq : (∑ z, φ z*p z) = ∑ S : Finset ι, walshCoeff p S * (∑ z, φ z*walsh S z) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [walsh_expansion p z,mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  rw [eq,sum_eq_zero (fun S _ => zero S)] at corr
  norm_num at corr

omit [Fintype ι] in
lemma suffix_count (S : Finset ι) (G : Finset ℕ) (levels : ∀ i, 2^(b i) ≤ w i)
    (many : ∀ j ∈ G, k j ≤ (S.filter fun i => j ≤ b i).card) :
    ∑ j ∈ G, 2^j*k j ≤ 2*∑ i ∈ S, w i := by
  have geom (n : ℕ) : ∑ j ∈ range (n+1), 2^j ≤ 2*2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; omega
  calc
    _ ≤ ∑ j ∈ G, ∑ i ∈ S, if j ≤ b i then 2^j else 0 := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (many j hj)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      have sub : G.filter (fun j => j ≤ b i) ⊆ range (b i+1) := fun j hj =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
        ((geom _).trans (Nat.mul_le_mul_left _ (levels i)))

/-- This is a lower bound on weighted degree, not on physical degree.
Combined with `Requires.replicate` the same certificate survives totalization. -/
theorem aligned_lower (h : Aligned f φ) (levels : ∀ i, 2^(b i) ≤ w i)
    (G : Finset ℕ) (req : ∀ j ∈ G, Requires φ (univ.filter fun i => j ≤ b i) (k j)) :
    ∑ j ∈ G, 2^j*k j ≤ 2*price w f := by
  obtain ⟨S,nz,cheap⟩ := h.cheap (w:=w) (fun i => lt_of_lt_of_le (by positivity) (levels i))
  apply le_trans _ (Nat.mul_le_mul_left 2 cheap)
  apply suffix_count S G levels
  intro j hj
  have e : S ∩ (univ.filter fun i => j ≤ b i) = S.filter fun i => j ≤ b i := by ext; simp
  simpa only [e] using req j hj S nz

theorem repeated_lower (M : ℕ) (h : Aligned f φ) (levels : ∀ i, 2^(b i) ≤ w i)
    (G : Finset ℕ) (req : ∀ j ∈ G, Requires φ (univ.filter fun i => j ≤ b i) (k j)) :
    M*(∑ j ∈ G, 2^j*k j) ≤ 2*price (fun a : Fin M × ι => w a.2) (total M f) := by
  have all (j) (hj : j ∈ G) : Requires (repeated M φ)
      (univ.filter fun a : Fin M × ι => j ≤ b a.2) (M*k j) := by
    have eq : (univ.filter fun a : Fin M × ι => j ≤ b a.2) =
        (univ : Finset (Fin M)) ×ˢ (univ.filter fun i => j ≤ b i) := by ext; simp
    rw [eq]
    exact (req j hj).replicate M
  have a := aligned_lower (b:=fun x : Fin M × ι => b x.2) (w:=fun x => w x.2)
    (k:=fun j => M*k j) (h.replicate M) (fun x => levels x.2) G all
  rw [mul_sum]
  exact le_trans (sum_le_sum (fun j _ => (mul_left_comm M (2^j) (k j)).le)) a

end PartialComposition.Suffix
