module
public import MixedCertifiedSlice
public import MixedSketchMain

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Sketch MixedInput ProductPanel Counted Finset
variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

noncomputable def estimator (j : ℕ) (u : Fin n → Bool) :=
  (cmassEst (slice P D U O q jo ht) j u).val

theorem accurate (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (one : τ ≤ 1) :
    EstimatorAccurate (estimator P D U O q jo ht) (fR P) τ := by
  intro j _ u
  rw [← mTrueQ_eq_mass, ← Rat.cast_sub, ← Rat.cast_abs]
  have eq : estimator P D U O q jo ht j u = ∑ l ∈ Finset.range (2*j+1),
      (-1:ℚ)^l * (slice P D U O q jo ht j u l).val := by
    rw [estimator,cmassEst,csum_val,← list_sum_range]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [neg_one_pow_mul]
    simp only [bind_val]
    split <;> simp
  have goal : |estimator P D U O q jo ht j u - mTrueQ P j u| ≤ τ^2/4 := by
    rw [eq,← m_sum_slices,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _l ∈ Finset.range (2*j+1), tol τ j)
      (sum_le_sum fun l _ => ?_) ?_)
    · rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← mSlice_true P j u l]
      exact slice_spec P D U O q jo ht j u l hd hu hr one
    · rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      unfold tol
      have : (2*(j:ℚ)+1) ≠ 0 := by positivity
      field_simp
      nlinarith [sq_nonneg τ]
  have result := (Rat.cast_le (K:=ℝ)).mpr goal
  push_cast at result ⊢
  exact result

noncomputable def run : Counted (List (Row n)) := csketch (slice P D U O q jo ht) τ

/-- The supplied width affects both copies and their exemption tests.
    Only the analysis uses the additive representations or the rank bound. -/
theorem recovery (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (promise : MPromise P τ X Y δ r) :
    let rows := (run P D U O q jo ht).val
    Reduced rows ∧ (∀ z, Ker rows z ↔ ∀ x, fR P (sh x z) = fR P x) ∧
    (∀ x y, (∀ pr ∈ rows, dotZ pr.2 x = dotZ pr.2 y) → fR P x = fR P y) ∧
    (∀ x, fR P (place rows fun qr => dotZ qr x) = fR P x) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → fR P x = fR P y) →
      rows.length ≤ Fintype.card M ∧ 2^rows.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → fR P x = fR P y) → rows.length ≤ A.rank) := by
  classical
  have one := promise.tau_le_one ht
  obtain ⟨cover,support⟩ := search_final (accurate P D U O q jo ht hd hu hr one) (sum_fR_sq P) one ht
  intro rows
  let labels := search (estimator P D U O q jo ht) (3*τ^2/4) n
  have result : rows = eliminate labels := by
    simp only [rows,run,csketch,bind_val,searchThreshold_val,celimFrom_val,csearch_val]; rfl
  have red : Reduced rows := result.symm ▸ eliminate_reduced labels
  have kernel (z) : Ker rows z ↔ ∀ x, fR P (sh x z) = fR P x := by
    rw [result,eliminate_ker]
    constructor
    · intro h
      by_contra ne
      rw [not_forall] at ne
      obtain ⟨u,bad,heavy⟩ := promise.large_coefficient ht z ne
      exact one_ne_zero (bad.symm.trans (h u (cover u heavy)))
    · intro h u member
      refine dot_period_of_coef_ne_zero _ z u h ?_
      intro zero
      have hh := support u member
      rw [zero] at hh
      have pos : (0:ℝ) < τ := by exact_mod_cast ht
      nlinarith
  have forward := fun z => (kernel z).mp
  have backward := fun z => (kernel z).mpr
  exact ⟨red,kernel,determined _ forward,decode _ red forward,
    fun _ _ Q ok => ⟨queries_lower_bound _ red backward Q ok,answers_lower_bound _ red backward Q ok⟩,
    fun _ A ok => rank_lower_bound _ red backward A ok⟩

end ThresholdCounting.Mixed.CertifiedDouble
