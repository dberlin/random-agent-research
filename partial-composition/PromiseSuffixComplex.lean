module

public import PromiseSuffixEntire

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {φ : Cube ι → ℝ} {v T : ι → ℝ} {d : ℕ}
  {L : ℝ} {p : (ι → ℝ) → ℝ}

def theta (T v : ℝ) (b : Bool) (z : ℂ) := (T:ℂ) * (1 + (sgn b:ℂ) * v * z)/2

lemma theta_estimate {T v L M : ℝ} (h : |T*v/2| ≤ L) (b : Bool) {z : ℂ} (hz : |z.im| ≤ M) :
    |(theta T v b z).im| ≤ L*M := by
  have e : (theta T v b z).im = T*v/2 * sgn b * z.im := by
    rw [theta,Complex.div_ofNat_im,Complex.im_ofReal_mul,Complex.add_im,Complex.one_im,zero_add,
      ← Complex.ofReal_mul,Complex.im_ofReal_mul]
    ring
  rw [e,abs_mul,abs_mul,abs_sgn,mul_one]
  exact mul_le_mul h hz (abs_nonneg _) ((abs_nonneg _).trans h)

structure AnalyticTest (rule : Finset ι → ℕ → Prop) (p : (ι → ℝ) → ℝ) (L : ℝ) (F : (ι → ℂ) → ℂ) : Prop where
  trace : ∀ x : ι → ℝ, F (fun i => x i) = p x
  analytic : ∀ {a : ℂ} (X : ι → ℂ → ℂ), (∀ i, AnalyticAt ℂ (X i) a) →
    AnalyticAt ℂ (fun w => F (fun i => X i w)) a
  zeros : ∀ {a : ℂ} {k : ℕ} {A : Finset ι} (X : ι → ℂ → ℂ), rule A k →
    (∀ i, AnalyticAt ℂ (X i) a) → (∀ i ∈ A, X i a = 0) →
    k ≤ analyticOrderAt (fun w => F (fun i => X i w)) a
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ι → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ i, |(z i).im| ≤ M) →
    ‖F z‖ ≤ C * Real.exp (L*M)

abbrev ComplexTest (φ : Cube ι → ℝ) (p : (ι → ℝ) → ℝ) (L : ℝ) (F : (ι → ℂ) → ℂ) :=
  AnalyticTest (Requires φ) p L F

lemma complex_pure (a : ℝ) (n : ι → ℕ) (f : ι → ℝ → ℝ) (cost : ∑ i, n i ≤ d)
    (each : ∀ i, Endpoint.Trig (n i) (f i)) (φ : Cube ι → ℝ)
    (pos : 0 ≤ L) (cap : ∀ i, |T i * v i / 2| ≤ L) :
    ∃ F, ComplexTest φ (score φ T v (fun t => a * ∏ i, f i (t i))) (d*L) F := by
  choose G C e using fun i => extend_phase (each i)
  let U (x : ι → ℂ) (i : ι) (b : Bool) := G i (theta (T i) (v i) b (x i))
  let F := fun x => (a:ℂ) * signedProduct φ (U x)
  have analytic {b : ℂ} (X : ι → ℂ → ℂ) (hx : ∀ i, AnalyticAt ℂ (X i) b) (i : ι) (s : Bool) :
      AnalyticAt ℂ (fun w => U (fun j => X j w) i s) b := by
    have h := (e i).entire.analyticAt (theta (T i) (v i) s (X i b))
    exact h.comp (f:=fun w => theta (T i) (v i) s (X i w)) (by unfold theta; fun_prop)
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x
    simp only [F,signedProduct,score,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
    apply sum_congr rfl
    intro z _
    have eq (i : ι) : U (fun j => x j) i (z i) = (f i (phase T v z x i) : ℂ) := by
      rw [← (e i).trace]
      simp [U,phase,theta]
    simp only [eq]; ring
  · intro b X hx
    let u i s w := U (fun j => X j w) i s
    have terms : ∀ i s, AnalyticAt ℂ (u i s) b := analytic X hx
    change AnalyticAt ℂ (fun w => (a:ℂ) * signedProduct φ (fun i s => u i s w)) b
    unfold signedProduct
    fun_prop
  · intro b k A X req hx kill
    let u i s w := U (fun j => X j w) i s
    have eq (i : ι) (hi : i ∈ A) : u i true b = u i false b := by simp [u,U,theta,kill i hi]
    have order := signed_order req u (analytic X hx) eq
    have all : AnalyticAt ℂ (fun w => signedProduct φ (fun i s => u i s w)) b := by
      have terms : ∀ i s, AnalyticAt ℂ (u i s) b := analytic X hx
      unfold signedProduct
      fun_prop
    have con : AnalyticAt ℂ (fun _ : ℂ => (a:ℂ)) b := analyticAt_const
    change (k:ℕ∞) ≤ analyticOrderAt (fun w => (a:ℂ) * signedProduct φ (fun i s => u i s w)) b
    rw [analyticOrderAt_fun_mul con all]
    exact order.trans le_add_self
  have nn : ∀ i, 0 ≤ C i := fun i => (e i).nonneg
  have sum_nn : 0 ≤ ∑ z, ‖(φ z:ℂ)‖ * ∏ i, C i :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => nn i)
  refine ⟨‖(a:ℂ)‖ * ∑ z, ‖(φ z:ℂ)‖ * ∏ i, C i, mul_nonneg (norm_nonneg _) sum_nn,?_⟩
  intro x M hm hx
  unfold F signedProduct
  rw [norm_mul,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro z _
  rw [norm_mul,norm_prod,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i, C i * Real.exp (n i * (L*M)) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact ((e i).bound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (theta_estimate (cap i) (z i) (hx i)) (Nat.cast_nonneg _))) (nn i))
    _ ≤ _ := by
      rw [prod_mul_distrib,← Real.exp_sum,← sum_mul,← Nat.cast_sum,mul_assoc (d:ℝ)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cost) (mul_nonneg pos hm)))
        (prod_nonneg fun i _ => nn i)

theorem complex_tensor (h : Tensor ι d p) (φ : Cube ι → ℝ) (pos : 0 ≤ L)
    (cap : ∀ i, |T i * v i / 2| ≤ L) : ∃ F, ComplexTest φ (score φ T v p) (d*L) F := by
  induction h with
  | pure a n f cost each => exact complex_pure a n f cost each φ pos cap
  | add _ _ ea eb =>
    obtain ⟨F,a⟩ := ea
    obtain ⟨G,b⟩ := eb
    refine ⟨fun x => F x + G x,?_,?_,?_,?_⟩
    · intro x
      rw [a.trace,b.trace]
      simp only [score,mul_add,sum_add_distrib,Complex.ofReal_add]
    · intro z X hx; exact (a.analytic X hx).add (b.analytic X hx)
    · intro z k S X req hx zero
      exact (le_min (a.zeros X req hx zero) (b.zeros X req hx zero)).trans le_analyticOrderAt_add
    obtain ⟨A,ha,ba⟩ := a.bound
    obtain ⟨B,hb,bb⟩ := b.bound
    refine ⟨A+B,add_nonneg ha hb,?_⟩
    intro z M hm hz
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ba z M hm hz) (bb z M hm hz))

end PartialComposition.Suffix
