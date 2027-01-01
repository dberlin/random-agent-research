module

public import PromiseSuffixTensor
public import Recovery
public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Endpoint Spectral Round
open scoped Classical
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {time : ι → ℝ} {d : ℕ}
  {row : (i : ι) → ℝ → Cube (J i) → ℝ} {f : Promise (Cube ι)} {φ : Cube ι → ℝ}

structure Test (f : Promise (Cube ι)) (φ : Cube ι → ℝ) : Prop where
  mass : ∑ z, |φ z| = 1
  legal : ∀ z, φ z ≠ 0 → ∃ b, f z = some b
  corr : 1/2 ≤ ∑ z, φ z * label f z

def phase (time v : ι → ℝ) (z : Cube ι) (x : ι → ℝ) (i : ι) :=
  time i * (1 + sgn (z i) * v i * x i) / 2

def score (φ : Cube ι → ℝ) (time v : ι → ℝ) (P : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  ∑ z, φ z * P (phase time v z x)

lemma cap (test : Test f φ) (time v : ι → ℝ) {P : (ι → ℝ) → ℝ}
    (h : ∀ x, |P x| ≤ 1) (x : ι → ℝ) : |score φ time v P x| ≤ 1 := by
  unfold score
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ test.mass.le)
  apply sum_le_sum
  intro z _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h _)

lemma payoff (test : Test f φ) {a : Cube ι → ℝ} (hit : ∀ z b, f z = some b → |a z - sgn b| ≤ 1/8) :
    3/8 ≤ ∑ z, φ z * a z := by
  have diff : ∑ z, (φ z * label f z - φ z * a z) ≤ ∑ z, |φ z| * (1/8) := by
    apply sum_le_sum
    intro z _
    by_cases e : φ z = 0
    · simp [e]
    obtain ⟨b,k⟩ := test.legal z e
    rw [← mul_sub,show label f z = sgn b by simp [label,k]]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hit _ _ k) (abs_nonneg _)
  rw [sum_sub_distrib,← sum_mul,test.mass] at diff
  linarith only [diff,test.corr]

variable (system : ∀ i, Bridge (ordinary (J i)) (g i) (time i) (row i))
include system

lemma row_mass (u : ι → ℝ) : (∑ x : Blocks J, ∏ i, row i (u i) (x i)) = 1 := by
  rw [← Fintype.prod_sum (κ:=fun i => Cube (J i)) (fun i x => row i (u i) x)]
  exact prod_eq_one (fun i _ => (system i).mass _)

lemma contract {p : Blocks J → ℝ} {a : ℝ} (u : ι → ℝ)
    (every : ∀ x, (∏ i, row i (u i) (x i)) ≠ 0 → |p x| ≤ a) :
    |average row p u| ≤ a := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x : Blocks J, a * ∏ i, row i (u i) (x i) := by
      apply sum_le_sum
      intro x _
      by_cases e : (∏ i, row i (u i) (x i)) = 0
      · simp [e]
      have nn : 0 ≤ ∏ i, row i (u i) (x i) := prod_nonneg fun i _ => (system i).nonneg _ _
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_right (every x e) nn
    _ = _ := by rw [← mul_sum,row_mass system,mul_one]

lemma phase_exact {v : ι → ℝ} (hv : ∀ i, 0 < v i) (z : Cube ι) (x : Blocks J)
    (nonzero : (∏ i, row i (phase time v z (fun j => (v j)⁻¹) i) (x i)) ≠ 0) : complete g x z := by
  intro i
  by_contra bad
  apply nonzero
  apply prod_eq_zero (mem_univ i)
  unfold phase
  rw [mul_assoc,mul_inv_cancel₀ (hv i).ne',mul_one]
  cases h : z i <;> rw [h] at bad
  · simp only [sgn,Bool.false_eq_true,ite_false,add_neg_cancel,mul_zero,zero_div]
    exact (system i).start _ bad
  norm_num [sgn]
  exact (system i).finish _ bad

lemma high_value {v : ι → ℝ} (hv : ∀ i, 0 < v i) (test : Test f φ) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) d p (7/8)) :
    3/8 ≤ score φ time v (average row p) (fun i => (v i)⁻¹) := by
  unfold score
  apply payoff test
  intro z b e
  let u := phase time v z (fun i => (v i)⁻¹)
  have move : average row (fun x => p x - sgn b) u = average row p u - sgn b := by
    simp only [average,sub_mul,sum_sub_distrib,← mul_sum,row_mass system,mul_one]
  change |average row p u - sgn b| ≤ 1/8
  rw [← move]
  apply contract system
  intro x nz
  have eq := (complete_value f (phase_exact system hv z x nz)).trans e
  have low := h.2.2 x b eq
  have bound := abs_le.mp (h.2.1 x)
  cases b <;> norm_num [sgn] at low ⊢ <;> rw [abs_le] <;> constructor <;> linarith

omit system [∀ i, Fintype (J i)] in
lemma amplify {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) d p (1/3)) :
    Approx (blocks J) (composition f g) (3^8*d) (fun x => iter 8 (p x)) (7/8) := by
  refine ⟨iter_deg h.1 8,fun x => preserves (h.2.1 x) _,?_⟩
  intro x b eq
  let u := sgn b*p x
  have low : 1/3 ≤ u := h.2.2 x b eq
  have hi : u ≤ 1 := (le_abs_self _).trans (by unfold u; rw [abs_mul,abs_sgn,one_mul]; exact h.2.1 x)
  have nn : 0 ≤ u := by linarith
  have h1 := bounded nn hi 8
  have lim := convergence nn hi 8
  have boost : 7/8 ≤ iter 8 u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h1.2),
      mul_nonneg (sub_nonneg.mpr low) (nn.trans h1.1)]
  unfold u at boost
  cases b <;> simpa only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,Round.odd] using boost

omit system in
theorem signed_tensor (test : Test f φ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (both : ∀ i, Unbounded.Nonconstant (g i)) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) d p (1/3)) :
    ∃ T P, (∀ i, 0 < T i ∧ T i * Unbounded.udeg (ordinary (J i)) (g i) (1/3) ≤ Real.pi*(4*3^36)) ∧
      Tensor ι (3^8*d) P ∧ (∀ x, |score φ T v P x| ≤ 1) ∧ 3/8 ≤ score φ T v P (fun i => (v i)⁻¹) := by
  choose T R law price using fun i => promise_bridge (ordinary (J i)) (both i)
  have h' := amplify h
  exact ⟨T,_,fun i => ⟨(law i).positive,price i⟩,joint law h'.1,
    cap test T v (fun u => contract law u (fun x _ => h'.2.1 x)),high_value law hv test h'⟩

end PartialComposition.Suffix
