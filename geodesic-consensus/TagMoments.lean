module

public import VectorSplit

@[expose] public section
namespace GeodesicConsensus
open Finset Real Equiv Split
open scoped Classical
noncomputable section

namespace VectorSplit
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {k : ℕ}

private lemma exchange (x : Word I) (v : I → ℝ) (a b : I) :
    picked (x ∘ swap a b) v - picked x v = (Split.bit x b - Split.bit x a) * (v a - v b) := by
  by_cases eq : a = b
  · subst b; simp
  let f := fun i => Split.bit (x ∘ swap a b) i * v i - Split.bit x i * v i
  have off : ∑ i ∈ (univ.erase a).erase b, f i = 0 := by
    apply sum_eq_zero; intro i hi
    obtain ⟨ib,hia⟩ := mem_erase.mp hi
    simp [f,Split.bit,swap_apply_of_ne_of_ne (mem_erase.mp hia).1 ib]
  unfold picked
  rw [← sum_sub_distrib]
  change (∑ i, f i) = _
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm eq,mem_univ b⟩),off]
  simp only [f,Split.bit,Function.comp_apply,swap_apply_left,swap_apply_right]; ring

private lemma lipschitz (hk : 0 < k) (lt : k < Fintype.card I) (ν : T → ℝ) (g : T → I → ℝ)
    (nn : ∀ t, 0 ≤ ν t) (mass : ∀ i, ∑ t, ν t * g t i = 1)
    (valid : ∀ i t, 0 ≤ ν t * g t i) (x : Word I) (a b : I) :
    |variation ν g k (x ∘ swap a b) - variation ν g k x| ≤ 2 / smaller I k := by
  obtain ⟨hp,bp,scale⟩ := parameters hk lt
  let c := (Fintype.card I : ℝ) / (2 * (k * ((Fintype.card I:ℝ)-k)))
  have cp : 0 ≤ c := by unfold c; positivity
  have bound : c ≤ 1 / smaller I k := by
    unfold c; rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm]; exact scale
  have bitdiff : |Split.bit x b - Split.bit x a| ≤ 1 := by
    unfold Split.bit; cases x b <;> cases x a <;> norm_num
  unfold variation
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, c * (ν t * g t a + ν t * g t b) := by
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (nn t)]
      refine (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (nn t)).trans ?_
      have e : halfGap k (x ∘ swap a b) (g t) - halfGap k x (g t) =
          c * ((Split.bit x b - Split.bit x a) * (g t a - g t b)) := by
        rw [← exchange]
        unfold halfGap c; field_simp; ring
      rw [e,abs_mul,abs_of_nonneg cp,abs_mul,mul_left_comm,mul_left_comm (ν t),← abs_of_nonneg (nn t),← abs_mul,mul_sub]
      apply mul_le_mul_of_nonneg_left _ cp
      refine (mul_le_of_le_one_left (abs_nonneg _) bitdiff).trans ?_
      rw [abs_of_nonneg (nn t)]
      simpa only [abs_of_nonneg (valid a t),abs_of_nonneg (valid b t)] using
        abs_sub (ν t * g t a) (ν t * g t b)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,mass,mass,show (2:ℝ) / smaller I k = 2*(1 / smaller I k) by ring]
      linarith only [bound]

private lemma tangent {z a p : ℝ} (hz : 0 ≤ z) (ha : 0 < a) (hp : 0 < p) :
    z ^ p ≤ a ^ p * exp (p/a * (z-a)) := by
  have e := (div_le_iff₀ ha).mp (show z/a ≤ exp (z/a-1) by linarith [add_one_le_exp (z/a-1)])
  have h := rpow_le_rpow hz e hp.le
  rw [mul_rpow (exp_pos _).le ha.le,← exp_mul,mul_comm,show (z/a-1)*p = p/a*(z-a) by field_simp] at h
  exact h

/-- An exponential tangent at the proposed Lp bound absorbs the exchange
cost without a union bound over the alphabet. -/
theorem moment (hk : 0 < k) (lt : k < Fintype.card I) (ν : T → ℝ) (g : T → I → ℝ)
    (nn : ∀ t, 0 ≤ ν t) (unit : ∑ t, ν t = 1) {L : ℝ} (pos : 0 < L)
    (bill : ∀ i, ∑ t, ν t * g t i ^ 2 ≤ L) (mass : ∀ i, ∑ t, ν t * g t i = 1)
    (valid : ∀ i t, 0 ≤ ν t * g t i) {p : ℝ} (hp : 1 ≤ p) :
    (layerMean k (fun x => variation ν g k x ^ p)) ^ (1/p) ≤ (√L + 2*√p) / √(smaller I k) := by
  let h := smaller I k
  let V := variation ν g k
  let m := layerMean k V
  let s := √p / √h
  let a := √L / √h + 2*s
  let t := p/a
  have pp : 0 < p := by linarith
  have hh : 0 < h := (parameters hk lt).1
  have sp : 0 < s := by unfold s; positivity
  have ap : 0 < a := by unfold a; positivity
  have tp : 0 < t := div_pos pp ap
  have vp (x) : 0 ≤ V x := sum_nonneg fun i _ => mul_nonneg (nn i) (abs_nonneg _)
  have price : h*((|t| * (2/h))^2/2) ≤ t*(a-m) := by
    have ms : m ≤ √L / √h := mean hk lt ν g nn unit pos bill
    have ts : t ≤ s*h := by
      have e : s^2*h = p := by unfold s; rw [div_pow,sq_sqrt pp.le,sq_sqrt hh.le,div_mul_cancel₀ _ hh.ne']
      have sa : s ≤ a := by unfold a; linarith [show 0 ≤ √L / √h by positivity]
      exact (div_le_iff₀ ap).mpr (by linarith only [e,mul_le_mul_of_nonneg_left sa (mul_pos sp hh).le])
    rw [abs_of_pos tp,show h*((t*(2/h))^2/2) = t*(2*(t/h)) by field_simp]
    apply mul_le_mul_of_nonneg_left _ tp.le
    unfold a; linarith only [ms,(div_le_iff₀ hh).mpr ts]
  let C := exp (t*(a-m))
  have mgf : layerMean k (fun x => exp (t*(V x-m))) ≤ C :=
    (Exposure.split_mgf V lt.le (fun x _ => lipschitz hk lt ν g nn mass valid x) t).trans (exp_le_exp.mpr price)
  have pow : layerMean k (fun x => V x ^ p) ≤ a ^ p := by
    apply le_of_mul_le_mul_right _ (show 0 < C from exp_pos _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mgf (by positivity : 0 ≤ a^p))
    unfold layerMean
    rw [div_mul_eq_mul_div,← mul_div_assoc,sum_mul,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_right (tangent (vp x) ap pp) (exp_pos _).le).trans_eq ?_
    unfold t; rw [mul_assoc,← exp_add]; congr 2; ring
  have nz : 0 ≤ layerMean k (fun x => V x ^ p) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (vp x) _) (by positivity)
  have out := rpow_le_rpow nz pow (show 0 ≤ 1/p by positivity)
  rw [← rpow_mul ap.le,mul_one_div_cancel pp.ne',rpow_one] at out
  exact out.trans_eq (by unfold a s h; ring)

end VectorSplit

namespace Settings
open VectorSplit

theorem variation_moment {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {k : ℕ} (hk : 0 < k) (lt : k < Fintype.card I) (μ : A → ℝ) (nn : ∀ a, 0 ≤ μ a)
    (unit : ∑ a, μ a = 1) (events : I → Finset A) {H p : ℝ} (width : 1 ≤ H) (hp : 1 ≤ p) :
    (layerMean k (fun x => VectorSplit.variation (reference μ)
      (fun t i => density μ (events i) H t) k x ^ p)) ^ (1/p) ≤
      (2*√H + 2*√p) / √(smaller I k) := by
  have h : 0 < H := by linarith
  have ref : ∀ t, 0 ≤ reference μ t := by
    rintro (_|a)
    · norm_num [reference]
    · exact div_nonneg (nn a) (by norm_num)
  have out := moment hk lt (reference μ) (fun t i => density μ (events i) H t) ref
    (reference_total unit) (L := 4*H) (by positivity) (fun i => square width nn (events i))
    (fun i => law_total (events i) H μ) (fun i => law_nonneg nn (events i) H) hp
  have four : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rwa [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),four] at out

end Settings
end
end GeodesicConsensus
