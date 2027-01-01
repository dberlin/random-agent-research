module

public import PromiseQuotientProjection
public import PromisePriceCorrection

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw Spectral BinExtraction PriceDensity
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n q k m d : ℕ}
    {K R : Finset (Finset I)}

def Meets (K R : Finset (Finset I)) (T : Finset I) : Prop :=
  ∃ S ∈ R, symmDiff S T ∈ K

/-- The minimum is constant on each projected coset, though ordinary
cardinalities within it can be arbitrarily large. -/
def MinLength (K : Finset (Finset I)) (T : Finset I) (k : ℕ) :=
  (∃ S : Finset I, symmDiff S T ∈ K ∧ S.card = k) ∧
    ∀ S : Finset I, symmDiff S T ∈ K → k ≤ S.card

omit [Fintype I] in
lemma MinLength.unique {T : Finset I} (a : MinLength K T k) (b : MinLength K T m) : k = m := by
  obtain ⟨A,ha,ea⟩ := a.1
  obtain ⟨B,hb,eb⟩ := b.1
  exact le_antisymm ((a.2 B hb).trans_eq eb) ((b.2 A ha).trans_eq ea)

omit [Fintype I] in
lemma MinLength.le (c : Closed K) {T : Finset I} (a : MinLength K T k) : k ≤ T.card :=
  a.2 T (by rw [symmDiff_self]; exact c.zero)

lemma project_row {A : Type} [Fintype A] (p : A → Cube I → ℝ) (u : A → ℝ) (x : Cube I) :
    project K R (fun z => ∑ a, p a z*u a) x = ∑ a, project K R (p a) x * u a := by
  simp only [project_integral,mul_sum,unifAvg_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm _ (u i),← unifAvg_mul_left]
  apply congrArg unifAvg
  funext y
  ring

lemma truncated_row (P : System g r) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k)
    (km : k ≤ m) (fit : 16384*(4*(2*q))*n ≤ r) (z : Cube I) :
    ∃ a : Blocks J → ℝ, (∑ x, |a x|) ≤ decay q k ∧ ∀ p, Deg (blocks J).coord (n*k-1) p →
      (∑ x, a x*p x) = slice P m p z - slice P (k-1) p z := by
  have q2 : 0 < 2*q := by positivity
  obtain ⟨a,ha,ea⟩ := correction_row P hn q2 hk fit z
  obtain ⟨b,hb,eb⟩ := correction_row P hn q2 (Nat.succ_pos m) fit z
  refine ⟨fun x => a x - b x,?_,?_⟩
  · apply le_trans (sum_le_sum fun x _ => abs_sub (a x) (b x))
    rw [sum_add_distrib]
    apply (add_le_add ha hb).trans
    have qr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have small : decay (2*q) (m+1) ≤ decay (2*q) k := by
      apply pow_le_pow_of_le_one (by positivity) _ (by omega)
      push_cast
      rw [div_le_iff₀ (by positivity),one_mul]
      linarith
    apply (add_le_add le_rfl small).trans
    rw [← two_mul,decay,decay]
    apply (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2^k from
      by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)).trans
    rw [← mul_pow]
    push_cast
    have e : (2:ℝ) * (1 / (128 * (2 * q))) = 1 / (128 * q) := by field_simp
    rw [e]
  intro p hp
  have he : n*k-1 ≤ n*(m+1)-1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _
  simp only [sub_mul,sum_sub_distrib,ea p hp,eb p (hp.mono he),Nat.succ_sub_one]
  ring

/-- Correct the entire active quotient layer simultaneously. A projection
may introduce high ordinary degrees, but cannot escape its own cosets. -/
theorem layer_transfer (P : System g r) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k)
    (km : k ≤ m) (fit : 16384*(4*(2*q))*n ≤ r) (c : Closed K) (sep : Separate K R)
    (length : ∀ T, Meets K R T → MinLength K T k)
    (count : R.card ≤ ((2*q)^k)^2) :
    ∃ L : Kernel J,
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |act L p z| ≤ 2*(1/64:ℝ)^k) ∧
      ∀ p : Blocks J → ℝ, ∀ T : Finset I,
        (¬Meets K R T → walshCoeff (act L p) T = 0) ∧
        (Meets K R T → Deg (blocks J).coord (n*k-1) p →
          walshCoeff (act L p) T = walshCoeff (slice P m p) T) := by
  choose a ha hit using truncated_row P hn hq hk km fit
  let L : Kernel J := fun z x => project K R (fun y => a y x) z
  have idn (p : Blocks J → ℝ) : act L p = project K R (act a p) := by
    funext z
    exact (project_row (K:=K) (R:=R) (fun x y => a y x) p z).symm
  refine ⟨L,?_,?_⟩
  · intro p b z
    have bound (y) : |act a p y| ≤ 2*decay q k := by
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (ha y) (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [abs_mul,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)
    have uid : Real.sqrt R.card ≤ (2*(q:ℝ))^k := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast count
    rw [idn]
    apply (project_bound c sep (by unfold decay; positivity) bound z).trans
    apply (mul_le_mul_of_nonneg_right uid (show 0 ≤ 2*decay q k by unfold decay; positivity)).trans
    rw [decay,mul_left_comm,← mul_pow,show (2:ℝ)*q*(1/(128*q))=1/64 by field_simp; ring]
  intro p T
  rw [idn,project_coeff c sep]
  refine ⟨fun h => ite_eq_right h,fun h d => ?_⟩
  have e : act a p = fun z => slice P m p z - slice P (k-1) p z := funext fun z => hit z p d
  have big := (length T h).le c
  rw [ite_eq_left (show ∃ S ∈ R, symmDiff S T ∈ K from h),e,coeff_sub,
    coeff_low (slice_degree P (k-1) p) (S:=T) (by omega),sub_zero]

end PartialComposition.PriceQuotient
