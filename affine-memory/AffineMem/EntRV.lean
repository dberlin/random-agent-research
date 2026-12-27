module

public import AffineMem.Extremizer1
public import AffineMem.Lower2

/-! # Entropies of random variables on a finite law, and an `L¹` bound

`Hr R f` is the entropy (in bits) of the function `f` of an outcome drawn from `R`.  We record
the Shannon inequalities used for Theorems 3 and 4, Gibbs' inequality in cross-entropy form,
the total correlation of a finite family, and the bound `‖P - Q‖₁² ≤ 4 ln 2 · D₁(P‖Q)`
(Hellinger's inequality; a constant weaker than Pinsker, but enough here). -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Rv

variable {Ω A A' B D : Type*} [Fintype Ω] [Fintype A] [Fintype A'] [Fintype B] [Fintype D]

/-- Entropy in bits of the random variable `f` under the law `R`. -/
noncomputable def Hr (R : Ω → ℝ) (f : Ω → A) : ℝ := entropyBits (pushLaw f R)

/-- Gibbs' inequality in cross-entropy form. -/
theorem gibbs {P q : A → ℝ} (hP : IsLaw P) (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x ≤ 1)
    (hs : ∀ x, 0 < P x → 0 < q x) :
    entropyBits P ≤ -(∑ x, P x * Real.log (q x)) / Real.log 2 := by
  have h1 := finiteKL_nonneg_of_sum_le hP.nonneg hP.sum_one hq sq hs
  have h2 := finiteKL_add_entropy hP.nonneg hs
  linarith

/-- Gibbs' inequality for a random variable. -/
theorem gibbs_rv {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) {q : A → ℝ} (hq : ∀ x, 0 ≤ q x)
    (sq : ∑ x, q x ≤ 1) (hs : ∀ ω, 0 < R ω → 0 < q (f ω)) :
    Hr R f ≤ -(∑ ω, R ω * Real.log (q (f ω))) / Real.log 2 := by
  have h := gibbs (pushLaw_isLaw f hR) hq sq (fun x hx => by
    obtain ⟨ω, rfl, h⟩ := ent_pos_of_pushLaw_pos f hR.nonneg hx
    exact hs ω h)
  rwa [sum_pushLaw_mul f R (fun x => Real.log (q x))] at h

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem Hr_eq {R : Ω → ℝ} (f : Ω → A) :
    Hr R f = -(∑ ω, R ω * Real.log (pushLaw f R (f ω))) / Real.log 2 := by
  unfold Hr entropyBits
  rw [sum_pushLaw_mul f R (fun x => Real.log (pushLaw f R x))]

theorem law_le_one {P : A → ℝ} (hP : IsLaw P) (x : A) : P x ≤ 1 := by
  rw [← hP.sum_one]
  exact Finset.single_le_sum (fun y _ => hP.nonneg y) (mem_univ x)

theorem entropyBits_nonneg {P : A → ℝ} (hP : IsLaw P) : 0 ≤ entropyBits P := by
  unfold entropyBits
  refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun x _ => ?_)) log_two_pos'.le
  exact mul_nonpos_of_nonneg_of_nonpos (hP.nonneg x)
    (Real.log_nonpos (hP.nonneg x) (law_le_one hP x))

theorem Hr_nonneg {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) : 0 ≤ Hr R f :=
  entropyBits_nonneg (pushLaw_isLaw f hR)

theorem entropyBits_le_logb_card {P : A → ℝ} (hP : IsLaw P) :
    entropyBits P ≤ Real.logb 2 (Fintype.card A) := by
  obtain ⟨x0, _⟩ := exists_pos_of_isLaw hP
  have hc : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨x0⟩
  have h := gibbs (P := P) (q := fun _ => (Fintype.card A : ℝ)⁻¹) hP (fun _ => by positivity)
    (by simp [hc.ne']) (fun _ _ => by positivity)
  rw [← Finset.sum_mul, hP.sum_one, one_mul, Real.log_inv, neg_neg] at h
  exact h

theorem Hr_le_logb_card {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) :
    Hr R f ≤ Real.logb 2 (Fintype.card A) := entropyBits_le_logb_card (pushLaw_isLaw f hR)

omit [Fintype A] in
theorem pushLaw_congr {R : Ω → ℝ} {f g : Ω → A} (h : ∀ ω, R ω ≠ 0 → f ω = g ω) :
    pushLaw f R = pushLaw g R := by
  classical
  funext a
  rw [ent_pushLaw_apply, ent_pushLaw_apply]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h0 : R ω = 0
  · simp [h0]
  · rw [h ω h0]

theorem Hr_congr {R : Ω → ℝ} {f g : Ω → A} (h : ∀ ω, R ω ≠ 0 → f ω = g ω) :
    Hr R f = Hr R g := by unfold Hr; rw [pushLaw_congr h]

theorem Hr_injective {R : Ω → ℝ} (f : Ω → A) {g : A → A'} (hg : Function.Injective g) :
    Hr R (fun ω => g (f ω)) = Hr R f := by
  unfold Hr
  rw [← ent_pushLaw_comp f g, entropyBits_pushLaw_injective hg]

theorem Hr_id (R : Ω → ℝ) : Hr R (fun ω => ω) = entropyBits R := by
  unfold Hr
  exact entropyBits_pushLaw_injective (f := fun ω : Ω => ω) Function.injective_id R

/-- The first component has at most the entropy of a pair. -/
theorem Hr_fst_le {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : Ω → B) :
    Hr R f ≤ Hr R (fun ω => (f ω, g ω)) := by
  unfold Hr
  rw [ent_chain hR.nonneg f g]
  have : 0 ≤ ∑ a, pushLaw f R a * entropyBits (pushLaw g (condOn f R a)) := by
    refine Finset.sum_nonneg fun a _ => ?_
    rcases (pushLaw_nonneg f hR.nonneg a).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le (entropyBits_nonneg (pushLaw_isLaw _ (condOn_isLaw hR.nonneg f h)))
  linarith

theorem Hr_swap {R : Ω → ℝ} (f : Ω → A) (g : Ω → B) :
    Hr R (fun ω => (f ω, g ω)) = Hr R (fun ω => (g ω, f ω)) :=
  (Hr_injective (fun ω => (f ω, g ω)) (g := Prod.swap) Prod.swap_injective).symm

theorem Hr_snd_le {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : Ω → B) :
    Hr R g ≤ Hr R (fun ω => (f ω, g ω)) := by
  rw [Hr_swap]; exact Hr_fst_le hR g f

theorem Hr_comp_le {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : A → B) :
    Hr R (fun ω => g (f ω)) ≤ Hr R f := by
  have h := Hr_fst_le hR (fun ω => g (f ω)) f
  rwa [Hr_injective f (g := fun a => (g a, a)) (fun a b h => (Prod.ext_iff.1 h).2)] at h

/-- A variable which on the support is a function of another has at most its entropy. -/
theorem Hr_le_of_det {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : Ω → B) (φ : A → B)
    (h : ∀ ω, R ω ≠ 0 → g ω = φ (f ω)) : Hr R g ≤ Hr R f := by
  rw [Hr_congr (g := fun ω => φ (f ω)) h]; exact Hr_comp_le hR f φ

/-- Mutual determination on the support gives equal entropies. -/
theorem Hr_eq_of_det {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : Ω → B) (φ : A → B) (ψ : B → A)
    (h : ∀ ω, R ω ≠ 0 → g ω = φ (f ω)) (h' : ∀ ω, R ω ≠ 0 → f ω = ψ (g ω)) :
    Hr R g = Hr R f :=
  le_antisymm (Hr_le_of_det hR f g φ h) (Hr_le_of_det hR g f ψ h')

/-- Conditioning on more reduces entropy, for random variables. -/
theorem Hr_submod {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : A → A') (h : Ω → B) :
    Hr R (fun ω => (f ω, h ω)) - Hr R f ≤
      Hr R (fun ω => (g (f ω), h ω)) - Hr R (fun ω => g (f ω)) :=
  ent_data_processing hR f g h

theorem Hr_const {R : Ω → ℝ} (hR : IsLaw R) (a : A) : Hr R (fun _ => a) = 0 := by
  have h := Hr_comp_le hR (fun _ => ()) (fun _ : Unit => a)
  have h2 := Hr_le_logb_card hR (fun _ => ())
  simp only [Fintype.card_unit, Nat.cast_one, Real.logb_one] at h2
  exact le_antisymm (h.trans h2) (Hr_nonneg hR _)

theorem Hr_pair_le {R : Ω → ℝ} (hR : IsLaw R) (f : Ω → A) (g : Ω → B) :
    Hr R (fun ω => (f ω, g ω)) ≤ Hr R f + Hr R g := by
  have h := Hr_submod hR f (fun _ => ()) g
  rw [Hr_const hR ()] at h
  have h2 := Hr_injective (R := R) g (g := fun b => ((), b)) (fun a b h => (Prod.ext_iff.1 h).2)
  linarith

/-- Total correlation of a finite family is a relative entropy. -/
theorem Hr_pi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {R : Ω → ℝ} (hR : IsLaw R) (f : ∀ i, Ω → Y i) :
    finiteKL (pushLaw (fun ω i => f i ω) R) (fun y => ∏ i, pushLaw (f i) R (y i)) +
      Hr R (fun ω i => f i ω) = ∑ i, Hr R (f i) := by
  have hR' := pushLaw_isLaw (fun ω i => f i ω) hR
  have hm : ∀ i, pushLaw (fun y : ∀ i, Y i => y i) (pushLaw (fun ω i => f i ω) R) =
      pushLaw (f i) R := fun i => ent_pushLaw_comp _ _ _
  have h := finiteKL_pushProduct (X := ∀ i, Y i) (Y := Y) (univ : Finset ι) (fun i y => y i)
    hR'.nonneg (fun i => pushLaw (f i) R) (fun i z => pushLaw_nonneg _ hR.nonneg z)
    (fun y hy => Finset.prod_pos fun i _ => lt_of_lt_of_le hy (by
      rw [← hm i]; exact le_pushLaw (fun y : ∀ i, Y i => y i) hR'.nonneg y))
  unfold Hr
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [hm, finiteKL_self, zero_add]

theorem prod_pushLaw_isLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {P : ∀ i, Y i → ℝ} (hP : ∀ i, IsLaw (P i)) :
    IsLaw (fun y : ∀ i, Y i => ∏ i, P i (y i)) where
  nonneg y := Finset.prod_nonneg fun i _ => (hP i).nonneg _
  sum_one := by
    classical
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hP i).sum_one

theorem pi_absCont {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {R : Ω → ℝ} (hR : IsLaw R) (f : ∀ i, Ω → Y i) :
    AbsCont (pushLaw (fun ω i => f i ω) R) (fun y => ∏ i, pushLaw (f i) R (y i)) := by
  intro y hy
  obtain ⟨ω, rfl, h⟩ := ent_pos_of_pushLaw_pos _ hR.nonneg hy
  exact Finset.prod_pos fun i _ => lt_of_lt_of_le h (le_pushLaw (f i) hR.nonneg ω)

theorem Hr_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {R : Ω → ℝ} (hR : IsLaw R) (f : ∀ i, Ω → Y i) :
    Hr R (fun ω i => f i ω) ≤ ∑ i, Hr R (f i) := by
  rw [← Hr_pi_eq hR f]
  have h := finiteKL_nonneg (pushLaw_isLaw (fun ω i => f i ω) hR).nonneg
    (pushLaw_isLaw (fun ω i => f i ω) hR).sum_one
    (prod_pushLaw_isLaw fun i => pushLaw_isLaw (f i) hR).nonneg
    (prod_pushLaw_isLaw fun i => pushLaw_isLaw (f i) hR).sum_one (pi_absCont hR f)
  linarith

end Rv

/-! ## The `L¹` distance -/

section L1

variable {A B : Type*} [Fintype A] [Fintype B]

/-- `L¹` distance. -/
def l1 (P Q : A → ℝ) : ℝ := ∑ x, |P x - Q x|

theorem l1_nonneg (P Q : A → ℝ) : 0 ≤ l1 P Q := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_comm (P Q : A → ℝ) : l1 P Q = l1 Q P :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem l1_triangle (P Q R : A → ℝ) : l1 P R ≤ l1 P Q + l1 Q R := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem l1_pushLaw_le (f : A → B) (P Q : A → ℝ) : l1 (pushLaw f P) (pushLaw f Q) ≤ l1 P Q := by
  classical
  have h : ∀ b, |pushLaw f P b - pushLaw f Q b| ≤ pushLaw f (fun x => |P x - Q x|) b := by
    intro b
    unfold pushLaw
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine (Finset.sum_le_sum fun b _ => h b).trans ?_
  rw [sum_pushLaw]
  exact le_rfl

/-- An event has nearly equal weights under nearby laws. -/
theorem abs_event_sub_le (P Q : A → ℝ) (E : Finset A) :
    |∑ x ∈ E, P x - ∑ x ∈ E, Q x| ≤ l1 P Q := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

/-- Hellinger's bound: `‖P - Q‖₁² ≤ 4 ln 2 · D₁(P‖Q)`. -/
theorem l1_sq_le {P Q : A → ℝ} (hP : IsLaw P) (hQ : IsLaw Q) (hs : AbsCont P Q) :
    l1 P Q ^ 2 ≤ 4 * (Real.log 2 * finiteKL P Q) := by
  have hkl : Real.log 2 * finiteKL P Q = ∑ x, P x * Real.log (P x / Q x) := by
    unfold finiteKL; field_simp [log_two_pos'.ne']
  -- the Hellinger sum
  have hterm : ∀ x, 2 * P x - 2 * (√(P x) * √(Q x)) ≤ P x * Real.log (P x / Q x) := by
    intro x
    rcases (hP.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hq := hs x h
      have h1 : Real.log (√(Q x) / √(P x)) ≤ √(Q x) / √(P x) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 hq) (Real.sqrt_pos.2 h))
      have h2 : Real.log (√(Q x) / √(P x)) = -(Real.log (P x / Q x)) / 2 := by
        rw [Real.log_div (Real.sqrt_pos.2 hq).ne' (Real.sqrt_pos.2 h).ne', Real.log_sqrt hq.le,
          Real.log_sqrt h.le, Real.log_div h.ne' hq.ne']
        ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 h.le
      have h4 : P x * (√(Q x) / √(P x)) = √(P x) * √(Q x) := by
        have := Real.mul_self_sqrt h.le
        have hne := (Real.sqrt_pos.2 h).ne'
        field_simp
        nlinarith
      nlinarith
  have hH : ∑ x, (√(P x) - √(Q x)) ^ 2 ≤ ∑ x, P x * Real.log (P x / Q x) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => hterm x)
    have e : ∀ x, (√(P x) - √(Q x)) ^ 2 = P x + Q x - 2 * (√(P x) * √(Q x)) := fun x => by
      have := Real.sq_sqrt (hP.nonneg x); have := Real.sq_sqrt (hQ.nonneg x); nlinarith
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hQ.sum_one, hP.sum_one,
      ← Finset.mul_sum]
    ring
  have hS : ∑ x, (√(P x) + √(Q x)) ^ 2 ≤ 4 := by
    have e : ∀ x, (√(P x) + √(Q x)) ^ 2 ≤ 2 * P x + 2 * Q x := fun x => by
      have := Real.sq_sqrt (hP.nonneg x); have := Real.sq_sqrt (hQ.nonneg x)
      nlinarith [sq_nonneg (√(P x) - √(Q x))]
    refine (Finset.sum_le_sum fun x _ => e x).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hQ.sum_one, hP.sum_one]
    norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => |√(P x) - √(Q x)|)
    (fun x => √(P x) + √(Q x))
  have e : l1 P Q = ∑ x, |√(P x) - √(Q x)| * (√(P x) + √(Q x)) := by
    unfold l1
    refine sum_congr rfl fun x _ => ?_
    have h0 : 0 ≤ √(P x) + √(Q x) := by positivity
    rw [← abs_of_nonneg h0, ← abs_mul]
    congr 1
    have := Real.sq_sqrt (hP.nonneg x); have := Real.sq_sqrt (hQ.nonneg x); nlinarith
  rw [e, hkl]
  refine hcs.trans ?_
  simp only [sq_abs]
  have h0 : 0 ≤ ∑ x, (√(P x) - √(Q x)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hS h0]

/-- `‖P - Q‖₁ ≤ 2 √η` once `D₁(P‖Q) ≤ η`. -/
theorem l1_le_of_kl {P Q : A → ℝ} (hP : IsLaw P) (hQ : IsLaw Q) (hs : AbsCont P Q) {η : ℝ}
    (h : finiteKL P Q ≤ η) : l1 P Q ≤ 2 * √η := by
  have h0 := finiteKL_nonneg hP.nonneg hP.sum_one hQ.nonneg hQ.sum_one hs
  have h1 := l1_sq_le hP hQ hs
  have hl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : l1 P Q ^ 2 ≤ (2 * √η) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (h0.trans h)]
    nlinarith [mul_le_mul_of_nonneg_right hl h0]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

end L1

end AffineMemory
