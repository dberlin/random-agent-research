module

public import SplitMixture
public import SignTail

@[expose] public section
namespace GeodesicConsensus.Exposure
open Finset Equiv Real
open scoped Classical
noncomputable section

private lemma symmetrize {X : Type} (T : Finset X) (ne : T.Nonempty) (g : X → ℝ) {d : ℝ}
    (diam : ∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ d) :
    (∑ x ∈ T, exp (g x)) ≤ T.card * exp ((∑ x ∈ T, g x) / T.card) * exp (d^2/2) := by
  let N : ℝ := T.card
  let m := (∑ x ∈ T, g x) / N
  have pos : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ne)
  have j (x : X) : N * exp (g x - m) ≤ ∑ y ∈ T, exp (g x - g y) := by
    have mass : ∑ _y ∈ T, 1/N = 1 := by rw [sum_const,nsmul_eq_mul]; exact mul_one_div_cancel pos.ne'
    have h := convexOn_exp.map_sum_le (p := fun y => g x - g y)
      (fun _ _ => by positivity : ∀ _y ∈ T, 0 ≤ 1/N) mass (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    rw [show (1/N) * (T.card * g x - ∑ y ∈ T, g y) = g x - m by unfold m; change 1/N * (N * _ - _) = _; field_simp] at h
    exact (mul_le_mul_of_nonneg_left h pos.le).trans_eq (by rw [← mul_assoc,mul_one_div_cancel pos.ne',one_mul])
  let A := fun x y => exp (g x - g y)
  have pair : (∑ x ∈ T, ∑ y ∈ T, A x y) ≤ N * (N * exp (d^2/2)) := by
    have h := sum_le_sum (s := T) fun x hx => sum_le_sum (s := T) fun y hy =>
      calc
        A x y + A y x = 2*cosh (g x-g y) := by unfold A; rw [cosh_eq,neg_sub]; ring
        _ ≤ 2 * exp (d^2/2) := by
          have le := cosh_le_cosh.mpr ((diam x hx y hy).trans (le_abs_self d))
          exact mul_le_mul_of_nonneg_left (le.trans (cosh_le_exp_half_sq _)) (by norm_num)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    rw [sum_comm (f := fun x y => A y x)] at h
    unfold N; linarith
  have h := (sum_le_sum (s := T) fun x _ => j x).trans pair
  rw [← mul_sum] at h
  have u := le_of_mul_le_mul_left h pos
  simp only [exp_sub,← sum_div] at u
  exact ((div_le_iff₀ (exp_pos _)).mp u).trans_eq (by unfold m N; ring)

variable {I : Type} [Fintype I] [DecidableEq I]

def fixes (P : Finset I) := univ.filter fun σ : Perm I => ∀ i ∈ P, σ i = i

@[simp] lemma mem_fixes {P : Finset I} {σ : Perm I} : σ ∈ fixes P ↔ ∀ i ∈ P, σ i = i := by
  simp [fixes]

lemma fixes_ne (P : Finset I) : (fixes P).Nonempty := ⟨1,mem_fixes.mpr fun _ _ => rfl⟩

lemma fixes_pos (P : Finset I) : (0:ℝ) < (fixes P).card := Nat.cast_pos.mpr (card_pos.mpr (fixes_ne P))

def avg (P : Finset I) (F : Perm I → ℝ) (σ : Perm I) :=
  (∑ τ ∈ fixes P, F (τ * σ)) / (fixes P).card

private lemma inverse {P : Finset I} {σ : Perm I} (h : σ ∈ fixes P) : σ⁻¹ ∈ fixes P := by
  refine mem_fixes.mpr fun i hi => ?_
  change σ.symm i = i
  exact σ.symm_apply_eq.mpr (mem_fixes.mp h i hi).symm

private lemma product {P : Finset I} {σ τ : Perm I} (h : σ ∈ fixes P) (k : τ ∈ fixes P) :
    σ * τ ∈ fixes P := by
  refine mem_fixes.mpr fun i hi => ?_
  change σ (τ i) = i
  rw [mem_fixes.mp k i hi,mem_fixes.mp h i hi]

private lemma invariant (P : Finset I) (F : Perm I → ℝ) (σ : Perm I) {τ : Perm I} (h : τ ∈ fixes P) :
    avg P F (τ * σ) = avg P F σ := by
  unfold avg; congr 1
  refine sum_bij (fun α _ => α * τ) (fun _ ha => product ha h) (fun _ _ _ _ eq => mul_right_cancel eq) ?_ (fun _ _ => (congrArg F (mul_assoc _ _ _)).symm)
  intro β hb; exact ⟨β * τ⁻¹,product hb (inverse h),by simp [mul_assoc]⟩

private lemma tower (P : Finset I) (i : I) (F : Perm I → ℝ) (σ : Perm I) :
    avg P (avg (insert i P) F) σ = avg P F σ := by
  let U := insert i P
  have inner (τ : Perm I) (ht : τ ∈ fixes U) :
      ∑ α ∈ fixes P, F (τ * (α * σ)) = ∑ α ∈ fixes P, F (α * σ) := by
    have h : τ ∈ fixes P := mem_fixes.mpr fun j hj => mem_fixes.mp ht j (mem_insert_of_mem hj)
    refine sum_bij (fun α _ => τ * α) (fun _ ha => product h ha) (fun _ _ _ _ eq => mul_left_cancel eq) ?_ (fun _ _ => (congrArg F (mul_assoc _ _ _)).symm)
    intro β hb; exact ⟨τ⁻¹ * β,product (inverse h) hb,by simp [← mul_assoc]⟩
  unfold avg
  rw [← sum_div,sum_comm,sum_congr rfl inner,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (fixes_pos U).ne']

/-- Swapping two possible next sites pairs all their completions. -/
private lemma diameter (P : Finset I) (i : I) (hi : i ∉ P) (F : Perm I → ℝ) {d : ℝ}
    (lip : ∀ (α σ : Perm I) (a b : I), |F (α * swap a b * σ) - F (α * σ)| ≤ d)
    (σ α : Perm I) (ha : α ∈ fixes P) (β : Perm I) (hb : β ∈ fixes P) :
    |avg (insert i P) F (α * σ) - avg (insert i P) F (β * σ)| ≤ d := by
  let v := swap (α.symm i) (β.symm i)
  have hv : v ∈ fixes P := by
    refine mem_fixes.mpr fun j hj => swap_apply_of_ne_of_ne ?_ ?_
    · intro e; exact hi ((α.eq_symm_apply.mp e) ▸ (show α j ∈ P by rwa [mem_fixes.mp ha j hj]))
    · intro e; exact hi ((β.eq_symm_apply.mp e) ▸ (show β j ∈ P by rwa [mem_fixes.mp hb j hj]))
  let τ := α * v * β⁻¹
  have ht : τ ∈ fixes (insert i P) := by
    refine mem_fixes.mpr fun j hj => ?_
    rcases mem_insert.mp hj with e|e
    · subst j; change α (v (β.symm i)) = i; simp [v]
    · exact mem_fixes.mp (product (product ha hv) (inverse hb)) j e
  rw [← invariant _ F (β * σ) ht,show τ * (β * σ) = α * v * σ by simp [τ,mul_assoc],abs_sub_comm]
  unfold avg; rw [← sub_div,abs_div,abs_of_pos (fixes_pos _),div_le_iff₀ (fixes_pos _),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun γ _ => ?_
  simp only [← mul_assoc]
  exact lip (γ*α) σ _ _

private lemma mix (P : Finset I) (G : Perm I → ℝ) :
    ∑ σ, ∑ τ ∈ fixes P, G (τ*σ) = (fixes P).card * ∑ σ, G σ := by
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun τ _ => Equiv.sum_comp (Equiv.mulLeft τ) G

/-- One more exposed image costs at most exp(d²/2) in exponential mean. -/
theorem step (P : Finset I) (i : I) (hi : i ∉ P) (F : Perm I → ℝ) {d : ℝ}
    (lip : ∀ (α σ : Perm I) (a b : I), |F (α * swap a b * σ) - F (α * σ)| ≤ d) :
    (∑ σ, exp (avg (insert i P) F σ)) ≤ (∑ σ, exp (avg P F σ)) * exp (d^2/2) := by
  have bound (σ : Perm I) := symmetrize (fixes P) (fixes_ne P)
    (fun α => avg (insert i P) F (α * σ)) (diameter P i hi F lip σ)
  have h := sum_le_sum (s := univ) fun σ _ => bound σ
  change (∑ σ, ∑ τ ∈ fixes P, exp (avg (insert i P) F (τ*σ))) ≤
    ∑ σ, (fixes P).card * exp (avg P (avg (insert i P) F) σ) * exp (d^2/2) at h
  simp_rw [tower] at h
  rw [mix P (fun σ => exp (avg (insert i P) F σ)),← sum_mul,← mul_sum,mul_assoc] at h
  exact le_of_mul_le_mul_left h (fixes_pos P)

end
end GeodesicConsensus.Exposure
