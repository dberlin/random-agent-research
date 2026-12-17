import WireCube

/-! A finite read-limited concentration inequality via one-bit integration. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J : Type} [Fintype I] [Fintype J]

def Uses (S : Finset I) (f : Cube I → ℝ) := ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def Reads (s : J → Finset I) (R : ℝ) := ∀ i, ((univ.filter fun j => i ∈ s j).card : ℝ) ≤ R

private lemma amgm (s : Finset J) (z : J → ℝ) {R : ℝ} (hr : 0 < R) (hs : s.card ≤ R) :
    R * exp ((∑ j ∈ s, z j) / R) ≤ R + ∑ j ∈ s, (exp (z j) - 1) := by
  let a := (∑ j ∈ s, z j) / R
  have h (x : ℝ) : exp a * (x-a+1) ≤ exp x := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos a).le).trans
    rw [← exp_add, add_sub_cancel]
  have t := sum_le_sum (s := s) (fun j _ => h (z j))
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at t
  have h0 := mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hs)
  rw [exp_zero] at h0
  have ha : R * a = ∑ j ∈ s, z j := by unfold a; field_simp
  change R * exp a ≤ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith only [t, h0, congrArg (fun x => exp a * x) ha]

private lemma onebit (s : Finset J) (f : J → Bool → ℝ) {R : ℝ} (hr : 0 < R)
    (hs : s.card ≤ R) (h : ∀ j ∉ s, ∀ a b, f j a = f j b) :
    (𝔼 a, exp ((∑ j, f j a)/R)) ≤ exp ((∑ j, log (𝔼 a, exp (f j a)))/R) := by
  let m := fun j => log (𝔼 a, exp (f j a))
  have pos (j : J) : 0 < 𝔼 a, exp (f j a) := expect_pos (fun _ _ => exp_pos _) univ_nonempty
  have eq (j : J) : (𝔼 a, (exp (f j a - m j) - 1)) = 0 := by
    simp_rw [exp_sub]
    rw [expect_sub_distrib, ← expect_div, Fintype.expect_const, show exp (m j) = _ from exp_log (pos j),
      div_self (pos j).ne', sub_self]
  have ha (a : Bool) : R * exp ((∑ j, f j a)/R - (∑ j, m j)/R) ≤
      R + ∑ j ∈ s, (exp (f j a - m j) - 1) := by
    rw [← sub_div, ← sum_sub_distrib, ← sum_subset (f := fun j => f j a - m j) (subset_univ s)]
    · exact amgm s _ hr hs
    intro j _ hj
    have ee : m j = f j a := by
      unfold m; simp_rw [h j hj _ a]; rw [Fintype.expect_const, log_exp]
    rw [ee, sub_self]
  have t := expect_le_expect (s := univ) (fun a _ => ha a)
  rw [← mul_expect, expect_add_distrib, expect_sum_comm, Fintype.expect_const] at t
  simp_rw [eq, sum_const_zero, add_zero, exp_sub] at t
  rw [← expect_div] at t
  exact (div_le_one (exp_pos _)).mp (le_of_mul_le_mul_left (by rw [mul_one]; exact t) hr)

lemma read_mgf {R : ℝ} (hr : 0 < R) (s : J → Finset I) (hs : Reads s R)
    (f : J → Cube I → ℝ) (hf : ∀ j, Uses (s j) (f j)) :
    (𝔼 x, exp ((∑ j, f j x)/R)) ≤ exp ((∑ j, log (𝔼 x, exp (f j x)))/R) := by
  suffices aux : ∀ T : Finset I, ∀ g : J → Cube I → ℝ, (∀ j, Uses (s j ∩ T) (g j)) →
      (𝔼 x, exp ((∑ j, g j x)/R)) ≤ exp ((∑ j, log (𝔼 x, exp (g j x)))/R) by
    exact aux univ f (by simpa)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro g hg
    have e (j : J) (x : Cube I) : g j x = g j (fun _ => false) := hg j _ _ (by simp)
    simp_rw [e, Fintype.expect_const, log_exp]
    exact le_rfl
  | @insert i T hi ih =>
    intro g hg
    let k := fun j (x : Cube I) => log (𝔼 a, exp (g j (Function.update x i a)))
    have hk (j : J) : Uses (s j ∩ T) (k j) := by
      intro x y h
      have eq (a : Bool) : g j (Function.update x i a) = g j (Function.update y i a) := by
        apply hg j; intro l hl
        obtain ⟨hl,hl'⟩ := mem_inter.mp hl
        rcases mem_insert.mp hl' with rfl|hh
        · simp
        · have ne : l ≠ i := by grind
          simp [Function.update_of_ne ne, h l (mem_inter.mpr ⟨hl,hh⟩)]
      unfold k; simp_rw [eq]
    have ek (j : J) : (𝔼 x, exp (k j x)) = 𝔼 x, exp (g j x) := by
      have p (x : Cube I) : 0 < 𝔼 a, exp (g j (Function.update x i a)) :=
        expect_pos (fun _ _ => exp_pos _) univ_nonempty
      unfold k; simp_rw [exp_log (p _)]; exact avg_coord i (fun x => exp (g j x))
    have t := ih k hk
    simp_rw [ek] at t
    apply le_trans _ t
    rw [← avg_coord i]
    apply expect_le_expect; intro x _
    apply onebit _ (fun j a => g j (Function.update x i a)) hr (hs i)
    intro j hj a b
    apply hg j; intro l hl
    have ne : l ≠ i := by simp at hj; grind
    simp [Function.update_of_ne ne]

lemma read_tail {R : ℝ} (hr : 0 < R) (s : J → Finset I) (hs : Reads s R)
    (f : J → Cube I → ℝ) (hf : ∀ j, Uses (s j) (f j))
    (bound : ∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) (T : ℝ) :
    (𝔼 x, ind (T < ∑ j, f j x)) ≤ exp ((exp 1 * (∑ j, 𝔼 x, f j x) - T)/R) := by
  have step (j : J) : log (𝔼 x, exp (f j x)) ≤ exp 1 * (𝔼 x, f j x) := by
    have p : 0 < 𝔼 x, exp (f j x) := expect_pos (fun _ _ => exp_pos _) univ_nonempty
    have h (x : Cube I) : exp (f j x) ≤ 1 + exp 1 * f j x := by
      have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-f j x)) (exp_pos (f j x)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at a
      linarith only [a, mul_le_mul_of_nonneg_right (exp_le_exp.mpr (bound j x).2) (bound j x).1]
    have a := expect_le_expect (s := univ) (fun x _ => h x)
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at a
    linarith only [a, log_le_sub_one_of_pos p]
  have h (x : Cube I) : exp (T/R) * ind (T < ∑ j, f j x) ≤ exp ((∑ j, f j x)/R) := by
    unfold ind; split
    · rename_i ht; rw [mul_one]; exact exp_le_exp.mpr (div_le_div_of_nonneg_right ht.le hr.le)
    · rw [mul_zero]; exact (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (T/R))
  rw [← Real.exp_add, ← add_div, add_sub_cancel, mul_expect]
  apply (expect_le_expect (fun x _ => h x)).trans (le_trans (read_mgf hr s hs f hf) ?_)
  rw [mul_sum]; exact exp_le_exp.mpr (div_le_div_of_nonneg_right (sum_le_sum fun j _ => step j) hr.le)

#print axioms read_tail
end Wire
