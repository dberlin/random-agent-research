module

public import FilteredWords.Basic

@[expose] public section

/-! # Finite product probability and a multiplicative Chernoff bound

Support for note §6 ("Bounded support without the layer logarithm"). The tape of the layered
counter is a dependent product `∀ b, T b` of finite nonempty types (one uniform choice per bin);
`Ex`/`Pr` from `FilteredWords.Basic` are the uniform averages. We prove, from scratch:

* linearity, monotonicity, Markov-type and union bounds for `Ex`/`Pr`;
* independence on product tapes: the average of a product of functions of distinct coordinates is
  the product of the averages (`Ex_pi_prod`), and a function of one coordinate has the average
  of that coordinate (`Ex_pi_coord`);
* the multiplicative Chernoff bound `chernoff`: for independent terms in `[0,1]` together with
  deterministic nonnegative terms (of any size), with mean `μ`, and `0 < ε ≤ 1`,
  `Pr(|S - μ| > ε μ) ≤ 2 exp(-ε² μ / 3)`. -/

namespace FilteredWords

namespace Counter

open Finset

section Basics

/-- Indicator of an event (classical decidability), so that `Pr A = Ex (ind A)`. -/
noncomputable def ind {Ω : Type*} (A : Ω → Prop) (ω : Ω) : ℝ := by
  classical exact if A ω then 1 else 0

section
variable {Ω : Type*}

theorem ind_nonneg (A : Ω → Prop) (ω : Ω) : 0 ≤ ind A ω := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (A : Ω → Prop) (ω : Ω) : ind A ω ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_of {A : Ω → Prop} {ω : Ω} (h : A ω) : ind A ω = 1 := by
  unfold ind; split_ifs; rfl

theorem ind_of_not {A : Ω → Prop} {ω : Ω} (h : ¬ A ω) : ind A ω = 0 := by
  unfold ind; split_ifs; rfl

end

variable {Ω : Type*} [Fintype Ω]

theorem Pr_eq_Ex_ind (A : Ω → Prop) : Pr A = Ex (ind A) := rfl

theorem Ex_add (f g : Ω → ℝ) : Ex (fun ω => f ω + g ω) = Ex f + Ex g := by
  unfold Ex; rw [Finset.sum_add_distrib, add_div]

theorem Ex_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    Ex (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, Ex (f k) := by
  unfold Ex; rw [Finset.sum_comm, Finset.sum_div]

theorem Ex_const_mul (c : ℝ) (f : Ω → ℝ) : Ex (fun ω => c * f ω) = c * Ex f := by
  unfold Ex; rw [← Finset.mul_sum, mul_div_assoc]

theorem Ex_const [Nonempty Ω] (c : ℝ) : Ex (fun _ : Ω => c) = c := by
  unfold Ex
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem Ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : Ex f ≤ Ex g := by
  unfold Ex
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem Ex_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex f := by
  unfold Ex
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem Pr_nonneg (A : Ω → Prop) : 0 ≤ Pr A := Ex_nonneg (ind_nonneg A)

theorem Pr_le_Ex {A : Ω → Prop} {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, A ω → 1 ≤ f ω) :
    Pr A ≤ Ex f := by
  rw [Pr_eq_Ex_ind]
  apply Ex_mono
  intro ω
  by_cases hA : A ω
  · rw [ind_of hA]; exact h1 ω hA
  · rw [ind_of_not hA]; exact h0 ω

theorem Pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : Pr A ≤ Pr B :=
  Pr_le_Ex (ind_nonneg B) (fun ω hA => (ind_of (h ω hA)).ge)

theorem Pr_or_le (A B : Ω → Prop) : Pr (fun ω => A ω ∨ B ω) ≤ Pr A + Pr B := by
  rw [Pr_eq_Ex_ind, Pr_eq_Ex_ind, Pr_eq_Ex_ind, ← Ex_add]
  apply Ex_mono
  intro ω
  by_cases hA : A ω
  · rw [ind_of (A := fun ω => A ω ∨ B ω) (Or.inl hA), ind_of hA]; linarith [ind_nonneg B ω]
  · by_cases hB : B ω
    · rw [ind_of (A := fun ω => A ω ∨ B ω) (Or.inr hB), ind_of hB]; linarith [ind_nonneg A ω]
    · rw [ind_of_not (A := fun ω => A ω ∨ B ω) (by tauto)]
      linarith [ind_nonneg A ω, ind_nonneg B ω]

theorem Pr_exists_le {κ : Type*} (Q : Finset κ) (A : κ → Ω → Prop) :
    Pr (fun ω => ∃ q ∈ Q, A q ω) ≤ ∑ q ∈ Q, Pr (A q) := by
  rw [Pr_eq_Ex_ind]
  have e : ∑ q ∈ Q, Pr (A q) = Ex (fun ω => ∑ q ∈ Q, ind (A q) ω) := by
    rw [Ex_sum]; rfl
  rw [e]
  apply Ex_mono
  intro ω
  by_cases h : ∃ q ∈ Q, A q ω
  · obtain ⟨q, hq, hA⟩ := h
    rw [ind_of (A := fun ω => ∃ q ∈ Q, A q ω) ⟨q, hq, hA⟩]
    calc (1 : ℝ) = ind (A q) ω := (ind_of hA).symm
      _ ≤ ∑ q ∈ Q, ind (A q) ω :=
        Finset.single_le_sum (f := fun q => ind (A q) ω) (fun q _ => ind_nonneg _ _) hq
  · rw [ind_of_not (A := fun ω => ∃ q ∈ Q, A q ω) h]
    exact Finset.sum_nonneg fun q _ => ind_nonneg _ _

theorem Pr_not [Nonempty Ω] (A : Ω → Prop) : Pr (fun ω => ¬ A ω) = 1 - Pr A := by
  rw [Pr_eq_Ex_ind, Pr_eq_Ex_ind]
  have : ∀ ω, ind (fun ω => ¬ A ω) ω = 1 + (-1) * ind A ω := by
    intro ω
    by_cases hA : A ω
    · rw [ind_of hA, ind_of_not (A := fun ω => ¬ A ω) (by simpa using hA)]; ring
    · rw [ind_of_not hA, ind_of (A := fun ω => ¬ A ω) hA]; ring
  rw [show ind (fun ω => ¬ A ω) = fun ω => 1 + (-1) * ind A ω from funext this]
  rw [Ex_add, Ex_const, Ex_const_mul]; ring

end Basics

section Product

variable {β : Type*} [Fintype β] [DecidableEq β] {T : β → Type*} [∀ b, Fintype (T b)]

/-- Independence of the coordinates of a product tape. -/
theorem Ex_pi_prod (g : ∀ b, T b → ℝ) :
    Ex (fun ω : (∀ b, T b) => ∏ b, g b (ω b)) = ∏ b, Ex (g b) := by
  unfold Ex
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

/-- A function of one coordinate of a product tape has the average of that coordinate. -/
theorem Ex_pi_coord [∀ b, Nonempty (T b)] (b₀ : β) (f : T b₀ → ℝ) :
    Ex (fun ω : (∀ b, T b) => f (ω b₀)) = Ex f := by
  set g : ∀ b, T b → ℝ := Function.update (fun b (_ : T b) => (1 : ℝ)) b₀ f with hg
  have hne : ∀ b, b ≠ b₀ → g b = fun _ => 1 := fun b hb => by
    rw [hg, Function.update_of_ne hb]
  have h0 : g b₀ = f := by rw [hg, Function.update_self]
  have key : (fun ω : (∀ b, T b) => f (ω b₀)) = fun ω => ∏ b, g b (ω b) := by
    funext ω
    rw [Finset.prod_eq_single b₀ (fun b _ hb => by rw [hne b hb]) (by simp), h0]
  rw [key, Ex_pi_prod, Finset.prod_eq_single b₀ (fun b _ hb => by rw [hne b hb, Ex_const])
    (by simp), h0]

end Product

section Chernoff

/-- Second-order upper bound for the exponential on `[-1, 1]`. -/
theorem exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ m ∈ range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  have h3 : |x| ^ 3 ≤ x ^ 2 := by
    have e : |x| ^ 3 = |x| * x ^ 2 := by rw [← sq_abs x]; ring
    rw [e]; nlinarith [abs_nonneg x, sq_nonneg x]
  have h4 := (abs_le.1 h).2
  norm_num [Nat.factorial] at h4
  nlinarith

/-- Convexity bound for one term in `[0,1]`. -/
theorem exp_mul_le_of_mem_unit {x t : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (t * x) ≤ Real.exp (x * (Real.exp t - 1)) := by
  have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.2 h1) h0
    (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  calc Real.exp (t * x) = Real.exp (x * t) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp t := hc
    _ = x * (Real.exp t - 1) + 1 := by ring
    _ ≤ Real.exp (x * (Real.exp t - 1)) := Real.add_one_le_exp _

/-- Bound for a deterministic nonnegative term. -/
theorem exp_mul_le_of_nonneg {c t : ℝ} (hc : 0 ≤ c) :
    Real.exp (t * c) ≤ Real.exp (c * (Real.exp t - 1)) := by
  apply Real.exp_le_exp.2
  have := Real.add_one_le_exp t
  nlinarith

/-- Admissible bin term: either valued in `[0,1]`, or constant and nonnegative. -/
def Admissible {τ : Type*} (X : τ → ℝ) : Prop :=
  (∀ x, 0 ≤ X x ∧ X x ≤ 1) ∨ ((∀ x y, X x = X y) ∧ ∀ x, 0 ≤ X x)

theorem Admissible.nonneg {τ : Type*} {X : τ → ℝ} (h : Admissible X) (x : τ) : 0 ≤ X x := by
  rcases h with h | h
  · exact (h x).1
  · exact h.2 x

theorem mgf_le_of_admissible {τ : Type*} [Fintype τ] [Nonempty τ] {X : τ → ℝ}
    (hX : Admissible X) (t : ℝ) :
    Ex (fun x => Real.exp (t * X x)) ≤ Real.exp (Ex X * (Real.exp t - 1)) := by
  rcases hX with h | h
  · calc Ex (fun x => Real.exp (t * X x))
        ≤ Ex (fun x => 1 + X x * (Real.exp t - 1)) := Ex_mono fun x => by
          have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.2 (h x).2)
            (h x).1 (by ring : (1 - X x) + X x = 1)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
          rw [mul_comm]; linarith
      _ = 1 + Ex X * (Real.exp t - 1) := by
          rw [Ex_add, Ex_const]
          simp only [mul_comm _ (Real.exp t - 1)]
          rw [Ex_const_mul]
      _ ≤ Real.exp (Ex X * (Real.exp t - 1)) := by linarith [Real.add_one_le_exp (Ex X * (Real.exp t - 1))]
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty τ)
    have hf : X = fun _ => X x₀ := funext fun x => h.1 x x₀
    rw [hf, Ex_const, Ex_const]
    exact exp_mul_le_of_nonneg (h.2 x₀)

variable {β : Type*} [Fintype β] [DecidableEq β] {T : β → Type*} [∀ b, Fintype (T b)]
  [∀ b, Nonempty (T b)]

/-- Exponential-moment bound for a sum of a nonnegative constant and independent admissible terms. -/
theorem mgf_sum_le (X : ∀ b, T b → ℝ) (c : ℝ) (hc : 0 ≤ c) (hX : ∀ b, Admissible (X b)) (t : ℝ) :
    Ex (fun ω : (∀ b, T b) => Real.exp (t * (c + ∑ b, X b (ω b))))
      ≤ Real.exp ((c + ∑ b, Ex (X b)) * (Real.exp t - 1)) := by
  have e1 : (fun ω : (∀ b, T b) => Real.exp (t * (c + ∑ b, X b (ω b))))
      = fun ω => Real.exp (t * c) * ∏ b, Real.exp (t * X b (ω b)) := by
    funext ω
    rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  rw [e1, Ex_const_mul, Ex_pi_prod (fun b x => Real.exp (t * X b x))]
  rw [add_mul, Real.exp_add, Finset.sum_mul, Real.exp_sum]
  refine mul_le_mul (exp_mul_le_of_nonneg hc) ?_
    (Finset.prod_nonneg fun b _ => Ex_nonneg fun x => (Real.exp_pos _).le) (Real.exp_pos _).le
  apply Finset.prod_le_prod₀ (fun b _ => Ex_nonneg fun x => (Real.exp_pos _).le)
  intro b _
  exact mgf_le_of_admissible (hX b) t

/-- Exponential Markov inequality on a product tape. -/
theorem tail_le (X : ∀ b, T b → ℝ) (c : ℝ) (hc : 0 ≤ c) (hX : ∀ b, Admissible (X b)) (t a : ℝ) :
    Pr (fun ω : (∀ b, T b) => a ≤ t * (c + ∑ b, X b (ω b)))
      ≤ Real.exp ((c + ∑ b, Ex (X b)) * (Real.exp t - 1) - a) := by
  calc Pr (fun ω : (∀ b, T b) => a ≤ t * (c + ∑ b, X b (ω b)))
      ≤ Ex (fun ω : (∀ b, T b) => Real.exp (-a) * Real.exp (t * (c + ∑ b, X b (ω b)))) := by
        apply Pr_le_Ex (fun ω => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
        intro ω hω
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
    _ = Real.exp (-a) * Ex (fun ω : (∀ b, T b) => Real.exp (t * (c + ∑ b, X b (ω b)))) :=
        Ex_const_mul _ _
    _ ≤ Real.exp (-a) * Real.exp ((c + ∑ b, Ex (X b)) * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (mgf_sum_le X c hc hX t) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Multiplicative Chernoff bound** (two-sided) for a nonnegative constant plus independent
admissible terms (each in `[0,1]`, or constant nonnegative), with mean `μ = c + ∑ E X_b`. -/
theorem chernoff (X : ∀ b, T b → ℝ) (c : ℝ) (hc : 0 ≤ c) (hX : ∀ b, Admissible (X b))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Pr (fun ω : (∀ b, T b) =>
        ε * (c + ∑ b, Ex (X b)) < |c + ∑ b, X b (ω b) - (c + ∑ b, Ex (X b))|)
      ≤ 2 * Real.exp (-(ε ^ 2 * (c + ∑ b, Ex (X b)) / 3)) := by
  set μ := c + ∑ b, Ex (X b) with hμ
  have hμ0 : 0 ≤ μ := add_nonneg hc (Finset.sum_nonneg fun b _ =>
    Ex_nonneg fun x => (hX b).nonneg x)
  set t := 2 * ε / 3 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : |t| ≤ 1 := by rw [abs_of_pos ht0]; linarith
  have htn : |-t| ≤ 1 := by rwa [abs_neg]
  have hup := tail_le X c hc hX t (t * ((1 + ε) * μ))
  have hlo := tail_le X c hc hX (-t) (-t * ((1 - ε) * μ))
  have e1 : μ * (Real.exp t - 1) - t * ((1 + ε) * μ) ≤ -(ε ^ 2 * μ / 3) := by
    have := exp_le_quad ht1
    have h2 : μ * (Real.exp t - 1 - t) ≤ μ * (3 / 4 * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    rw [ht] at h2 ⊢; nlinarith
  have e2 : μ * (Real.exp (-t) - 1) - -t * ((1 - ε) * μ) ≤ -(ε ^ 2 * μ / 3) := by
    have := exp_le_quad htn
    have h2 : μ * (Real.exp (-t) - 1 + t) ≤ μ * (3 / 4 * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hμ0
    rw [ht] at h2 ⊢; nlinarith
  calc Pr (fun ω : (∀ b, T b) => ε * μ < |c + ∑ b, X b (ω b) - μ|)
      ≤ Pr (fun ω : (∀ b, T b) => t * ((1 + ε) * μ) ≤ t * (c + ∑ b, X b (ω b)) ∨
          -t * ((1 - ε) * μ) ≤ -t * (c + ∑ b, X b (ω b))) := by
        apply Pr_mono
        intro ω hω
        rcases lt_abs.1 hω with h | h
        · left; apply mul_le_mul_of_nonneg_left _ ht0.le; linarith
        · right; nlinarith
    _ ≤ _ := Pr_or_le _ _
    _ ≤ Real.exp (-(ε ^ 2 * μ / 3)) + Real.exp (-(ε ^ 2 * μ / 3)) := by
        apply add_le_add
        · exact hup.trans (Real.exp_le_exp.2 e1)
        · exact hlo.trans (Real.exp_le_exp.2 e2)
    _ = 2 * Real.exp (-(ε ^ 2 * μ / 3)) := by ring

end Chernoff

end Counter

end FilteredWords
