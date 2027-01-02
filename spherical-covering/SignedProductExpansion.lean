module

public import SignedProductLaw
public import SignedProductConvolution

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory ProbabilityTheory Finset SignedRegularCone

/-! Coefficients of the joint moment generating function of (Y,U).
Only finite binomial expansions are used; analyticity of an MGF is not required. -/

private def mono (j : ℕ) (x : ℝ) := x^j/(j.factorial:ℝ)
private def term (j h : ℕ) (x : ℝ × ℝ) := mono j x.1*mono h x.2

private lemma mono_add (j : ℕ) (x y : ℝ) :
    mono j (x+y) = ∑ i ∈ Finset.range (j+1), mono i x * mono (j-i) y := by
  rw [mono,add_pow,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hf := choose_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold mono
  field_simp
  linarith only [congrArg (fun t => x^i * y^(j-i) * t) hf]

private lemma term_add (j h : ℕ) (x y : ℝ × ℝ) :
    term j h (x+y) = ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
      term a b x * term (j-a) (h-b) y := by
  simp only [term,Prod.fst_add,Prod.snd_add,mono_add]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {p : ℕ} {K m : ℝ}
local notation "ν" => law p K m
local notation "π₀" => joint p K m
local notation "S₀" => S p K m
local notation "F₀" => field p K m
local notation "P" => (p:ℝ)
local notation "s₀" => (1/P)
local notation "Ω" => (Fin p → ℝ)

private def vec (s m : ℝ) (i : Fin p) (b : Ω) := (Y s m (b i), U m (b i))
private def block (s m : ℝ) (t : Finset (Fin p)) (j h : ℕ) := term j h ∘ ∑ i ∈ t, vec s m i

namespace Law
variable (g : Law p K m)
include g

private lemma single (i : Fin p) (j h : ℕ) :
    Integrable (term j h ∘ vec S₀ m i) π₀ ∧
    (∫ b, (term j h ∘ vec S₀ m i) b ∂π₀) = F₀ j h / ((j.factorial:ℝ)*h.factorial) := by
  have := g.probability
  let f := fun x => (Y S₀ m x ^ j * U m x ^ h)/((j.factorial:ℝ)*h.factorial)
  have hf : Integrable f ν := (g.integrable (g.field_has j h)).div_const _
  have he : term j h ∘ vec S₀ m i = f ∘ (fun b : Ω => b i) := by
    funext b
    simp only [Function.comp_apply,term,mono,vec,f,div_mul_div_comm]
  have hm : MeasurePreserving (fun b : Ω => b i) π₀ ν := measurePreserving_eval _ i
  rw [he]
  refine ⟨hm.integrable_comp_of_integrable hf,?_⟩
  have he' := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable f ((π₀).map (fun b : Ω => b i)) by rw [hm.map_eq]; exact hf.1)
  rw [hm.map_eq] at he'
  change (∫ b, f (b i) ∂π₀) = _
  rw [← he',show (∫ x, f x ∂ν) = (∫ x, Y S₀ m x^j * U m x^h ∂ν)/((j.factorial:ℝ)*h.factorial)
    from integral_div _ _,g.integral]
  rfl

private lemma indep {t : Finset (Fin p)} {i : Fin p} (hi : i ∉ t) (a b j h : ℕ) :
    IndepFun (block S₀ m t a b) (term j h ∘ vec S₀ m i) π₀ := by
  have := g.probability
  have hv : iIndepFun (vec (p := p) S₀ m) π₀ :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ x => (Y S₀ m x,U m x))
      (fun _ => by unfold Y U X; fun_prop)
  have hm (l : Fin p) : Measurable (vec S₀ m l) := by unfold vec Y U X; fun_prop
  exact (hv.indepFun_finsetSum_of_notMem hm hi).comp
    (show Measurable (term a b) by unfold term mono; fun_prop)
    (show Measurable (term j h) by unfold term mono; fun_prop)

private lemma expansion (t : Finset (Fin p)) (j h : ℕ) : Integrable (block S₀ m t j h) π₀ ∧
    (∫ b, block S₀ m t j h b ∂π₀) = coeff F₀ t.card j h := by
  have := g.joint_probability
  induction t using Finset.induction_on generalizing j h with
  | empty =>
    rw [card_empty,coeff_zero]
    cases j <;> cases h <;> simp [block,term,mono,Function.comp_def]
  | @insert i t hi ih =>
    let W := fun a b => block S₀ m t a b * (term (j-a) (h-b) ∘ vec S₀ m i)
    have hm (a b : ℕ) : Integrable (W a b) π₀ := (g.indep hi a b _ _).integrable_mul
      (ih a b).1 (g.single i _ _).1
    have he : block S₀ m (insert i t) j h = (fun x => ∑ a ∈ Finset.range (j+1),
        ∑ b ∈ Finset.range (h+1), W a b x) := by
      funext x
      simp only [block,Function.comp_apply,sum_insert hi,Pi.add_apply,W,Pi.mul_apply]
      rw [add_comm,term_add]
    rw [he]
    have hi' (a : ℕ) : Integrable (fun x => ∑ b ∈ Finset.range (h+1), W a b x) π₀ :=
      integrable_finsetSum _ (fun b _ => hm a b)
    refine ⟨integrable_finsetSum _ (fun a _ => hi' a),?_⟩
    rw [integral_finsetSum _ (fun a _ => hi' a),card_insert_of_notMem hi,
      coeff_add g.field_zero g.Y_center g.field_one]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hm a b)]
    refine sum_congr rfl fun b _ => ?_
    have hs := g.single i (j-a) (h-b)
    exact ((g.indep hi a b _ _).integral_mul_eq_mul_integral
      (ih a b).1.1 hs.1.1).trans (congrArg₂ (· * ·) (ih a b).2 hs.2)

lemma mixed (j h : ℕ) :
    Integrable (fun b : Ω => aveY S₀ m b ^ j * shift m b ^ h) π₀ ∧
    (∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ h ∂π₀) =
      (j.factorial:ℝ)*h.factorial * coeff F₀ p j h * s₀^(j+h) := by
  have he : (fun b : Ω => aveY S₀ m b ^ j * shift m b ^ h) =
      fun b => ((j.factorial:ℝ)*h.factorial*s₀^(j+h))*block S₀ m univ j h b := by
    funext b
    have hp := g.hp
    have hv : (∑ i : Fin p, vec S₀ m i) b =
        (∑ i, Y S₀ m (b i), ∑ i, U m (b i)) := by
      rw [Finset.sum_apply]
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,vec]
    simp only [aveY,shift,block,Function.comp_apply,term,mono,hv,pow_add,div_pow,one_pow]
    field_simp
  obtain ⟨hi,hu⟩ := g.expansion univ j h
  rw [card_univ,Fintype.card_fin] at hu
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hu]
  ring

lemma mixed_part {j h : ℕ} (hl : 3 ≤ j+h) (hu : (j+h)/2 ≤ p) :
    P^2*(∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ h ∂π₀) = part s₀ F₀ j h := by
  have hp := g.hp
  have hn : 0 < p := by exact_mod_cast hp
  rw [(g.mixed j h).2,part_eq hn hl hu,show s₀^(j+h) = s₀^(j+h-2)*s₀^2 by
    rw [← pow_add,show j+h-2+2 = j+h by omega]]
  field_simp

private lemma term_int (j h : ℕ) :
    Integrable (fun b : Ω => aveY S₀ m b ^ j * shift m b ^ h * (1-2*shift m b)^2) π₀ ∧
    (∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ h * (1-2*shift m b)^2 ∂π₀) =
      (∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ h ∂π₀) -
      4*(∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ (h+1) ∂π₀) +
      4*(∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ (h+2) ∂π₀) := by
  let F := fun r (b : Ω) => aveY S₀ m b ^ j * shift m b ^ r
  have hi (r : ℕ) : Integrable (F r) π₀ := (g.mixed j r).1
  have he : (fun b : Ω => aveY S₀ m b ^ j * shift m b ^ h * (1-2*shift m b)^2) =
      (fun b => F h b - 4*F (h+1) b + 4*F (h+2) b) := by funext b; unfold F; ring
  rw [he]
  have hs := (hi h).sub' ((hi (h+1)).const_mul 4)
  refine ⟨hs.fun_add ((hi (h+2)).const_mul 4),?_⟩
  rw [integral_add hs ((hi (h+2)).const_mul 4),integral_sub (hi h) ((hi _).const_mul 4),
    integral_const_mul,integral_const_mul]

private lemma obs_expand (l : ℕ) : Integrable (obs (p := p) S₀ m l) π₀ ∧
    (∫ b, obs S₀ m l b ∂π₀) = ∑ j ∈ Finset.range (l+1), (l.choose j:ℝ)*(-S₀)^(l-j)*
      (∫ b : Ω, aveY S₀ m b ^ j * shift m b ^ (2*(l-j)) * (1-2*shift m b)^2 ∂π₀) := by
  let c := fun j => (l.choose j:ℝ)*(-S₀)^(l-j)
  let F := fun j (b : Ω) => c j*(aveY S₀ m b ^ j * shift m b ^ (2*(l-j)) * (1-2*shift m b)^2)
  have he : obs (p := p) S₀ m l = fun b => ∑ j ∈ Finset.range (l+1), F j b := by
    funext b
    rw [obs,gap,sub_eq_add_neg,← neg_mul,add_pow,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold F c
    rw [mul_pow (-S₀),← pow_mul]
    ring
  have hi (j : ℕ) : Integrable (F j) π₀ := (g.term_int j _).1.const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

lemma obs_integrable (l : ℕ) : Integrable (obs (p := p) S₀ m l) π₀ := (g.obs_expand l).1

/-- Exact higher product moments, with the normalization used in `raised`. -/
lemma raised_eq {l : ℕ} (hl : 3 ≤ l) (hp : l+1 ≤ p) :
    P^2*product p K m (obs S₀ m l) = raised s₀ S₀ F₀ l := by
  rw [g.product_eq,(g.obs_expand l).2,raised,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [(g.term_int j _).2,mul_left_comm (P^2), mul_add, mul_sub, mul_left_comm (P^2) 4,
    mul_left_comm (P^2) 4,g.mixed_part (by omega) (by omega),g.mixed_part (by omega) (by omega),
    g.mixed_part (by omega) (by omega)]

omit g in
private lemma powers_one (f : ℕ → ℕ → ℝ) (j h : ℕ) : powers f 1 j h = fields f j h := by
  rw [powers]
  simp [powers,ite_and,ite_mul]

omit g in
private lemma coeff_two (hp : 0 < p) (f : ℕ → ℕ → ℝ) :
    coeff f p 2 0 = p * (f 2 0/2) := by
  rw [coeff,sum_eq_single_of_mem 1 (mem_range.mpr (by omega)),powers_one,fields]
  · norm_num [Nat.factorial]
  intro i _ hi
  rcases eq_or_ne i 0 with rfl|hi'
  · simp [powers]
  rw [powers_vanish _ (by omega : 2+0 < 2*i),mul_zero]

lemma ave_second : P^2*(∫ b : Ω, aveY S₀ m b ^ 2 ∂π₀) = P * F₀ 2 0 := by
  have hp := g.hp
  have he := (g.mixed 2 0).2
  rw [coeff_two (by exact_mod_cast hp)] at he
  norm_num [Nat.factorial] at he
  rw [he]
  field_simp

omit g in
set_option maxHeartbeats 1500000 in
private lemma low_part (s u : ℝ) (f : ℕ → ℕ → ℝ) (he : f 0 2 = u-1) :
    (part s f 0 4-4*part s f 0 5+4*part s f 0 6)*u^2 -
    2*u*(part s f 1 2-4*part s f 1 3+4*part s f 1 4) -
    4*part s f 2 1+4*part s f 2 2 = diff s u f := by
  have h₁ : Finset.Icc 1 1 = {1} := by decide
  have h₂ : Finset.Icc 1 2 = {1,2} := by decide
  have h₃ : Finset.Icc 1 3 = {1,2,3} := by decide
  norm_num [part,h₁,h₂,h₃,show powers f 3 0 6 =
    ∑ b ∈ Finset.range 7, powers f 2 0 b*fields f 0 (6-b) by rw [powers]; simp,
    show ∀ j h, powers f 2 j h =
      ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
        fields f a b * fields f (j-a) (h-b) by intros; rw [powers]; simp only [powers_one],
    powers_one,fields,factor,Nat.factorial,sum_range_succ,prod_range_succ,diff,he]
  ring

lemma square_eq (hp : 3 ≤ p) : P*product p K m (obs S₀ m 2) =
    F₀ 2 0 + s₀*diff s₀ S₀ F₀ := by
  have h := g.hp
  have he : P^2*product p K m (obs S₀ m 2) = P*F₀ 2 0 + diff s₀ S₀ F₀ := by
    rw [g.product_eq,(g.obs_expand 2).2,← low_part _ _ _ g.field_two]
    rw [← g.ave_second,
      ← g.mixed_part (j := 0) (h := 4) (by decide) (by omega),
      ← g.mixed_part (j := 0) (h := 5) (by decide) (by omega),
      ← g.mixed_part (j := 0) (h := 6) (by decide) (by omega),
      ← g.mixed_part (j := 1) (h := 2) (by decide) (by omega),
      ← g.mixed_part (j := 1) (h := 3) (by decide) (by omega),
      ← g.mixed_part (j := 1) (h := 4) (by decide) (by omega),
      ← g.mixed_part (j := 2) (h := 1) (by decide) (by omega),
      ← g.mixed_part (j := 2) (h := 2) (by decide) (by omega)]
    norm_num [sum_range_succ,(g.term_int _ _).2]
    ring
  field_simp
  linarith only [he]

lemma weighted_eq (hp : 5 ≤ p) (A B : ℝ) :
    P*product p K m (fun b => obs S₀ m 2 b - A*obs S₀ m 3 b + B*obs S₀ m 4 b) =
      F₀ 2 0 + s₀*(diff s₀ S₀ F₀-A*raised s₀ S₀ F₀ 3+B*raised s₀ S₀ F₀ 4) := by
  have hh := g.hp
  have h₂ := g.square_eq (by omega)
  have h₃ := g.raised_eq (l := 3) (by decide) (by omega)
  have h₄ := g.raised_eq (l := 4) (by decide) hp
  rw [g.product_eq] at h₂ h₃ h₄
  rw [g.product_eq,integral_add ((g.obs_integrable 2).sub'
      ((g.obs_integrable 3).const_mul _)) ((g.obs_integrable 4).const_mul _),
    integral_sub (g.obs_integrable 2) ((g.obs_integrable 3).const_mul _),
    integral_const_mul,integral_const_mul,← h₃,← h₄]
  field_simp at h₂ ⊢
  linarith only [h₂]

lemma ave_third (hp : 2 ≤ p) :
    P^2*(∫ b : Ω, aveY S₀ m b ^ 3 ∂π₀) = F₀ 3 0 := by
  have he := g.mixed_part (j := 3) (h := 0) (by decide) (by omega)
  norm_num [part,show Finset.Icc 1 1 = {1} by decide,powers_one,fields,factor,
    Nat.factorial,prod_range_succ] at he
  linarith only [he]

lemma ave_fourth (hp : 2 ≤ p) :
    P^2*(∫ b : Ω, aveY S₀ m b ^ 4 ∂π₀) = s₀*F₀ 4 0+3*(1-s₀)*(F₀ 2 0)^2 := by
  have he := g.mixed_part (j := 4) (h := 0) (by decide) (by omega)
  simp only [mul_one,pow_zero] at he
  rw [he]
  norm_num [part,show Finset.Icc 1 2 = {1,2} by decide,show powers F₀ 2 4 0 =
      ∑ a ∈ Finset.range 5, fields F₀ a 0*fields F₀ (4-a) 0 by rw [powers]; simp [powers_one],
    powers_one,fields,factor,Nat.factorial,sum_range_succ,prod_range_succ]
  ring

lemma shift_sixth (hp : 3 ≤ p) :
    P^3*(∫ b : Ω, shift m b ^ 6 ∂π₀) = s₀^2*F₀ 0 6 +
      s₀*(1-s₀)*(15*(S₀-1)*F₀ 0 4+10*(F₀ 0 3)^2) + 15*(1-s₀)*(1-2*s₀)*(S₀-1)^3 := by
  have h := g.hp
  have he := g.mixed_part (j := 0) (h := 6) (by decide) hp
  simp only [one_mul,pow_zero] at he
  rw [pow_succ',mul_assoc,he]
  norm_num [part,show Finset.Icc 1 3 = {1,2,3} by decide,show powers F₀ 3 0 6 =
    ∑ b ∈ Finset.range 7, powers F₀ 2 0 b*fields F₀ 0 (6-b) by rw [powers]; simp,
    show ∀ j h, powers F₀ 2 j h =
      ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
        fields F₀ a b * fields F₀ (j-a) (h-b) by intros; rw [powers]; simp only [powers_one],
    powers_one,fields,factor,Nat.factorial,sum_range_succ,prod_range_succ,g.field_two]
  field_simp
  ring

end Law
end SphericalCovering.SignedProductMoments
