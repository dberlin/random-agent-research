module
public import Anchors
@[expose] public section
namespace MissingWord.Xor
open Filter Finset
open scoped Classical
noncomputable section
variable {s W η D : ℝ} {n h m r : ℕ}

theorem logarithmic_loss (e : 0<η) (p : 0<D) : ∀ᶠ n : ℕ in atTop,
    Real.log 2 + Real.log n + η - Real.log η ≤ η*D/2*Real.sqrt n := by
  let t := η*D/8
  have tp : 0<t := by unfold t; positivity
  have q := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,q.eventually_ge_atTop
    ((Real.log 2 - 2*Real.log t + η - Real.log η)/(2*t))] with n hn g
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have z := Real.log_le_sub_one_of_pos (show 0<t*Real.sqrt n by positivity)
  rw [Real.log_mul tp.ne' (by positivity),Real.log_sqrt np.le] at z
  have v := (div_le_iff₀ (by positivity : 0<2*t)).mp g
  change _ ≤ Real.sqrt n * (2*t) at v
  rw [show η*D/2=4*t by unfold t; ring]; linarith

/-- Common balanced cost. The constants are independent of both the
factor dimensions and the representation of each answer matrix. -/
theorem balanced (hs : 1/2<s) (hu : s≤1) : ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (a : ℕ), Fintype.card (Word a) = 2*n → ∀ W : ℝ,0<W → Answers n a s W →
      c * Real.sqrt n ≤ Real.log W := by
  let η := (s-1/2)/100
  let b := η^3/4
  have e : 0<η := by unfold η; linarith
  have es : η≤1/16 := by unfold η; linarith
  have p : 0<b := by unfold b; positivity
  obtain ⟨k,M,r,h,τ,L,A⟩ := choose_anchors e b
  have hp : (0:ℝ)<h := by exact_mod_cast A.width
  let D := Real.sqrt (η/(16*h))
  have dp : 0<D := by unfold D; positivity
  refine ⟨η*D/2,by positivity,?_⟩
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [logarithmic_loss e dp,T.eventually_ge_atTop (r/η),T.eventually_ge_atTop (4/η^3),
    T.eventually_ge_atTop (6/η),(Real.tendsto_sqrt_atTop.comp T).eventually_ge_atTop (1/D),
    eventually_ge_atTop 1] with n h₀ a₁ a₂ a₃ a₄ hn
  intro a sz W pw P
  have n₁ : (0:ℝ)<n := by exact_mod_cast hn
  let m := ⌊η*n⌋₊
  let d := ⌊D*Real.sqrt n⌋₊
  have hm : (m:ℝ) ≤ η*n := Nat.floor_le (by positivity)
  have hl : r≤m := Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ e).mp a₁)
  have nh : 4≤η^3*n := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp a₂
  have z : 6≤η*n := by rw [mul_comm]; exact (div_le_iff₀ e).mp a₃
  have szD : 1 ≤ D*Real.sqrt n := by rw [mul_comm]; exact (div_le_iff₀ dp).mp a₄
  have l : (d:ℝ) ≤ D*Real.sqrt n := Nat.floor_le (by positivity)
  have room : 3+2*h*(d+1)^2 ≤ m := by
    apply Nat.le_floor; push_cast
    have le : ((d:ℝ)+1)^2 ≤ (2*(D*Real.sqrt n))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have g := mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(h:ℝ) by positivity)
    have eq : 2*(h:ℝ)*(2*(D*Real.sqrt n))^2 = η*n/2 := by
      unfold D; rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [eq] at g; linarith
  have q := obstruction A e es p (by unfold b; linarith) hl hm nh sz (by unfold η; ring) hu P room
  have u := Real.log_lt_log e q
  have x : 0<1-η := by linarith
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at u
  have t : D*Real.sqrt n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [mul_lt_mul_of_pos_right t e,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos x) (Nat.cast_nonneg d)]

theorem answer_hardness (hs : 1/2<s) (hu : s≤1) : ∃ c : ℝ,0<c ∧ ∃ n₀ : ℕ,∀ n≥n₀,
    ∀ W : ℝ,0<W → Answers (2^n) (n+1) s W → c * Real.sqrt (2^n) ≤ Real.log W := by
  obtain ⟨c,p,h⟩ := balanced hs hu
  refine ⟨c,p,?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually h)
  refine ⟨n₀,fun n hn W w P => ?_⟩
  have eq : Fintype.card (Word (n+1)) = 2*2^n := by simp [Word,pow_succ,mul_comm]
  simpa using h₀ n hn _ eq W w P

section Norm
variable {X : Type} [Fintype X] [Nonempty X]

def radius {I : Type} [Fintype I] (A : X → I → ℝ) :=
  univ.sup' univ_nonempty fun x => Real.sqrt (∑ i,(A x i)^2)

def products (M : X → X → ℝ) : Set ℝ := {u | ∃ (I : Type) (_ : Fintype I) (A B : X → I → ℝ),
  (∀ x y,M x y = ∑ i,A x i*B y i) ∧ u = radius A * radius B}

def gamma₂ (M : X → X → ℝ) := sInf (products M)

theorem products_nonempty (M : X → X → ℝ) : (products M).Nonempty := by
  let B := fun y i : X => if i=y then (1:ℝ) else 0
  exact ⟨_,X,inferInstance,M,B,fun x y => by simp [B,mul_ite],rfl⟩

theorem radius_bound {I : Type} [Fintype I] (A : X → I → ℝ) (x : X) :
    0≤radius A ∧ ∑ i,(A x i)^2 ≤ radius A ^ 2 := by
  have h : Real.sqrt (∑ i,(A x i)^2) ≤ radius A :=
    le_sup' (fun y => Real.sqrt (∑ i,(A y i)^2)) (mem_univ x)
  exact Real.sqrt_le_iff.mp h

theorem balance (M : X → X → ℝ) (w : 0<W) (g : gamma₂ M < W) : factor M W := by
  obtain ⟨_,⟨I,inst,A,B,eq,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (products_nonempty M) g
  by_cases z : radius A = 0
  · refine ⟨I,inst,fun _ _ => 0,fun _ _ => 0,?_,by simp [w.le],by simp [w.le]⟩
    intro x y; rw [eq]; apply sum_congr rfl; intro i _
    have a := (single_le_sum (f := fun j => (A x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (radius_bound A x).2
    rw [z] at a; rw [show A x i=0 by nlinarith]; ring
  have p := lt_of_le_of_ne (radius_bound A (Classical.arbitrary X)).1 (Ne.symm z)
  let t := Real.sqrt W / radius A
  have t₀ : 0<t := by unfold t; positivity
  have r : t*radius A=Real.sqrt W := div_mul_cancel₀ _ z
  have l : radius B/t ≤ Real.sqrt W := by
    rw [div_le_iff₀ t₀]; apply le_of_mul_le_mul_left _ p
    linarith [congrArg (fun a => a * Real.sqrt W) r,Real.sq_sqrt w.le]
  refine ⟨I,inst,fun x i => t*A x i,fun y i => B y i/t,?_,?_,?_⟩
  · intro x y; rw [eq]; exact sum_congr rfl fun _ _ => by field_simp
  · intro x; simp only [mul_pow,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (radius_bound A x).2 (sq_nonneg t)).trans_eq
      (by rw [← mul_pow,r,Real.sq_sqrt w.le])
  · intro y; simp only [div_pow]; simp only [div_eq_mul_inv,← sum_mul]
    apply (mul_le_mul_of_nonneg_right (radius_bound B y).2 (by positivity : 0≤(t^2)⁻¹)).trans
    rw [← div_eq_mul_inv,← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (radius_bound B y).1 t₀.le) l 2).trans_eq (Real.sq_sqrt w.le)
end Norm

/-- No common choice of dimension, attained infimum or normalization of
output mass is required. -/
theorem norm_lower (hs : 1/2<s) (hu : s≤1) : ∃ c : ℝ,0<c ∧ ∃ n₀ : ℕ,∀ n≥n₀,
    ∀ P : Word (n+1) → Rows (2^n) (n+1) → Rows (2^n) (n+1) → ℝ,
      (∀ z x y,0≤P z x y) → (∀ x y,∑ z,P z x y ≤ 1) → (∀ x y,s≤∑ z ∈ valid x y,P z x y) →
      ∃ z,c*Real.sqrt (2^n) ≤ Real.log (2+gamma₂ (P z)) := by
  obtain ⟨c,p,n₀,h⟩ := answer_hardness hs hu
  refine ⟨c/2,by positivity,n₀,fun n hn P a b q => ?_⟩
  let t := c/2*Real.sqrt (2^n)
  have u : ∃ z,Real.exp t ≤ gamma₂ (P z) := by
    by_contra! g
    have y := h n hn (Real.exp t) (Real.exp_pos t) ⟨P,a,b,q,fun z => balance _ (Real.exp_pos _) (g z)⟩
    rw [Real.log_exp] at y; unfold t at y
    linarith [show 0<c*Real.sqrt (2^n) by positivity]
  obtain ⟨z,e⟩ := u
  exact ⟨z, (Real.log_exp t).symm.le.trans (Real.log_le_log (Real.exp_pos _) (by linarith))⟩

#print axioms balanced
#print axioms answer_hardness
#print axioms balance
#print axioms norm_lower
end
end MissingWord.Xor
