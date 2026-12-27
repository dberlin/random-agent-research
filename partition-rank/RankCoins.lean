module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PartitionRank.Coins
open Classical Finset

variable {Ω J X : Type*}

def bit (p : Prop) : ℝ := if p then 1 else 0

def Rare [Fintype Ω] (p : Ω → Prop) (δ : ℝ) : Prop :=
  (∑ c, bit (p c)) ≤ δ * Fintype.card Ω

theorem Rare.mono [Fintype Ω] {p q : Ω → Prop} {δ ε : ℝ} (hp : Rare p δ)
    (sub : ∀ c, q c → p c) (le : δ ≤ ε) : Rare q ε := by
  unfold Rare at hp ⊢
  refine le_trans (sum_le_sum (s := univ) (g := fun c => bit (p c)) ?_) (hp.trans ?_)
  · intro c _
    by_cases h : q c
    · simp [bit,h,sub c h]
    · simp only [bit,h,↓reduceIte]; split <;> norm_num
  · exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)

theorem Rare.union [Fintype Ω] {p q : Ω → Prop} {δ ε : ℝ} (hp : Rare p δ) (hq : Rare q ε) :
    Rare (fun c => p c ∨ q c) (δ+ε) := by
  unfold Rare at *
  rw [add_mul]
  apply le_trans _ (add_le_add hp hq)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases h : p c <;> by_cases k : q c <;> norm_num [bit,h,k]

theorem rare_exists [Fintype Ω] [Fintype J] (p : Ω → J → Prop) (δ : ℝ)
    (h : ∀ j, Rare (fun c => p c j) δ) : Rare (fun c => ∃ j, p c j) (Fintype.card J * δ) := by
  unfold Rare at *
  calc
    _ ≤ ∑ c, ∑ j, bit (p c j) := by
      apply sum_le_sum
      intro c _
      have pos (j : J) (_ : j ∈ univ) : 0 ≤ bit (p c j) := by unfold bit; split <;> norm_num
      by_cases e : ∃ j, p c j
      · obtain ⟨j,hj⟩ := e
        have he : ∃ k, p c k := ⟨j,hj⟩
        simpa [bit,hj,he] using (single_le_sum pos (mem_univ j))
      · simp [bit,e]
    _ = ∑ j, ∑ c, bit (p c j) := sum_comm
    _ ≤ ∑ _j : J, δ * Fintype.card Ω := sum_le_sum fun j _ => h j
    _ = _ := by simp [mul_assoc]

def hits (s : Finset X) (b : Bool) (c : X → Bool) := (s.filter fun x => c x = b).card

private theorem lower_weight (s : Finset X) (b : Bool) (c : X → Bool) :
    bit (4 * hits s b c < s.card) ≤
      ∏ x ∈ s, ((6/5 : ℝ) * if c x = b then 1/2 else 1) := by
  rw [prod_mul_distrib,prod_const,← prod_filter,prod_const]
  change bit (4 * hits s b c < s.card) ≤ (6/5 : ℝ)^s.card * (1/2 : ℝ)^(hits s b c)
  unfold bit
  split
  next h =>
    calc
      (1 : ℝ) ≤ ((6/5 : ℝ)^4 * (1/2))^(hits s b c) := one_le_pow₀ (by norm_num)
      _ = (6/5 : ℝ)^(4*hits s b c) * (1/2 : ℝ)^(hits s b c) := by rw [mul_pow,pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h.le) (by positivity)
  next => positivity

/-- The moment estimate is taken on the entire label universe. Only the
entries of the prescribed set affect the lower-tail event. -/
theorem fair [Fintype X] (s : Finset X) (b : Bool) :
    Rare (fun c : X → Bool => 4 * hits s b c < s.card) (Real.exp (-(s.card : ℝ)/16)) := by
  let f (x : X) (t : Bool) : ℝ := if x ∈ s then (6/5) * (if t = b then 1/2 else 1) else 1
  have e (x : X) : (∑ t, f x t) = (if x ∈ s then (9/10 : ℝ) else 1) * 2 := by
    by_cases h : x ∈ s <;> cases b <;> norm_num [f,h,Fintype.sum_bool]
  unfold Rare
  calc
    _ ≤ ∑ c : X → Bool, ∏ x, f x (c x) := by
      apply sum_le_sum
      intro c _
      simpa [f,← prod_filter] using lower_weight s b c
    _ = (9/10 : ℝ)^s.card * (Fintype.card (X → Bool) : ℝ) := by
      rw [← Fintype.prod_sum]
      simp only [e,prod_mul_distrib,← prod_filter,prod_const,card_univ,Fintype.card_fun,
        Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [show -(s.card : ℝ)/16 = s.card * (-(1:ℝ)/16) by ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1:ℝ)/16)]) _

def outside (s : Finset X) (u v : X → Bool) (x : X) := if x ∈ s then u x else v x

/-- Expose just `s`, then choose a new test depending arbitrarily on those
coins. Swapping complements of `s` on two independent draws is bijective. -/
theorem conditional [Fintype X] (s : Finset X) (p : (X → Bool) → Prop) (δ : ℝ)
    (h : ∀ c, Rare (fun d => p (outside s c d)) δ) : Rare p δ := by
  let C := X → Bool
  let sw (z : C × C) := (outside s z.1 z.2,outside s z.2 z.1)
  have inv : Function.Involutive sw := by
    rintro ⟨c,d⟩
    apply Prod.ext <;> funext x <;> by_cases hx : x ∈ s <;> simp [sw,outside,hx]
  let e : (C × C) ≃ (C × C) := ⟨sw,sw,inv,inv⟩
  have eq := Equiv.sum_comp e (fun z => bit (p z.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  have bound := sum_le_sum (s := (univ : Finset C)) (fun c _ => h c)
  change (∑ c : C, ∑ d : C, bit (p (outside s c d))) ≤ ∑ _c : C, δ * Fintype.card C at bound
  change (∑ c : C, ∑ d : C, bit (p (outside s c d))) = ∑ c : C, ∑ _d : C, bit (p c) at eq
  rw [eq] at bound
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast Fintype.card_pos (α := C))

end PartitionRank.Coins
end
