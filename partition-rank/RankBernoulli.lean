module

public import RankCoins

@[expose] public section
noncomputable section
namespace PartitionRank.Coins
open Classical Finset

variable {Y Ω : Type*} [Fintype Y] [Fintype Ω]

def mass (p : ℝ) (b : Bool) := if b then p else 1-p

def independent (p : Y → ℝ) (event : (Y → Bool) → Prop) :=
  ∑ x, bit (event x) * ∏ i, mass (p i) (x i)

theorem marginal (f : Y → Ω → Bool) (w : Y → Ω → ℝ) (p : Y → ℝ)
    (law : ∀ i b, (∑ a, if f i a = b then w i a else 0) = mass (p i) b)
    (event : (Y → Bool) → Prop) : independent p event =
      ∑ z : Y → Ω, bit (event (fun i => f i (z i))) * ∏ i, w i (z i) := by
  unfold independent
  simp only [← law,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single_of_mem (fun i => f i (z i)) (mem_univ _)]
  · simp
  · intro x _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi)),mul_zero]

def couple (p q : ℝ) (z : Bool × Bool) : ℝ :=
  match z with
  | (false,false) => 1-q
  | (false,true) => q-p
  | (true,false) => 0
  | (true,true) => p

theorem independent_mono {p q : Y → ℝ} (event : (Y → Bool) → Prop)
    (down : ∀ x y, (∀ i, x i = true → y i = true) → event y → event x)
    (pos : ∀ i, 0 ≤ p i) (le : ∀ i, p i ≤ q i) (top : ∀ i, q i ≤ 1) :
    independent q event ≤ independent p event := by
  let w (i : Y) := couple (p i) (q i)
  have fst (i) (b) : (∑ a : Bool × Bool, if a.1 = b then w i a else 0) = mass (p i) b := by
    cases b <;> simp [Fintype.sum_prod_type,mass,w,couple]
  have snd (i) (b) : (∑ a : Bool × Bool, if a.2 = b then w i a else 0) = mass (q i) b := by
    cases b <;> simp [Fintype.sum_prod_type,mass,w,couple]
  rw [marginal (fun _ => Prod.fst) w _ fst,marginal (fun _ => Prod.snd) w _ snd]
  apply sum_le_sum
  intro z _
  by_cases h : ∀ i, (z i).1 = true → (z i).2 = true
  · apply mul_le_mul_of_nonneg_right
    · have e := down (fun i => (z i).1) (fun i => (z i).2) h
      by_cases m : event (fun i => (z i).2)
      · simp [bit,m,e m]
      · simp only [bit,m,↓reduceIte]; split <;> norm_num
    · apply prod_nonneg; intro i _
      obtain ⟨a,b⟩ := z i
      cases a <;> cases b <;> simp [w,couple,pos i,le i,top i]
  · push Not at h
    obtain ⟨i,ha,hb⟩ := h
    have e : z i = (true,false) := Prod.ext ha (by simpa using hb)
    rw [prod_eq_zero (mem_univ i) (by simp [e,w,couple]),mul_zero,mul_zero]

theorem independent_uniform [Nonempty Ω] (f : Y → Ω → Bool) (p : Y → ℝ)
    (law : ∀ i, ((univ.filter fun a => f i a = true).card : ℝ) = p i * Fintype.card Ω)
    (event : (Y → Bool) → Prop) (δ : ℝ)
    (rare : Rare (fun z : Y → Ω => event (fun i => f i (z i))) δ) :
    independent p event ≤ δ := by
  let w (_ : Y) (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹
  have pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have h (i) (b) : (∑ a, if f i a = b then w i a else 0) = mass (p i) b := by
    have eq : (∑ a, if f i a = true then w i a else 0) = p i := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,law]
      field_simp
    cases b with
    | true => exact eq
    | false =>
      change _ = 1-p i
      rw [eq_sub_iff_add_eq,← eq,← sum_add_distrib]
      calc
        _ = ∑ a, w i a := sum_congr rfl fun a _ => by cases f i a <;> simp
        _ = 1 := by simp [w,pos.ne']
  rw [marginal f w p h]
  simp only [w,prod_const,card_univ,← sum_mul,inv_pow]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  simpa only [Rare,Fintype.card_fun,Nat.cast_pow] using rare

end PartitionRank.Coins
end
