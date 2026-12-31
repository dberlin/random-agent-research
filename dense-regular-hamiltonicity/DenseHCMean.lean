module

public import DenseHCEnergy

@[expose] public section

namespace DenseHC.Factor.Sample
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def mean (f : A → ℝ) := (∑ a, f a) / Nat.card A
noncomputable def mass (P : A → Prop) := mean (fun a => ind (P a))

theorem mass_eq (P : A → Prop) : mass P = size P / Nat.card A := by
  rw [size_sum]; rfl

theorem denominator (A : Type) [Fintype A] [Nonempty A] : 0 < (Nat.card A : ℝ) := by
  exact_mod_cast Nat.card_pos

theorem mean_add (f g : A → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean; rw [sum_add_distrib,add_div]

theorem mean_sub (f g : A → ℝ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  unfold mean; rw [sum_sub_distrib,sub_div]

theorem mean_mul (k : ℝ) (f : A → ℝ) :
    mean (fun a => k * f a) = k * mean f := by
  unfold mean; rw [← mul_sum,mul_div_assoc]

theorem mean_comm (f : A → B → ℝ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]; ring

theorem mean_sum (f : A → B → ℝ) :
    mean (fun a => ∑ b, f a b) = ∑ b, mean (fun a => f a b) := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv,← sum_mul]

theorem mean_prod (f : A × B → ℝ) :
    mean f = mean fun a => mean fun b => f (a,b) := by
  simp only [mean,Nat.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev,mul_assoc]

theorem mean_equiv (e : A ≃ B) (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) :
    mean f = mean g := by
  unfold mean; rw [Nat.card_congr e,Fintype.sum_equiv e f g h]

theorem mean_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem mean_const [Nonempty A] (c : ℝ) : mean (fun _ : A => c) = c := by
  unfold mean
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm,
    mul_div_cancel_right₀ _ (denominator A).ne']

theorem some_le [Nonempty A] (f : A → ℝ) : ∃ a, f a ≤ mean f := by
  obtain ⟨a,_,minim⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a,(mean_const (A := A) (f a)).symm.le.trans (mean_mono fun i => minim i (mem_univ i))⟩

theorem mass_range [Nonempty A] (P : A → Prop) : 0 ≤ mass P ∧ mass P ≤ 1 := by
  rw [mass_eq]
  exact ⟨div_nonneg (size_nonneg _) (denominator A).le,
    (div_le_one (denominator A)).mpr (size_le _)⟩

theorem mass_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : mass P ≤ mass Q :=
  mean_mono fun a => ind_mono (h a)

theorem mass_union {P Q R : A → Prop} (h : ∀ a, P a → Q a ∨ R a) :
    mass P ≤ mass Q + mass R := by
  rw [mass_eq,mass_eq,mass_eq,← add_div]
  exact div_le_div_of_nonneg_right (size_union_le h) (Nat.cast_nonneg _)

theorem markov (f : A → ℝ) (P : A → Prop) (nn : ∀ a, 0 ≤ f a) {t : ℝ}
    (high : ∀ a, P a → t ≤ f a) : t * mass P ≤ mean f := by
  unfold mass
  rw [← mean_mul]
  apply mean_mono
  intro i
  by_cases h : P i
  · simpa [ind,h] using high i h
  · simpa [ind,h] using nn i

/-- Swap one draw with a fresh independent one; the entire table of
samples, including all the other coordinates, remains uniform. -/
noncomputable def refresh (i : B) : ((B → A) × A) ≃ ((B → A) × A) :=
  let swap := fun y : (B → A) × A => (fun j => if j = i then y.2 else y.1 j,y.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨f,a⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [swap,h]
    · simp [swap]
  ⟨swap,swap,inv,inv⟩

variable [Nonempty A]

theorem sample_mean (f : A → ℝ) (i : B) :
    mean (fun y : B → A => f (y i)) = mean f := by
  have e := mean_equiv (refresh (A := A) i) (fun z => f (z.1 i)) (fun z => f z.2) (fun _ => rfl)
  rw [mean_prod,mean_prod] at e
  simpa only [mean_const] using e

theorem centered {f : A → ℝ} (h : mean f = 0) {i j : B} (ne : j ≠ i) :
    mean (fun y : B → A => f (y i) * f (y j)) = 0 := by
  have e := mean_equiv (refresh (A := A) i) (fun z => f (z.1 i) * f (z.1 j))
    (fun z => f (z.1 j) * f z.2) (by
      intro a
      change f (a.1 i) * f (a.1 j) = f (if j = i then a.2 else a.1 j) * f (a.1 i)
      rw [ite_eq_right ne,mul_comm])
  rw [mean_prod,mean_prod] at e
  simpa only [mean_const,mean_mul,h,mul_zero] using e

end DenseHC.Factor.Sample
