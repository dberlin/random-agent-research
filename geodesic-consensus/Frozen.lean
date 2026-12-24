module

public import Noise

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

lemma fair_mono {f g : Word I → ℝ} (h : ∀ x, f x ≤ g x) : fair f ≤ fair g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma fair_mul (r : ℝ) (f : Word I → ℝ) : fair (fun x => r*f x) = r*fair f := by
  unfold fair; rw [← mul_sum,mul_left_comm]

lemma fair_sum {α : Type} (s : Finset α) (f : α → Word I → ℝ) :
    ∑ a ∈ s, fair (f a) = fair (fun x => ∑ a ∈ s, f a x) := by
  unfold fair; rw [← mul_sum,sum_comm]

@[simp] lemma fair_const (r : ℝ) : fair (fun _ : Word I => r) = r := by
  rw [← fair_mask (fun _ => true),toss_const]

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

lemma density_nonneg (E : Set (Word I)) : 0 ≤ density E := by
  rw [← fair_const (I := I) 0]; exact fair_mono fun x => bit_nonneg _

lemma density_le_one (E : Set (Word I)) : density E ≤ 1 := by
  rw [← fair_const (I := I) 1]; apply fair_mono; intro x; unfold bit; split <;> norm_num

def pin (S : Finset I) (a x : Word I) : Word I := fun i => if i ∈ S then a i else x i

omit [Fintype I] in
@[simp] lemma pin_twice (S : Finset I) (a x y : Word I) : pin S (pin S a x) y = pin S a y := by
  funext i; by_cases e : i ∈ S <;> simp [pin,e]

/-- Exchange the pinned coordinates between two independent fair words. -/
lemma fair_pin (S : Finset I) (g : Word I → ℝ) :
    fair (fun a => fair fun x => g (pin S a x)) = fair g := by
  let swap := fun z : Word I × Word I => (pin S z.2 z.1,pin S z.1 z.2)
  have inv : Function.Involutive swap := by
    rintro ⟨a,x⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swap,pin,h]
  have eq : ∑ z : Word I × Word I, g (pin S z.1 z.2) = ∑ z : Word I × Word I, g z.2 :=
    Equiv.sum_comp (inv.toPerm) (fun z => g z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  calc
    _ = fair (fun _ : Word I => fair g) := by unfold fair; rw [← mul_sum,eq,mul_sum]
    _ = _ := fair_const _

/-- The original event is tested after pinning, not recomputed in the smaller chart. -/
def cylinder (E : Set (Word I)) (S : Finset I) (a : Word I) : Set (Word I) :=
  {x | pin S a x ∈ E}

def frozen (t : ℝ) (S : Finset I) (x : Word I) (E : Set (Word I)) :=
  toss univ t fun R => toss R (1/2) fun Z => bit (pin S x (resample x R Z) ∈ E)

variable {S : Finset I} {t b : ℝ} {E L : Set (Word I)}

/-- Average over fixed signs before choosing a witness. No independence of the
frozen set and the live event is needed. -/
lemma frozen_bound (ht : t ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (sub : E ⊆ L) (cap : ∀ a, density (cylinder L S a) ≤ b) :
    fair (fun x => bit (x ∈ E)*frozen t S x E) ≤ b^(t/2)*density E := by
  let g := fun x => bit (x ∈ E)*frozen t S x E
  change fair g ≤ _
  unfold density
  rw [← fair_pin S g,← fair_pin S (fun x => bit (x ∈ E)),← fair_mul]
  apply fair_mono
  intro a
  have exactNoise : fair (fun x => g (pin S a x)) ≤ density (cylinder E S a) ^ (2/(2-t)) := by
    refine le_trans (le_of_eq ?_) (noise_bound (cylinder E S a) ht)
    congr 1; funext x
    unfold g frozen
    congr 1
    apply toss_congr
    intro R _; apply toss_congr
    intro Z _
    have eq : pin S (pin S a x) (resample (pin S a x) R Z) = pin S a (resample x R Z) := by
      funext i; by_cases hi : i ∈ S <;> simp [pin,resample,hi]
    rw [eq]
    rfl
  have le : density (cylinder E S a) ≤ b := by
    refine le_trans ?_ (cap a)
    apply fair_mono; exact fun _ => bit_mono fun h => sub h
  have nn := density_nonneg (cylinder E S a)
  have den : 0 < 2-t := by linarith [ht.2]
  have exp : 1+t/2 ≤ 2/(2-t) := (le_div_iff₀ den).mpr (by nlinarith [sq_nonneg t])
  refine exactNoise.trans ?_
  calc
    _ ≤ density (cylinder E S a)^(1+t/2) :=
      Real.rpow_le_rpow_of_exponent_ge' nn (le.trans hb.2) (by linarith [ht.1]) exp
    _ = density (cylinder E S a)^(t/2)*density (cylinder E S a) := by
      rw [add_comm,Real.rpow_add_of_nonneg nn (by linarith [ht.1]) (by norm_num),Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow nn le (by linarith [ht.1])) nn

end
end GeodesicConsensus
