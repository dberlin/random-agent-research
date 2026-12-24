module

public import Split

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

/-- Number of red sites in the selected part of a split. -/
def red (R : Finset I) (x : Word I) := ∑ a ∈ R, (x a).toNat

private lemma red_swap {R : Finset I} {a b : I} (ha : a ∈ R) (hb : b ∉ R)
    (x : Word I) (xa : x a = false) (xb : x b = true) :
    red R (x ∘ Equiv.swap a b) = red R x + 1 := by
  have rest : ∑ j ∈ R.erase a, ((x ∘ Equiv.swap a b) j).toNat = ∑ j ∈ R.erase a, (x j).toNat := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    have diff : j ≠ b := fun eq => hb (eq ▸ mem)
    simp [Equiv.swap_apply_of_ne_of_ne ne diff]
  unfold red
  rw [← sum_erase_add _ _ ha,rest,← sum_erase_add R (fun j => (x j).toNat) ha]
  simp [xa,xb]

variable [Fintype I]

private lemma exchange (k : ℕ) (g : ℕ → ℝ) {R : Finset I} {a b : I}
    (ha : a ∈ R) (hb : b ∈ Rᶜ) :
    ∑ x ∈ layer I k, bit x a * (1 - bit x b) * g (red R x) =
    ∑ x ∈ layer I k, (1 - bit x a) * bit x b * g (red R x + 1) := by
  rw [← layer_invariant k (fun x => bit x a * (1 - bit x b) * g (red R x)) (Equiv.swap a b)]
  apply sum_congr rfl; intro x _
  cases xa : x a <;> cases xb : x b <;> simp [bit,xa,xb]
  rw [red_swap ha (mem_compl.mp hb) x xa xb]

private lemma odds (R : Finset I) {x : Word I} {k : ℕ} (hx : x ∈ layer I k) :
    (∑ a ∈ R, bit x a) = (red R x : ℝ) ∧
    (∑ b ∈ Rᶜ, bit x b) = (k : ℝ) - red R x ∧
    (∑ a ∈ R, (1 - bit x a)) = (R.card : ℝ) - red R x ∧
    (∑ b ∈ Rᶜ, (1 - bit x b)) = (Fintype.card I : ℝ) - R.card - k + red R x := by
  have a : (∑ i ∈ R, bit x i) = (red R x : ℝ) := by simp [bit,red]
  have b : (∑ i ∈ Rᶜ, bit x i) = (k : ℝ) - red R x := by
    have all : (∑ i, bit x i) = (k : ℝ) := by simp [bit,← mem_layer.mp hx,ones]
    linarith [sum_add_sum_compl R (bit x)]
  refine ⟨a,b,by simp [sum_sub_distrib,a],?_⟩
  rw [sum_sub_distrib,b,sum_const,nsmul_eq_mul,mul_one,card_compl,Nat.cast_sub (card_le_univ R)]
  ring

/-- Discrete integration by parts. Each exchange is counted once in each
orientation, on the actual uniform weight layer rather than an iid model. -/
theorem by_parts (R : Finset I) (k : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ layer I k, ((Fintype.card I : ℝ) * red R x - k * (R.card : ℝ)) * g (red R x) =
    ∑ x ∈ layer I k, ((R.card : ℝ) - red R x) * ((k : ℝ) - red R x) *
      (g (red R x + 1) - g (red R x)) := by
  have h : (∑ x ∈ layer I k, ∑ a ∈ R, ∑ b ∈ Rᶜ, bit x a * (1 - bit x b) * g (red R x)) =
      ∑ x ∈ layer I k, ∑ a ∈ R, ∑ b ∈ Rᶜ, (1 - bit x a) * bit x b * g (red R x + 1) := by
    rw [sum_comm,sum_comm (s := layer I k)]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm,sum_comm (s := layer I k)]
    exact sum_congr rfl fun b hb => exchange k g ha hb
  simp only [← sum_mul,← mul_sum] at h
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨a,b,c,d⟩ := odds R hx
  rw [a,b,c,d]; ring

/-- The whole absolute first moment is twice the upward flow through the
single cut at the floor of the mean. This includes constant populations. -/
theorem absolute_sum (R : Finset I) (k : ℕ) (pos : 0 < Fintype.card I) :
    let l := k * R.card / Fintype.card I
    ∑ x ∈ layer I k, |(Fintype.card I : ℝ) * red R x - k * (R.card : ℝ)| =
      2 * ((R.card : ℝ) - l) * ((k : ℝ) - l) *
        ((layer I k).filter (fun x => red R x = l)).card := by
  intro l
  let sign := fun i : ℕ => if i ≤ l then (-1 : ℝ) else 1
  have eval (i : ℕ) : |(Fintype.card I : ℝ) * i - k * (R.card : ℝ)| =
      ((Fintype.card I : ℝ) * i - k * (R.card : ℝ)) * sign i := by
    unfold sign; split
    · next hi =>
      have e : Fintype.card I * i ≤ k * R.card := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp hi
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e)),mul_neg_one]
    · next hi =>
      have e : k * R.card < Fintype.card I * i := by
        rw [Nat.mul_comm (Fintype.card I)]; exact (Nat.div_lt_iff_lt_mul pos).mp (lt_of_not_ge hi)
      rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast e)),mul_one]
  simp_rw [eval]
  have count (t : ℝ) : t * ((layer I k).filter (fun x => red R x = l)).card =
      ∑ _x ∈ (layer I k).filter (fun x => red R x = l), t := by simp [mul_comm]
  rw [by_parts,count,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : red R x = l
  · simp [e,sign]; ring
  · have eq : (red R x + 1 ≤ l) ↔ red R x ≤ l := by omega
    simp [sign,eq,e]

end
end GeodesicConsensus.Split
