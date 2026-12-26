module
public import PackingExperiment
public import PackingCopies
public import RoundingProfile

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset Real
open scoped Classical

/-- The additive copy and degree rounding errors disappear at arbitrary scale. -/
private theorem remove_rounding {M L n N : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (h : ∀ r : ℝ, 1 ≤ r → r^2 * M - N ≤ 3 * (r * L + n)^2) : M ≤ 3 * L^2 := by
  by_contra! bad
  let r := (6 * L * n + 3 * n^2 + N) / (M - 3 * L^2) + 1
  have pos : 0 < M - 3 * L^2 := sub_pos.mpr bad
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  have big : 6 * L * n + 3 * n^2 + N < r * (M - 3 * L^2) :=
    (div_lt_iff₀ pos).mp (lt_add_one _)
  have hs := mul_lt_mul_of_pos_left big (zero_lt_one.trans_le hr)
  nlinarith only [h r hr, hs, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 3*n^2 + N by positivity)]

variable {I : Type} [Fintype I] {f : Promise (Cube I)} {x : Cube I} {b : Bool}
    {a : I → ℝ} {p : Cube I → ℝ} {L : ℝ}

/-- The bound applies to any support presentation; in particular take `a` to be
    the actual loads and `L` to be the maximum over the nonzero monomials. -/
theorem Feasible.support_bound (h : Feasible (ordinary I) f x a p) (ha : ∀ i, 0 ≤ a i)
    (hx : f x = some b) (Q : Cube I → ℝ) (A : Finset (Finset I)) (w : Finset I → ℝ)
    (hp : ∀ y, Q y = ∑ s ∈ A, w s * Interpolate.χ s y) (hb : ∀ y, |Q y| ≤ 1)
    (hq : ∀ y t, f y = some t → 1/3 ≤ sgn t * Q y)
    (hL : 0 ≤ L) (price : ∀ s ∈ A, ∑ i ∈ s, √(a i) ≤ L) :
    ∑ y, p y ≤ 3 * π^2 / 4 * L^2 := by
  rw [show 3 * π^2 / 4 * L^2 = 3 * (π/2 * L)^2 by ring]
  apply remove_rounding (n := Fintype.card I) (N := Fintype.card (Cube I))
    (by positivity) (by positivity) (by positivity)
  intro r hr
  have hr' : 0 ≤ r := zero_le_one.trans hr
  obtain ⟨J,inst,z,D,opp,mass,hd,hc,costD⟩ := h.copies ha r hr
  let B := r * (π / 2 * L) + Fintype.card I
  have degreeBound (s) (hs : s ∈ A) : ∑ i ∈ s, D i ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ s, (r * (π / 2) * √(a i) + 1) := sum_le_sum fun i _ => costD i
      _ = r * (π / 2) * (∑ i ∈ s, √(a i)) + s.card := by
        rw [sum_add_distrib, ← mul_sum]; simp
      _ ≤ B := by
        unfold B
        rw [← mul_assoc r]
        exact add_le_add (mul_le_mul_of_nonneg_left (price s hs) (by positivity))
          (Nat.cast_le.mpr (card_le_univ s))
  have drop (j : J) : 2/3 ≤ sgn b * Q x - sgn b * Q (z j) := by
    obtain ⟨t,u,ht,hu,ne⟩ := opp j
    have eq := Option.some.inj (ht.symm.trans hx)
    subst t
    have neg : sgn u = -sgn b := by
      cases u <;> cases b <;> first | exact (ne rfl).elim | norm_num [sgn]
    have lo := hq (z j) u hu
    rw [neg] at lo
    linarith [hq x b hx]
  have count := experiment x z D ⌊B⌋₊ (fun y => sgn b * Q y) A (fun s => sgn b * w s)
    (fun y => by rw [hp, mul_sum]; simp only [mul_assoc])
    (fun y => by rw [abs_mul, abs_sgn, one_mul]; exact hb y) drop hd hc degreeBound
  have le : (Fintype.card J : ℝ) ≤ 3 * (⌊B⌋₊ : ℝ)^2 := by exact_mod_cast count
  exact mass.trans (le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by unfold B; positivity)) 2) (by norm_num)))

/-- A maximizing monomial for the actual coordinate loads, with no capacity
    or nonemptiness assumptions on the collection of opposite inputs. -/
theorem support_max (hx : f x = some b) (nn : ∀ y, 0 ≤ p y)
    (legal : ∀ y, ¬ Opposite f x y → p y = 0)
    (Q : Cube I → ℝ) (A : Finset (Finset I)) (w : Finset I → ℝ)
    (hp : ∀ y, Q y = ∑ s ∈ A, w s * Interpolate.χ s y) (hb : ∀ y, |Q y| ≤ 1)
    (hq : ∀ y t, f y = some t → 1/3 ≤ sgn t * Q y) :
    let price := fun s : Finset I => ∑ i ∈ s, √(load (ordinary I) x p i)
    ∃ s ∈ A, (∀ t ∈ A, price t ≤ price s) ∧ ∑ y, p y ≤ 3 * π^2 / 4 * (price s)^2 := by
  intro price
  have ne : A.Nonempty := by
    by_contra! he
    have pos := hq x b hx
    rw [hp, he, sum_empty, mul_zero] at pos
    norm_num at pos
  obtain ⟨s,hs,best⟩ := exists_max_image A price ne
  have h : Feasible (ordinary I) f x (load (ordinary I) x p) p :=
    ⟨nn,legal,fun _ => le_rfl⟩
  refine ⟨s,hs,best,h.support_bound ?_ hx Q A w hp hb hq (sum_nonneg fun _ _ => Real.sqrt_nonneg _) best⟩
  intro i
  exact sum_nonneg fun y _ => mul_nonneg (nn y) (by unfold flag; split <;> simp)

/-- Real weights are charged with repetitions before restricting to the cube.
Reducing the exponents modulo two cannot increase any monomial's price. -/
theorem weighted_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : f x = some b)
    {P : (I → ℝ) → ℝ} (hc : Weighted.Cost w L P) (hL : 0 ≤ L)
    (hb : ∀ y : Cube I, |P (fun i => bit i y)| ≤ 1)
    (hq : ∀ y t, f y = some t → 1/3 ≤ sgn t * P (fun i => bit i y)) :
    cost (ordinary I) f x (fun i => w i ^ 2) ≤ 3 * π^2 / 4 * L^2 := by
  obtain ⟨p,feas,eq⟩ := (maximum (ordinary I) f x (fun i => sq_nonneg (w i))).1
  rw [← eq]
  obtain ⟨K,s,α,e,price,rfl⟩ := RoundingProfile.presentation hc
  let U (k : K) := univ.filter fun i => e k i % 2 = 1
  let coeff (t : Finset I) := ∑ k ∈ s, if U k = t then α k else 0
  refine feas.support_bound (fun i => sq_nonneg (w i)) hx _ (s.image U) coeff ?_ hb hq hL ?_
  · intro y
    have char (k : K) : (∏ i, bit i y ^ e k i) = Interpolate.χ (U k) y := by
      unfold Interpolate.χ U
      rw [prod_filter]
      apply prod_congr rfl
      intro i _
      conv_lhs => rw [← Nat.mod_add_div (e k i) 2, pow_add, pow_mul, show bit i y ^ 2 = 1 from sgn_sq _, one_pow, mul_one]
      split
      · rename_i he; rw [he,pow_one]
      · rename_i he; rw [show e k i % 2 = 0 by omega,pow_zero]
    simp only [RoundingProfile.value, char, coeff, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := s.image U)]
    apply sum_congr rfl
    intro k hk
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem U hk), mul_comm]
  · rintro _ ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    apply le_trans _ (price k hk)
    unfold U RoundingProfile.weight
    rw [sum_filter]
    apply sum_le_sum
    intro i _
    rw [Real.sqrt_sq (hw i)]
    split
    · rename_i hi
      exact le_mul_of_one_le_left (hw i) (by exact_mod_cast (show 1 ≤ e k i by omega))
    · exact mul_nonneg (Nat.cast_nonneg _) (hw i)

#check Feasible.support_bound
#print axioms Feasible.support_bound
#check support_max
#print axioms support_max
#check weighted_bound
#print axioms weighted_bound
end PartialComposition.FractionalPacking
