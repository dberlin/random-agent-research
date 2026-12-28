module

public import PowerOpt
public import TensorDelete
import Mathlib.Algebra.BigOperators.Field

/-! First-order variations on actual simultaneous minima. For the negative
shift, freeze zero entries; only finitely many positive entries must stay
positive. Each affected tuple then loses at most one shift. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s : ℝ} {ρ : I → ℝ} {a : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w : ∀ i, X i → ℝ}

/-- Scale a common positive demand back to one before comparison with
an optimum. The comparison basis need not be the optimizing one. -/
theorem Optimum.demand (opt : Optimum s ρ T a w) {d : ℝ} (hd : 0 < d)
    (b : ∀ i, Basis (X i) F (X i → F)) (u : ∀ i, X i → ℝ) (hu : 0 ≤ u)
    (hc : ∀ r e, coeff b (T r) e ≠ 0 → d ≤ ∑ i, u i (e i)) :
    pathEnergy s ρ w*d^s ≤ pathEnergy s ρ u := by
  let z := fun i j => u i j/d
  have cover : Simultaneous b T z := by
    refine ⟨fun i j => div_nonneg (hu i j) hd.le,fun r e he => ?_⟩
    unfold z
    rw [← Finset.sum_div,one_le_div hd]
    exact hc r e he
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hd s)]
  refine (opt.minimal _ _ cover).trans_eq ?_
  unfold pathEnergy z
  simp_rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Real.div_rpow (hu i j) hd.le,mul_div_assoc]

private theorem variation (opt : Optimum s ρ T a w) (hs : 1 < s)
    (g : ∀ i, X i → ℝ) (c : ℝ) (atZero : ∀ i j, w i j = 0 → 0 ≤ g i j)
    (demand : ∀ e : ∀ i, X i, c ≤ ∑ i, g i (e i)) :
    c * pathEnergy s ρ w ≤ ∑ i, ∑ j, ρ i*(w i j)^(s-1)*g i j := by
  have sp : 0 < s := by linarith
  let u := fun t i j => w i j + t*g i j
  have pos (x y : ℝ) (hx : 0 < x) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < x+t*y := by
    have p : Continuous (fun t : ℝ => x+t*y) := by fun_prop
    have lim : Tendsto (fun t : ℝ => x+t*y) (𝓝[>] 0) (𝓝 (x+0*y)) := p.continuousWithinAt
    exact lim.eventually (lt_mem_nhds (by simpa using hx : 0 < x+0*y))
  have nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ u t := by
    change ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, 0 ≤ u t i j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases (show 0 ≤ w i j from opt.cover.1 i j).eq_or_lt with eq | lt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg eq.le (mul_nonneg (show 0 < t from ht).le (atZero i j eq.symm))
    · exact (pos _ (g i j) lt).mono fun _ h => h.le
  have lin := (hasDerivAt_id' (0 : ℝ)).mul_const c
  have slope := (Real.hasDerivAt_rpow_const (x := 1+0*c) (p := s) (Or.inr hs.le)).comp 0
    (lin.const_add 1)
  have lhs := slope.const_mul (pathEnergy s ρ w)
  have rhs := segment_deriv hs ρ w (w+g) 1
  have eq : ∀ t, segment w (w+g) 1 t = u t := by
    intro t; funext i j; simp [segment,u]
  have lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w*(1+t*c)^s ≤ pathEnergy s ρ (u t) := by
    filter_upwards [nn,pos 1 c zero_lt_one,self_mem_nhdsWithin] with t ht hd ht0
    apply opt.demand hd a _ ht
    intro r e he
    unfold u
    rw [sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (opt.cover.2 r e he) (mul_le_mul_of_nonneg_left (demand e) (show 0 < t from ht0).le)
  have le := germ_le lhs rhs (by simp [Function.comp_apply,eq,u]) (by
    filter_upwards [lower] with t ht
    rw [eq]; exact ht)
  simp only [pathDrop,Pi.add_apply,sub_add_cancel_left,mul_neg,sum_neg_distrib,
    zero_mul,add_zero,Real.one_rpow,mul_one,one_mul,div_one,neg_neg] at le
  apply le_of_mul_le_mul_left _ sp
  linarith only [le]

/-- Every active axis, not just their average, has the full marginal
mass. The multiplier can depend on the axis. -/
theorem Optimum.axis_sum (opt : Optimum s ρ T a w) (hs : 1 < s) (i : I) :
    ∑ j, ρ i*(w i j)^(s-1) = pathEnergy s ρ w := by
  let up := fun k (_ : X k) => if k = i then (1 : ℝ) else 0
  let down := fun k (j : X k) => if k = i then (if w k j = 0 then (0 : ℝ) else -1) else 0
  have plus := variation opt hs up 1 (by intros; unfold up; split <;> norm_num)
    (by intro e; simp [up])
  have minus := variation opt hs down (-1) (by intro k j hj; simp [down,hj]) (by
    intro e
    rw [Fintype.sum_eq_single i (fun k hk => by simp [down,hk])]
    simp only [down,ite_true]; split <;> norm_num)
  have eq (k : I) (j : X k) : ρ k*(w k j)^(s-1)*down k j = -(ρ k*(w k j)^(s-1)*up k j) := by
    by_cases h : w k j = 0
    · simp [h,Real.zero_rpow (by linarith : s-1 ≠ 0)]
    · by_cases h' : k = i <;> simp [up,down,h,h']
  simp_rw [eq,sum_neg_distrib] at minus
  have val : (∑ k, ∑ j, ρ k*(w k j)^(s-1)*up k j) = ∑ j, ρ i*(w i j)^(s-1) := by
    rw [Fintype.sum_eq_single i (fun k hk => by simp [up,hk])]
    simp [up]
  rw [val] at plus minus
  linarith only [plus,minus]

/-- Choose an original coordinate by its old flag level before deleting
or reoptimizing. No positivity of the common optimum is needed. -/
theorem Optimum.small_level (opt : Optimum s ρ T a w) (hs : 1 < s) (hr : ∀ k, 0 ≤ ρ k)
    (i : I) [Nonempty (X i)] :
    ∃ (x : X i) (d : ℝ), CoordLevel (a i) (w i) x d ∧
      ρ i*d^(s-1) ≤ pathEnergy s ρ w/Fintype.card (X i) := by
  obtain ⟨x,d,hd,hle⟩ := exists_min_coordLevel (a i) (w := w i) (opt.cover.1 i)
  refine ⟨x,d,hd,(le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_⟩
  rw [← opt.axis_sum hs i]
  have le := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd.nonneg (hle j) (sub_nonneg.mpr hs.le)) (hr i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using le

#check Optimum.demand
#print axioms Optimum.demand
#check Optimum.axis_sum
#print axioms Optimum.axis_sum
#check Optimum.small_level
#print axioms Optimum.small_level
end SliceCore.TensorTransport.Power
