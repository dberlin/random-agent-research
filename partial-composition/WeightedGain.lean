module
public import WeightedLift
@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset Spectral
open scoped Classical

variable {l p : ℕ} {J : Fin l → Type} [∀ i, Fintype (J i)]
variable {f : Promise (Cube (Fin l))} {g : ∀ i, Promise (Cube (J i))}

private theorem reverse_test (w : Fin l → ℝ) (u v : Cube (Fin l) → ℝ) :
    edgeSum w u v = edgeSum w v u := by
  unfold edgeSum; rw [sum_comm]; apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro s _; rw [mul_comm (u s)]
  congr 1; unfold adjacency; apply sum_congr rfl; intro i _
  have eq : (∀ j, j ≠ i → s j = t j) ↔ ∀ j, j ≠ i → t j = s j :=
    ⟨fun h j n => (h j n).symm, fun h j n => (h j n).symm⟩
  by_cases a : ∀ j, j ≠ i → s j = t j
  · rw [ite_eq_left a, ite_eq_left (eq.mp a)]
  · rw [ite_eq_right a, ite_eq_right (mt eq.mpr a)]

private theorem unit_test (pos : ∀ i, 0 < bdeg (g i)) (b : Bool)
    (u v : Cube (Fin l) → ℝ) (su : Supported f b u) (sv : Supported f (!b) v)
    (hu : ∑ s, u s ^ 2 = 1) (hv : ∑ s, v s ^ 2 = 1) :
    edgeSum (fun i => (bdeg (g i) : ℝ)) u v ≤
      192 * 3^12 * (degree (blocks J) (composition f g) : ℝ) := by
  have norm (x : Cube (Fin l) → ℝ) (h : ∑ s, x s ^ 2 = 1) (F : Fintype (Cube (Fin l))) :
      ∑ s ∈ @univ _ F, x s ^ 2 = 1 := by
    refine Eq.trans (sum_congr ?_ (fun _ _ => rfl)) h
    ext; simp
  cases b
  · exact (le_abs_self _).trans (weighted_adjacency f g pos u v su sv (norm u hu _) (norm v hv _))
  · rw [reverse_test]
    exact (le_abs_self _).trans (weighted_adjacency f g pos v u sv su (norm v hv _) (norm u hu _))

private theorem normalize (x : Finset (Fin l) → ℝ) (n : ℕ) (m : 0 < layerMass n x)
    (b : Bool) (h : ∀ s, (sites s).card = n → f s = some b) :
    let u := fun s => |onLayer n x s| / Real.sqrt (layerMass n x)
    Supported f b u ∧ ∑ s, u s ^ 2 = 1 := by
  constructor
  · intro s hs; simp [onLayer, show (sites s).card ≠ n from fun e => hs (h s e)]
  · simp only [div_pow, sq_abs, ← sum_div, sum_sq_onLayer, Real.sq_sqrt m.le, div_self m.ne']

/-- Test the output against itself. Taking absolute values before normalization
also permits componentwise lower estimates for the individual block costs. -/
theorem gain_le {K : ℝ} (hK : 0 ≤ K) (w : Fin l → ℝ) (pos : ∀ i, 0 < w i)
    (cost : ∀ i, w i ≤ K * bdeg (g i)) (hp : 0 < p) (b : Bool)
    (lo : ∀ s, (sites s).card = p-1 → f s = some b)
    (hi : ∀ s, (sites s).card = p → f s = some (!b))
    (x : Finset (Fin l) → ℝ) (hx : 0 < layerMass (p-1) x) :
    gain w p x ≤ K * (192 * 3^12 * (degree (blocks J) (composition f g) : ℝ)) := by
  let y := upIncidence w x
  have gy : 0 ≤ layerMass p y := sum_nonneg fun _ _ => sq_nonneg _
  rcases gy.eq_or_lt with hy | hy
  · change Real.sqrt (layerMass p y / _) ≤ _
    rw [← hy, zero_div, Real.sqrt_zero]; positivity
  have gp (i) : 0 < bdeg (g i) := by
    by_contra! h; have a := cost i; rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at a
    exact (pos i).not_ge a
  let X := Real.sqrt (layerMass (p-1) x)
  let Y := Real.sqrt (layerMass p y)
  have px : 0 < X := Real.sqrt_pos.mpr hx
  have py : 0 < Y := Real.sqrt_pos.mpr hy
  let u := onLayer (p-1) x
  let v := onLayer p y
  let U := fun s => |u s| / X
  let V := fun s => |v s| / Y
  obtain ⟨su,hu⟩ := normalize x _ hx b lo
  obtain ⟨sv,hv⟩ := normalize y _ hy (!b) hi
  have bd := unit_test gp b U V su sv hu hv
  have e : edgeSum w u v = Y^2 := by
    rw [show Y^2 = layerMass p y from Real.sq_sqrt hy.le]
    unfold u v; rw [edgeSum_onLayer w hp]; simp only [layerMass, y, sq]
  let c := fun i => (bdeg (g i) : ℝ)
  have bound : edgeSum w u v ≤ X * Y * K * edgeSum c U V := by
    unfold edgeSum; rw [mul_sum]; apply sum_le_sum; intro s _
    rw [mul_sum]; apply sum_le_sum; intro t _
    have a : 0 ≤ adjacency w s t := by
      unfold adjacency; apply sum_nonneg; intro i _; split
      · exact (pos i).le
      · exact le_rfl
    have q : adjacency w s t ≤ K * adjacency c s t := by
      unfold adjacency; rw [mul_sum]; apply sum_le_sum; intro i _
      split <;> first | exact cost i | simp
    calc
      _ ≤ |u s| * |v t| * (K * adjacency c s t) := by
        apply mul_le_mul _ q a (by positivity)
        rw [← abs_mul]; exact le_abs_self _
      _ = _ := by unfold U V; field_simp
  rw [e] at bound
  change Real.sqrt (layerMass p y / layerMass (p-1) x) ≤ _
  rw [Real.sqrt_div gy]
  change Y / X ≤ _
  apply (div_le_iff₀ px).mpr
  apply le_of_mul_le_mul_right _ py
  exact (show Y * Y = Y^2 from (sq _).symm).trans_le (bound.trans
    ((mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ X * Y * K)).trans_eq (by ring)))

#check gain_le
#print axioms gain_le
end PartialComposition.Weighted
