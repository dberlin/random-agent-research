module
public import WeightedEdge
public import WeightedOrder
public import WeightedUnit
public import WeightedSlope
@[expose] public section
namespace PartialComposition.Spectral
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r : ι → ℕ} {D : ℕ}
variable {p : Blocks J → ℝ} {f : Promise (Cube ι)}

theorem form_bound (P : Waves g r) (h : Approx (blocks J) (composition f g) D p (1/3))
    (u v : Cube ι → ℝ) (hu : ∑ s, u s ^ 2 = 1) (hv : ∑ s, v s ^ 2 = 1) :
    form P p (fun i => (P i).rate) u v ≤ 4 * (D : ℝ) := by
  have a := weighted_slope (matrixCoeff_order P p u v h.1) (matrixCoeff_order_inv P p u v h.1)
    (matrixCoeff_unit P p u v h.2.1 hu hv) (matrixCoeff_deriv P p u v)
  rw [Complex.norm_real, Real.norm_eq_abs] at a
  exact (le_abs_self _).trans a

/-- The legal negative-by-positive submatrix, tested on arbitrary real vectors. -/
def edgeSum (w : ι → ℝ) (u v : Cube ι → ℝ) :=
  ∑ s, ∑ t, u s * v t * adjacency w s t

private theorem comparison (P : Waves g r) (h : Approx (blocks J) (composition f g) D p (1/3))
    (w : ι → ℝ) (pos : ∀ i, 0 ≤ w i) (rate : ∀ i, w i ≤ 32 * (P i).rate)
    (u v : Cube ι → ℝ) (a : Supported f false u) (b : Supported f true v) :
    |edgeSum w u v| ≤ 48 * form P p (fun i => (P i).rate) (fun s => |u s|) (fun t => |v t|) := by
  unfold edgeSum form
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro s _
  rw [mul_sum]; apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro t _
  by_cases l : f s = some false
  · by_cases q : f t = some true
    · have left := average_margin P p h s false l
      have right := average_margin P p h t true q
      simp only [sgn, Bool.false_eq_true, ite_true, ite_false, neg_one_mul, one_mul] at left right
      have m : 0 ≤ adjacency w s t := sum_nonneg fun i _ => ite_nonneg (pos i) le_rfl
      have n : adjacency w s t ≤ 32 * adjacency (fun i => (P i).rate) s t := by
        unfold adjacency; rw [mul_sum]; apply sum_le_sum; intro i _
        split <;> first | exact rate i | simp
      have t₀ : 0 ≤ adjacency (fun i => (P i).rate) s t := by linarith
      rw [abs_mul, abs_mul, abs_of_nonneg m]
      calc
        _ ≤ |u s| * |v t| * (48 * (adjacency (fun i => (P i).rate) s t *
            (average P p t - average P p s))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (show 2/3 ≤ average P p t - average P p s by linarith) t₀]
        _ = _ := by ring
    · simp [b t q]
  · simp [a s l]

/-- Weighted adjacency lower bound for an arbitrary outer promise. The weights
are the actual bounded approximate degrees, not truncation levels or rates. -/
theorem weighted_adjacency (f : Promise (Cube ι)) (g : (i : ι) → Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) (u v : Cube ι → ℝ)
    (a : Supported f false u) (b : Supported f true v)
    (hu : ∑ s, u s ^ 2 = 1) (hv : ∑ s, v s ^ 2 = 1) :
    |edgeSum (fun i => (bdeg (g i) : ℝ)) u v| ≤
      192 * 3^12 * (degree (blocks J) (composition f g) : ℝ) := by
  let n := fun i => (bdeg (g i) - 1) / 3^12 + 1
  have t (i) : 0 < n i := Nat.succ_pos _
  have k (i) : 3^12 * (n i - 1) < bdeg (g i) := by
    have := pos i; unfold n; norm_num; omega
  let P : Waves g n := fun i => Classical.choice (pair (ordinary _) (g i) (t i) (k i))
  let w := fun i => (bdeg (g i) : ℝ) / 3^12
  have rates (i) : w i ≤ 32 * (P i).rate := by
    have e : bdeg (g i) ≤ n i * 3^12 := by unfold n; norm_num; omega
    have j : (bdeg (g i) : ℝ) ≤ (n i : ℝ) * 3^12 := by exact_mod_cast e
    unfold w; linarith [(P i).bound, Nat.cast_nonneg (α := ℝ) (n i)]
  obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
  have c := comparison P h w (fun i => by unfold w; positivity) rates u v a b
  have d := form_bound P h (fun s => |u s|) (fun t => |v t|)
    (by simpa only [sq_abs] using hu) (by simpa only [sq_abs] using hv)
  have eq : edgeSum (fun i => (bdeg (g i) : ℝ)) u v = 3^12 * edgeSum w u v := by
    unfold edgeSum; rw [mul_sum]; apply sum_congr rfl; intro s _
    rw [mul_sum]; apply sum_congr rfl; intro t _
    rw [mul_left_comm (3^12 : ℝ)]; congr 1
    unfold adjacency; rw [mul_sum]; apply sum_congr rfl; intro i _
    split <;> simp [w]; ring
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3^12)]
  linarith

#check form_bound
#print axioms form_bound
#check weighted_adjacency
#print axioms weighted_adjacency
end
end PartialComposition.Spectral
