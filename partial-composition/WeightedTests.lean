module
public import WeightedDelay
public import WeightedScalar

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Delay
open Finset

variable {I Ω : Type} [Fintype I]

def price (r : I → ℕ) (v : I → ℝ) := ∑ i, (r i : ℝ) * (2*(v i)^2)

private theorem scaled_price (r : I → ℕ) (v : I → ℝ) (c : ℝ) :
    price r (fun i => c*v i) = 2*c^2 * ∑ i, (r i : ℝ) * (v i)^2 := by
  unfold price
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem orthogonal (t u p q : I → ℝ) (a : ℝ) (ha : a ≠ 0)
    (eq : ∑ i, (t i-u i)*(p i*q i) = 1) :
    dot (test false t (fun i => -a*p i)) (test true u (fun i => a⁻¹*q i)) = 0 := by
  simp only [dot, test, pack, Bool.false_eq_true, ite_false, ite_true, one_mul]
  have h (i : I) : -a*p i*(-u i*(a⁻¹*q i)) + t i*(-a*p i)*(a⁻¹*q i) =
      -((t i-u i)*(p i*q i)) := by field_simp; ring
  simp_rw [h]
  rw [sum_neg_distrib, eq, add_neg_cancel]

/-- A single linear isometry separates all tests, with the two window costs
scaled inversely. The delay charge is per scalar copy of the input variable. -/
theorem tests (r : I → ℕ) (t : Ω → I → ℝ) (g : Promise Ω) (U V : Ω → I → ℝ)
    {W : ℝ} (pos : 0 < W)
    (hu : ∀ x, g x = some false → ∑ i, (r i : ℝ) * (U x i)^2 ≤ W)
    (hv : ∀ y, g y = some true → ∑ i, (r i : ℝ) * (V y i)^2 ≤ W)
    (eq : ∀ x, g x = some false → ∀ y, g y = some true →
      ∑ i, (t x i-t y i)*(U x i*V y i) = 1) :
    ∃ A : Mirror I, (∀ u v, dot (A u) (A v) = dot u v) ∧
      ∀ x s, g x = some s → ∃ v : I → ℝ,
        A (test s (t x) v) = sgn s • test s (t x) v ∧
        price r v ≤ if s then 1/20 else 80*W^2 := by
  let a := Real.sqrt (40*W)
  have ha : 0 < a := by unfold a; positivity
  have sq : a^2 = 40*W := Real.sq_sqrt (by positivity)
  let neg (x : {x // g x = some false}) := test false (t x) (fun i => -a*U x i)
  let yes (y : {y // g y = some true}) := test true (t y) (fun i => a⁻¹*V y i)
  obtain ⟨A,iso,hn,hp⟩ := mirror neg yes (fun x y =>
    orthogonal _ _ _ _ a ha.ne' (eq x x.property y y.property))
  refine ⟨A,iso,?_⟩
  intro x s hx
  cases s
  · refine ⟨fun i => -a*U x i, ?_, ?_⟩
    · simpa only [neg, sgn, Bool.false_eq_true, ite_false, neg_one_smul] using hn ⟨x,hx⟩
    · rw [scaled_price, neg_sq, sq]
      exact (mul_le_mul_of_nonneg_left (hu x hx) (by positivity : 0 ≤ 2*(40*W))).trans_eq (by simp; ring)
  · refine ⟨fun i => a⁻¹*V x i, ?_, ?_⟩
    · simpa only [yes, sgn, ite_true, one_smul] using hp ⟨x,hx⟩
    · rw [scaled_price, inv_pow, sq]
      refine (mul_le_mul_of_nonneg_left (hv x hx) (by positivity : 0 ≤ 2*(40*W)⁻¹)).trans_eq ?_
      simp; field_simp; norm_num

/-- The zero-cost case uses one observation, hence degree zero. -/
theorem cutoff {W : ℝ} (nn : 0 ≤ W) : ∃ (B : ℝ) (T : ℕ),
    W ≤ B ∧ 0 < B ∧ 0 < T ∧ 25*B ≤ (T : ℝ) ∧ ((2*(T-1) : ℕ) : ℝ) ≤ 50*W := by
  by_cases h : W = 0
  · subst W; exact ⟨1/25,1,by norm_num⟩
  have pos : 0 < W := lt_of_le_of_ne nn (Ne.symm h)
  let T := ⌈25*W⌉₊
  have lo : 25*W ≤ (T:ℝ) := Nat.le_ceil _
  have hi : (T:ℝ) < 25*W+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 < T := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  refine ⟨W,T,le_rfl,pos,ht,lo,?_⟩
  rw [Nat.cast_mul, Nat.cast_sub ht, Nat.cast_ofNat, Nat.cast_one]
  linarith

#check tests
#print axioms tests
#check cutoff
#print axioms cutoff
end PartialComposition.Weighted.Delay
