module
public import LowerComposition
@[expose] public section
namespace PartialComposition.Weighted
open Finset Spectral Round
open scoped Classical
noncomputable section
variable {I Ω : Type} {D : ℕ}

private theorem constant_of_zero {x : I → Ω → ℝ} {p : Ω → ℝ} (h : Deg x D p)
    (z : D = 0) : ∃ c, ∀ y, p y = c := by
  apply h.by_var (fun d f => d = 0 → ∃ c, ∀ y, f y = c) _ _ _ _ z
  · exact fun c _ => ⟨c, fun _ => rfl⟩
  · intro d f g hf hg e
    obtain ⟨a,ha⟩ := hf e
    obtain ⟨b,hb⟩ := hg e
    exact ⟨a+b, fun y => congrArg₂ (· + ·) (ha y) (hb y)⟩
  · intro d f _ i e; omega
  · intro a b f h l e; exact h (by omega)

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))}

private theorem law_total {r : ℕ} (P : System g r) (s : Cube ι) :
    (∑ x : Blocks J, ∏ i, (P i).selected (s i) (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i y => (P i).selected (s i) y)]
  exact prod_eq_one fun i _ => (P i).selected_total _

/-- Truncation at `D+1` leaves just a constant, common to all sign vectors. -/
theorem avg_close (P : System g (32768*D+1)) (p : Blocks J → ℝ)
    (d : Deg (blocks J).coord D p) (h : ∀ x, |p x| ≤ 1) (s t : Cube ι) :
    |avg P p s - avg P p t| ≤ 1/16 := by
  by_cases z : D = 0
  · obtain ⟨c,hc⟩ := constant_of_zero d z
    simp only [avg, hc, ← mul_sum, law_total, sub_self, abs_zero]
    norm_num
  obtain ⟨Q,dQ,e⟩ := Spectral.extract P p d h (Nat.succ_pos D) (by omega)
  obtain ⟨c,hc⟩ := constant_of_zero dQ (Nat.div_eq_of_lt (Nat.lt_succ_self D))
  have a := abs_le.mp (e s)
  have b := abs_le.mp (e t)
  rw [hc] at a b
  rw [abs_le]; constructor <;> linarith

/-- Average over one fixed legal law, independently of the surviving input
and of the sign vector witnessing its margin. -/
theorem eraseHeavy (B : Bits I Ω) (g : (i : ι) → Promise (Cube (J i)))
    (p : Blocks J × Ω → ℝ) (hg : ∀ i, 3^12*32768*D < bdeg (g i))
    (hx : ∀ y, Deg (blocks J).coord D (fun x => p (x,y)))
    (hy : ∀ x, Deg B.coord D (fun y => p (x,y))) (hp : ∀ z, |p z| ≤ 1) :
    ∃ q, Deg B.coord D q ∧ (∀ y, |q y| ≤ 1) ∧
      ∀ y b, (∃ s, ∀ x, complete g x s → 1/3 ≤ sgn b * p (x,y)) → 1/4 ≤ sgn b * q y := by
  let P : System g (32768*D+1) := fun i => Classical.choice
    (Spectral.pair (ordinary _) (g i) (Nat.succ_pos (32768*D)) (by
      rw [Nat.add_sub_cancel, ← Nat.mul_assoc]; exact hg i))
  let t : Cube ι := fun _ => false
  let W := fun (s : Cube ι) (x : Blocks J) => ∏ i, (P i).selected (s i) (x i)
  have nonneg (s x) : 0 ≤ W s x := by
    apply prod_nonneg; intro i _; unfold Pair.selected; split <;> exact sq_nonneg _
  have total (s) : ∑ x, W s x = 1 := law_total P s
  let q := fun y => avg P (fun x => p (x,y)) t
  refine ⟨q, ?_, ?_, ?_⟩
  · apply Deg.sum univ (fun x y => p (x,y) * W t x)
    intro x _; simpa only [mul_comm (W t x)] using (hy x).smul (W t x)
  · intro y; apply (abs_sum_le_sum_abs ..).trans; rw [← total t]
    apply sum_le_sum; intro x _; rw [abs_mul, abs_of_nonneg (nonneg t x)]
    exact mul_le_of_le_one_left (nonneg t x) (hp _)
  · rintro y b ⟨s,hs⟩
    have margin : 1/3 ≤ sgn b * avg P (fun x => p (x,y)) s := by
      unfold avg; rw [mul_sum]
      calc
        _ = ∑ x, (1/3) * W s x := by rw [← mul_sum, total, mul_one]
        _ ≤ _ := by
          apply sum_le_sum; intro x _; rw [← mul_assoc]
          by_cases e : complete g x s
          · exact mul_le_mul_of_nonneg_right (hs x e) (nonneg s x)
          unfold complete at e; push Not at e; obtain ⟨i,l⟩ := e
          have k : W s x = 0 := prod_eq_zero (mem_univ i) ((P i).selected_support _ _ l)
          change _ ≤ _ * W s x; rw [k, mul_zero, mul_zero]
    have diff : |sgn b * (avg P (fun x => p (x,y)) s - q y)| ≤ 1/16 := by
      rw [abs_mul, abs_sgn, one_mul]
      exact avg_close P _ (hx y) (fun x => hp (x,y)) s t
    rw [mul_sub] at diff
    linarith [(abs_le.mp diff).2]

/-- A single cubic restores the original margin on every witnessed label. -/
theorem eraseHeavyDegree [Fintype I] [Fintype Ω] (B : Bits I Ω)
    (g : (i : ι) → Promise (Cube (J i))) (p : Blocks J × Ω → ℝ)
    (hg : ∀ i, 3^12*32768*D < bdeg (g i))
    (hx : ∀ y, Deg (blocks J).coord D (fun x => p (x,y)))
    (hy : ∀ x, Deg B.coord D (fun y => p (x,y))) (hp : ∀ z, |p z| ≤ 1)
    (f : Promise Ω) (hf : ∀ y b, f y = some b → ∃ s, ∀ x, complete g x s →
      1/3 ≤ sgn b * p (x,y)) : degree B f ≤ 3*D := by
  obtain ⟨q,d,h,m⟩ := eraseHeavy B g p hg hx hy hp
  apply minimum (p := fun y => cubic (q y))
  refine ⟨(iter_deg d 1).mono (by rw [pow_one]), fun y => preserves (h y) 1, ?_⟩
  intro y b e
  have l := m y b (hf y b e)
  have u := abs_le.mp (h y)
  cases b <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul] at l ⊢
  · rw [← show cubic (-q y) = -cubic (q y) from odd 1 _]
    exact amplify_quarter l (by linarith)
  · exact amplify_quarter l u.2

#check avg_close
#print axioms avg_close
#check eraseHeavy
#print axioms eraseHeavy
#check eraseHeavyDegree
#print axioms eraseHeavyDegree
end
end PartialComposition.Weighted
