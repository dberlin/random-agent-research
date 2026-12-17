module
public import DepthProofMoments

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {τ : ℝ} {L : Law Ω} {m j : ℕ}

theorem power_lip {x y e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : x ≤ y+e) (he' : 0 ≤ e) (n : ℕ) : x^n ≤ y^n+n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ)*e := by positivity
    linarith only [mul_le_mul_of_nonneg_right ih hx,mul_le_mul_of_nonneg_left he (pow_nonneg hy n),
      mul_le_of_le_one_right hn hx',mul_le_of_le_one_left he' (pow_le_one₀ (n := n) hy hy')]

theorem Good.prod_variance (g : Good L τ m j) (hτ : τ ≤ 1) (hn : Fintype.card ι = topWidth m) :
    ∑ u : ι → Ω, wt (fun _ => L.p) u * L.rareAt u ^ 2 ≤ ((1-L.mean)^Fintype.card ι)^2 + 16*τ := by
  have hp : 0 ≤ L.mean := sum_nonneg (fun w _ => mul_nonneg (L.nonneg w) (g.sparse.low _))
  have hu := g.mean.trans_le (spike_unit m j).2
  have hs : 0 ≤ L.second := sum_nonneg (fun w _ => mul_nonneg (L.nonneg w) (sq_nonneg _))
  have hle : L.second ≤ L.mean := sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (g.sparse.low _) (g.sparse.le hτ _) (by decide : 2 ≠ 0)) (L.nonneg w))
  rw [L.prod_square,hn,← pow_mul,mul_comm (topWidth m) 2,pow_mul]
  refine (power_lip L.prod_pos (by linarith) (sq_nonneg (1-L.mean))
    (pow_le_one₀ (by linarith) (by linarith)) (by nlinarith) hs (topWidth m)).trans ?_
  have ht : 0 ≤ τ := by
    by_contra! he
    have h := g.square; have hd := δpos m; nlinarith
  have hb := mul_le_mul_of_nonneg_left g.square (Nat.cast_nonneg (α := ℝ) (topWidth m))
  linarith only [hb,mul_le_mul_of_nonneg_right (width_outer m).1 ht]

theorem mean_deviation {α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hn : ∑ x, p x = 1) (X : α → ℝ) {μ ε : ℝ} (he : 0 < ε)
    (hm : ∑ x, p x * X x = μ) (hs : ∑ x, p x * X x ^ 2 ≤ μ^2+ε^2) :
    ∑ x, p x * |X x - 1/2| ≤ ε + |μ-1/2| := by
  have h (x : α) : 2*ε*(p x*|X x - 1/2|) ≤ p x * X x^2 - 2*μ*(p x*X x) +
      p x*(μ^2+ε^2+2*ε*|μ-1/2|) := by
    have hv := mul_le_mul_of_nonneg_left (abs_sub_le (X x) μ (1/2)) he.le
    have hw : 2*ε*|X x - 1/2| ≤ X x^2-2*μ*X x+(μ^2+ε^2+2*ε*|μ-1/2|) := by
      nlinarith only [hv,sq_nonneg (|X x-μ|-ε),sq_abs (X x-μ)]
    linarith only [mul_le_mul_of_nonneg_left hw (hp x)]
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hn,hm] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh,hs]) (by positivity : 0 < 2*ε)

def performance (t : ι → ℝ) (f T : TestFn ι) := ∑ z, prior t z * ind (f z = T z)

theorem performance_cap {t : ι → ℝ} (h : Small τ) (ht : Sparse τ t) (f T : TestFn ι) :
    performance t f T ≤ 1 := by
  refine le_trans ?_ (prior_norm t).le
  exact sum_le_sum (fun i _ => mul_le_of_le_one_right (ht.pos h.le _) (ind_le _))

theorem performance_pos {t : ι → ℝ} (h : Small τ) (ht : Sparse τ t) (f T : TestFn ι) :
    0 ≤ performance t f T := sum_nonneg (fun _ _ => mul_nonneg (ht.pos h.le _) (ind_pos _))

def score (L : Law Ω) (f : (ι → Ω) → TestFn ι) (T : TestFn ι) :=
  ∑ u, wt (fun _ => L.p) u * performance (fun i => L.bias (u i)) (f u) T

theorem root_bound {w r : ℕ} {side : Bool} (h : Small τ) (g : Good L τ m j)
    (hn : Fintype.card ι = topWidth m) (f : (ι → Ω) → TestFn ι)
    (hf : ∀ u, Thin w r 0 (!side) (f u)) {ε : ℝ} (he : 0 < ε) (hv : 16*τ ≤ ε^2)
    (hc : |(1-spike m j)^topWidth m-1/2| ≤ ε) (hr : r*τ ≤ ε) :
    score L f (hit side) ≤ 1/2 + 3*ε := by
  have bound (u : ι → Ω) : performance (fun i => L.bias (u i)) (f u) (hit side) ≤
      1/2 + |L.rareAt u - 1/2| + r*τ := by
    have hu := g.block u
    by_cases ht : ∀ i, L.bias (u i) ≤ τ
    · exact agree_hit (hf u) _ hu.low (hu.le h.le) τ h.lo.le ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    have hh := (hu.high i).resolve_left (not_le.mpr hi)
    have hz : L.rareAt u = 0 := by
      rw [Law.rareAt,rare_eq]; exact prod_eq_zero (mem_univ i) (by simp [hh])
    refine (performance_cap h hu _ _).trans ?_
    rw [hz]; norm_num; exact mul_nonneg (Nat.cast_nonneg _) h.lo.le
  have hnorm : ∑ u : ι → Ω, wt (fun _ => L.p) u = 1 := norm _ (fun _ => L.total)
  have hd := mean_deviation (wt (fun _ => L.p)) (pos _ (fun _ => L.nonneg)) hnorm
    L.rareAt he L.prod_mean ((g.prod_variance h.le hn).trans (add_le_add le_rfl hv))
  rw [hn,g.mean] at hd
  refine (sum_le_sum (s := univ) (fun u _ => mul_le_mul_of_nonneg_left (bound u)
    (pos (fun _ => L.p) (fun _ => L.nonneg) u))).trans ?_
  rw [show (∑ u : ι → Ω, wt (fun _ => L.p) u * (1/2 + |L.rareAt u - 1/2| + r*τ)) =
      1/2 + (∑ u : ι → Ω, wt (fun _ => L.p) u * |L.rareAt u - 1/2|) + r*τ by
    simp only [mul_add,sum_add_distrib,← sum_mul,hnorm,one_mul]]
  linarith

#print axioms root_bound
end Oracle.PH.Depth
end
