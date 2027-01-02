module

public import ChartEarlySignedBank
public import ChartEarlySharpRank

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Raised
open ChartGaussian ChartGaussian.Moments ChartGaussian.TestData ChartGaussian.Inversion
open ChartMiddle ChartMiddle.Cost Finset
open ChartMiddle.Regular (At Shape add scale)
open ChartEarly.Sharp (knot rank rank_at knot_rank openGrid pair_knot pair_zero)

variable {j : ℕ} {p : Pattern} {u : ℝ} {F : Base} {v : Fin 41 → ℕ} {Z : Pattern → Box}

/-- The rank-one nodes share the same radial integral, leaving just the
multiplicity factorials. The first node retains the actual regular law. -/
def terminal (p : Pattern) : Box := scale ((p.map Nat.factorial).prod:ℕ) rank

def nodeBox (Z : Pattern → Box) (p : Pattern) (j : ℕ) :=
  if j = 0 then Z p else if j ≤ 19 then bank j 41 p else terminal p

def knotQ (j : ℕ) : ℚ := if j ≤ 16 then (j:ℚ)/32 else ((j:ℚ)-8)/16

def primitive (r s x y z : ℚ) :=
  (z^4*((s-1)*x+(1-r)*y)/24 + z^5*(x-y)/30)/(s-r)

def weightQ (j : ℕ) (x y : ℚ) :=
  let r := knotQ j
  let s := knotQ (j+1)
  primitive r s x y (1-r) - primitive r s x y (1-s)

def line (Y : ℕ → Box) (j : ℕ) :=
  add (scale (weightQ j 1 0) (Y j)) (scale (weightQ j 0 1) (Y (j+1)))

def partialSum (Y : ℕ → Box) : ℕ → Box
  | 0 => Regular.zero
  | t+1 => add (partialSum Y t) (line Y t)

def mixed (Z : Pattern → Box) (p : Pattern) := partialSum (nodeBox Z p) 24

private lemma weight_nonneg (hj : j < 24) : 0 ≤ weightQ j 1 0 ∧ 0 ≤ weightQ j 0 1 := by
  interval_cases j <;> decide +kernel

private lemma line_at {X Y : Box} {x y : ℝ} (hj : j < 24) (hx : At X x) (hy : At Y y) :
    At (add (scale (weightQ j 1 0) X) (scale (weightQ j 0 1) Y))
       (Direct.segment (Direct.node j) (Direct.node (j+1)) x y) := by
  have he (k : ℕ) : (knotQ k:ℝ) = Direct.node k := by unfold knotQ Direct.node; split <;> push_cast <;> rfl
  have hw := (hx.scale (Rat.cast_nonneg.mpr (weight_nonneg hj).1)).add
    (hy.scale (Rat.cast_nonneg.mpr (weight_nonneg hj).2))
  convert hw using 1
  unfold weightQ primitive Direct.segment Direct.primitive
  push_cast
  rw [he,he]
  ring

private lemma sum_at {X : ℕ → Box} {x : ℕ → ℝ} (h : ∀ k ≤ 24, At (X k) (x k))
    (j : ℕ) (hj : j ≤ 24) : At (partialSum X j)
      (∑ k ∈ Finset.range j, Direct.segment (Direct.node k) (Direct.node (k+1)) (x k) (x (k+1))) := by
  induction j with
  | zero => rw [sum_range_zero]; exact Regular.at_zero
  | succ j ih =>
    rw [sum_range_succ]
    exact (ih (by omega)).add (line_at hj (h j (by omega)) (h _ hj))

private lemma factorials {n : ℕ} {w : Fin n → ℕ}
    (hp : (List.ofFn w).Perm (p ++ List.replicate (n-p.length) 0)) :
    (∏ i, ((w i).factorial:ℝ)) = ((p.map Nat.factorial).prod:ℕ) := by
  have ht := (hp.map Nat.factorial).prod_eq
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,List.map_append,List.prod_append,
    List.map_replicate,Nat.factorial_zero,List.prod_replicate,one_pow,mul_one] at ht
  exact_mod_cast ht

private lemma terminal_at (hd : p.sum = 8) (hs : Shape v p)
    (hp : (List.ofFn v).Perm (p ++ List.replicate (41-p.length) 0)) :
    At (terminal p) (Moments.positive F 0 (2401/16400) v) := by
  have hx := rank_at.scale (a := ((p.map Nat.factorial).prod:ℕ)) (by positivity)
  rw [Moments.positive,ite_eq_left rfl,Coupled.sum_eq hs,hd,factorials hp]
  unfold terminal
  convert hx using 1
  simp only [Rat.cast_natCast]
  change Dirichlet.radial 49 (2401/16400)*_ / ((48:ℕ).factorial:ℝ) = _
  ring

def AtZero (u : ℝ) (Z : Pattern → Box) (den : Box) (F : Base) :=
  At den (F (1-off 41 u) (off 41 u) 41 false) ∧
  ∀ (v : Fin 41 → ℕ) (p : Pattern), Shape v p → p.SortedGE → p.sum = 8 →
    At (Z p) (Moments.positive F (1-off 41 u) (off 41 u) v)

variable {den : Box}

theorem mixed_at (h0 : AtZero u Z den F)
    (ht : ∀ j, 1 ≤ j → j ≤ 19 → ∀ (v : Fin 41 → ℕ) (p : Pattern),
      Shape v p → p.SortedGE → p.sum = 8 → At (bank j 41 p) (Moments.positive F (knot j).1 (knot j).2 v))
    (hs : p.SortedGE) (hp : ∀ i ∈ p, 0 < i) (hd : p.sum = 8)
    (he : (List.ofFn v).Perm (p ++ List.replicate (41-p.length) 0)) :
    At (mixed Z p) (Moments.Grid.mixedValue (openGrid u) F v) := by
  have hv := Regular.shape_of_perm hp he
  refine sum_at (X := nodeBox Z p) (x := fun j =>
    Moments.positive F ((openGrid u).m j) ((openGrid u).a j) v) ?_ 24 le_rfl
  intro j hj
  unfold nodeBox
  split
  · next h =>
    subst j
    obtain ⟨hm,ha⟩ := Prod.mk.inj (pair_zero u)
    rw [hm,ha]
    exact h0.2 v p hv hs hd
  · next h =>
    obtain ⟨hm,ha⟩ := Prod.mk.inj (pair_knot u (show 1 ≤ j by omega) hj)
    rw [hm,ha]
    split
    · next hu => exact ht j (by omega) hu v p hv hs hd
    · next hu =>
      rw [knot_rank (by omega) hj]
      simp only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat]
      exact terminal_at hd hv he

end SphericalCovering.ChartEarly.Signed.Raised
