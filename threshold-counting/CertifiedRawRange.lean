module

public import CertifiedAutoRange

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Finset ProductPanel Automatic

private lemma scaled (q : ℚ) {D : ℕ} (h : q.den ∣ D) :
    magnitude D q = q.num.natAbs * (D / q.den) := by
  have eq : (D : ℚ)*q = ((q.num * ((D/q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div h (by positivity)]
    calc (D : ℚ)*q = D * ((q.num : ℚ) / q.den) := by rw [Rat.num_div_den]
      _ = _ := by ring
  rw [magnitude,eq,Rat.num_intCast,Int.natAbs_mul,Int.natAbs_natCast]

private lemma factor {n t D : ℕ} (hn : 0 < n) (a : n ∣ t) (b : t ∣ D) :
    D / n = t / n * (D / t) := by
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [Nat.mul_div_cancel' (a.trans b),← mul_assoc,Nat.mul_div_cancel' a,Nat.mul_div_cancel' b]

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ}
    [DecidableEq I] [∀ i, Fintype (A i)]

/-- Scaling a table to its own denominator, maximizing, then scaling to
D is exact, including the nullary table and an empty set of settings. -/
theorem local_exact (t : RationalTable A d) {D : ℕ} (h : t.den ∣ D) :
    localMax t D = t.fraction.cap * (D/t.den) := by
  let v (r : ∀ i : t.scope, A i) := (t.scaled r).natAbs
  have id (r : ∀ i : t.scope, A i) : magnitude D (t.entry r) = v r * (D/t.den) := by
    have a : (t.entry r).den ∣ t.den := dvd_prod_of_mem (fun s => (t.entry s).den) (mem_univ r)
    rw [scaled _ (a.trans h),factor (Rat.den_pos _) a h,← mul_assoc]
    simp only [v,RationalTable.scaled,Int.natAbs_mul,Int.natAbs_natCast]
  change (univ.sup fun r => magnitude D (t.entry r)) = univ.sup v * (D/t.den)
  by_cases ne : (univ : Finset (∀ i : t.scope, A i)).Nonempty
  · apply le_antisymm
    · refine Finset.sup_le fun r hr => ?_
      rw [id]
      exact Nat.mul_le_mul_right _ (le_sup (f:=v) hr)
    obtain ⟨r,hr,e⟩ := exists_mem_eq_sup _ ne v
    rw [e,← id]
    exact le_sup (f:=fun s => magnitude D (t.entry s)) hr
  simp [not_nonempty_iff_eq_empty.mp ne]

variable [∀ i, Fintype (J i)] (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)

/-- The threshold and every literal table row are cleared by the
positive canonical product; this is not a promise on the input. -/
theorem clears : Clears (frac f a) (commonDen (frac f a)) := by
  refine ⟨commonDen_pos _,?_⟩
  intro i j x
  have h := commonDen_dvd (frac f a) i j
  cases j with
  | none =>
    have eq : (frac f a i none).value x = -(a i) := by
      simp only [frac,withThreshold,LocalFraction.value,Int.cast_neg,neg_div,Rat.num_div_den]
    rw [eq,Rat.neg_den]
    exact h
  | some j =>
    change ((f i j).fraction.value x).den ∣ _
    rw [RationalTable.fraction_value]
    exact dvd_trans (show ((f i j).value x).den ∣ (f i j).den from
      dvd_prod_of_mem (fun s => ((f i j).entry s).den) (mem_univ (fun s : (f i j).scope => x s))) h

theorem exact_range : ranges f a (commonDen (frac f a)) = scoreBound (frac f a) := by
  funext i
  refine sum_congr rfl ?_
  intro j _
  have h := commonDen_dvd (frac f a) i j
  cases j with
  | none =>
    change magnitude (commonDen (frac f a) i) (-(a i)) =
      (a i).num.natAbs * (commonDen (frac f a) i / (a i).den)
    rw [scaled _ (by rw [Rat.neg_den]; exact h)]
    simp
  | some j => exact local_exact (f i j) h

end ThresholdCounting.Certified.Raw
