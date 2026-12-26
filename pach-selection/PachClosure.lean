module

public import PachDisk
public import PachVertical
public import PachIteration

@[expose] public section

namespace PachSelection

open Polynomial Filter Topology
noncomputable section

variable {σ : Type} {d : ℕ}

/-- Complex evaluation of a real polynomial, retaining the real coefficient ring. -/
def complexAt (x : σ → ℂ) := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) x

def UpperStable (p : MvPolynomial σ ℝ) : Prop :=
  ∀ x : σ → ℂ, (∀ i, 0 < (x i).im) → complexAt x p ≠ 0

private def onLine (x y : σ → ℂ) : MvPolynomial σ ℝ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℝ ℂ)) (fun i => C (x i) + X * C (y i - x i))

private def segmentAt (x y : σ → ℂ) (z : ℂ) (i : σ) := x i + z * (y i - x i)

private theorem onLine_apply (x y : σ → ℂ) (z : ℂ) :
    (evalRingHom z).comp (onLine x y) = complexAt (segmentAt x y z) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [onLine, complexAt]
  · intro i; simp [onLine, complexAt, segmentAt]

private theorem segment_radius [Finite σ] (x y : σ → ℂ) (hx : ∀ i, 0 < (x i).im) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → ∀ i, 0 < (segmentAt x y z i).im := by
  have he : ∀ᶠ z : ℂ in 𝓝 0, ∀ i, 0 < (segmentAt x y z i).im := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun z => (segmentAt x y z i).im) := by unfold segmentAt; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [segmentAt] using hx i))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r, hr, fun z hz => h (by simpa using hz)⟩

private theorem eval_const_bound (P : Polynomial ℂ[X]) :
    ∃ N : ℕ, ∀ s : ℂ, (P.eval (C s)).natDegree ≤ N := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    exact ⟨max m n, fun s => by rw [eval_add]; exact natDegree_add_le_of_le (hm s) (hn s)⟩
  | monomial n a =>
    refine ⟨a.natDegree, fun s => ?_⟩
    rw [eval_monomial, ← map_pow]
    exact natDegree_mul_C_le _ _

private def diskDiff (P : Polynomial ℂ[X]) (t : ℝ) : ℂ[X] :=
  C ((t * Complex.I : ℂ)⁻¹) *
    (C (1 + (t : ℂ)^2) * P.eval (C (2 * t * Complex.I)) - P.eval (C (t * Complex.I)))

private theorem diskDiff_eval (P : Polynomial ℂ[X]) (t : ℝ) (z : ℂ) :
    (diskDiff P t).eval z = verticalDiff (P.map (evalRingHom z)) t := by
  have he (s : ℂ) : (P.eval (C s)).eval z = (P.map (evalRingHom z)).eval s := by
    rw [eval_map]
    simpa only [coe_evalRingHom, eval_C] using
      (eval₂_at_apply (p := P) (evalRingHom z) (C s)).symm
  simp only [diskDiff, verticalDiff, eval_mul, eval_sub, eval_C, he, div_eq_mul_inv]
  rw [mul_comm]

/-- A zero of the first coefficient at an interior point forces that coefficient
on every complex line through the point to vanish. A degree bound replaces Hurwitz. -/
theorem stable_coeff_one_or_zero [Finite σ] (P : Polynomial (MvPolynomial σ ℝ))
    (hp : ∀ x : σ → ℂ, (∀ i, 0 < (x i).im) → ∀ s : ℂ, 0 < s.im →
      (P.map (complexAt x)).eval s ≠ 0) : UpperStable (P.coeff 1) ∨ P.coeff 1 = 0 := by
  classical
  by_cases h : UpperStable (P.coeff 1)
  · exact Or.inl h
  right
  unfold UpperStable at h
  push Not at h
  obtain ⟨x, hx, hzero⟩ := h
  have hall (y : σ → ℂ) : complexAt y (P.coeff 1) = 0 := by
    let Q := P.map (onLine x y)
    have he (t : ℝ) (z : ℂ) : (diskDiff Q t).eval z =
        verticalDiff (P.map (complexAt (segmentAt x y z))) t := by
      unfold Q
      rw [diskDiff_eval, Polynomial.map_map, onLine_apply]
    obtain ⟨r, hr, hseg⟩ := segment_radius x y hx
    obtain ⟨N, hN⟩ := eval_const_bound Q
    apply disk_limit (diskDiff Q) hr (N := N)
    · intro t ht z hz
      rw [he]
      exact verticalDiff_ne_zero _ (hp _ (hseg z hz)) ht
    · intro t
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · exact (natDegree_C_mul_le _ _).trans (hN _)
      · exact hN _
    · have hx0 : segmentAt x y 0 = x := by ext; simp [segmentAt]
      simp_rw [he, hx0]
      simpa only [coeff_map, hzero] using tendsto_verticalDiff (P.map (complexAt x))
    · have hy : segmentAt x y 1 = y := by ext; simp [segmentAt]
      simp_rw [he, hy]
      simpa only [coeff_map] using tendsto_verticalDiff (P.map (complexAt y))
  apply MvPolynomial.funext
  intro y
  apply (algebraMap ℝ ℂ).injective
  rw [map_zero, MvPolynomial.eval₂_comp]
  exact hall _

private def shiftUp (x : σ → ℂ) (t : ℝ) (i : σ) := x i + t * Complex.I

private theorem line_bound (p : MvPolynomial σ ℝ) :
    ∃ N : ℕ, ∀ x y : σ → ℂ, (onLine x y p).natDegree ≤ N := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun x y => by simp [onLine]⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    exact ⟨max m n, fun x y => by
      rw [map_add]
      exact natDegree_add_le_of_le (hm x y) (hn x y)⟩
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m + 1, fun x y => ?_⟩
    rw [map_mul]
    refine (natDegree_mul_le).trans (Nat.add_le_add (hm x y) ?_)
    unfold onLine
    rw [MvPolynomial.eval₂Hom_X']
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_mul_C_le _ _).trans (by simp)))

private theorem shift_limit (p : MvPolynomial σ ℝ) (x : σ → ℂ) :
    Tendsto (fun t => complexAt (shiftUp x t) p) (𝓝[>] 0) (𝓝 (complexAt x p)) := by
  have h : Continuous (fun t => complexAt (shiftUp x t) p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [complexAt, MvPolynomial.eval₂Hom_C]; exact continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul]
      exact hp.mul (by simp [complexAt, shiftUp]; fun_prop)
  have hx : shiftUp x 0 = x := by funext i; simp [shiftUp]
  simpa only [hx] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

/-- On the boundary, a zero persists under arbitrary changes of the coordinates
which are still in the open half-plane. Shift all variables simultaneously and
bound each resulting disk polynomial by its value at the centre. -/
theorem UpperStable.boundary_zero [Finite σ] {p : MvPolynomial σ ℝ} (hp : UpperStable p)
    {x y : σ → ℂ} (hx : ∀ i, 0 < (x i).im ∨ ((x i).im = 0 ∧ x i = y i))
    (hz : complexAt x p = 0) : complexAt y p = 0 := by
  have hseg : ∀ᶠ z : ℂ in 𝓝 0, ∀ i, 0 ≤ (segmentAt x y z i).im := by
    refine eventually_all.mpr fun i => ?_
    rcases hx i with hi | ⟨hi, he⟩
    · have hc : Continuous (fun z => (segmentAt x y z i).im) := by unfold segmentAt; fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds
        (show 0 < (segmentAt x y 0 i).im by simpa [segmentAt] using hi))).mono
          fun _ h => le_of_lt h
    · exact Eventually.of_forall fun z => by simp [segmentAt, ← he, hi]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hseg
  obtain ⟨N, hn⟩ := line_bound p
  let P := fun t => onLine (shiftUp x t) (shiftUp y t) p
  have he (t : ℝ) (z : ℂ) : (P t).eval z = complexAt (shiftUp (segmentAt x y z) t) p := by
    change ((evalRingHom z).comp (onLine (shiftUp x t) (shiftUp y t))) p = _
    rw [onLine_apply]
    have hs : segmentAt (shiftUp x t) (shiftUp y t) z = shiftUp (segmentAt x y z) t := by
      funext i; simp only [segmentAt, shiftUp]; ring
    rw [hs]
  refine disk_limit P hr (N := N) ?_ (fun t => hn _ _) ?_ ?_
  · intro t ht z hzr
    rw [he]
    apply hp
    intro i
    have hh : 0 ≤ (segmentAt x y z i).im := h (by simpa using hzr) i
    simpa [shiftUp] using add_pos_of_nonneg_of_pos hh ht
  · have h0 : segmentAt x y 0 = x := by funext i; simp [segmentAt]
    simp_rw [he, h0]
    simpa only [hz] using shift_limit p x
  · have h1 : segmentAt x y 1 = y := by funext i; simp [segmentAt]
    simp_rw [he, h1]
    exact shift_limit p y

private theorem head_complex (p : GroupedPolynomial (d + 1))
    (x y : Fin d → ℂ) (s : ℂ) :
    ((groupedHead p).map (complexAt (Sum.elim x y))).eval s =
      complexAt (Sum.elim (Fin.cons s x) (Fin.cons s y)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [groupedHead, complexAt]
  | add p q hp hq => simp only [groupedHead, map_add, Polynomial.map_add, eval_add] at *; rw [hp,hq]
  | mul_X p i hp =>
    unfold groupedHead at hp ⊢
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp, map_mul]
    rcases i with i | i <;> cases i using Fin.cases <;> simp [complexAt]

theorem UpperStable.groupedStep_or_zero {p : GroupedPolynomial (d+1)} (hp : UpperStable p) :
    UpperStable (groupedStep p) ∨ groupedStep p = 0 := by
  apply stable_coeff_one_or_zero
  intro x hx s hs
  have hsplit : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
    funext i; cases i <;> rfl
  rw [hsplit, head_complex]
  apply hp
  rintro (i|i) <;> cases i using Fin.cases <;> simp [hs, hx]

end
end PachSelection
