module

public import LightBox
public import LightCenter

/-! Illumination of the cube intersected with two normalized affine strips. -/

@[expose] public section
namespace Illumination
open Finset

variable {d : ℕ}

/-- The closed cube cut by `|a · x - α| ≤ 1` and `|b · x - β| ≤ 1`. -/
def twoStripBox (a b : Fin d → ℝ) (α β : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ |affineRow a α x| ≤ 1 ∧ |affineRow b β x| ≤ 1}

private theorem affineRow_mix (c : Fin d → ℝ) (γ : ℝ) (x y : Fin d → ℝ)
    (u v : ℝ) (huv : u + v = 1) :
    affineRow c γ (u • x + v • y) = u * affineRow c γ x + v * affineRow c γ y := by
  have h : (∑ i, c i * (u • x + v • y) i) =
      u * (∑ i, c i * x i) + v * (∑ i, c i * y i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold affineRow
  rw [h]
  linear_combination γ * huv

theorem convex_twoStripBox (a b : Fin d → ℝ) (α β : ℝ) :
    Convex ℝ (twoStripBox a b α β) := by
  intro x hx y hy u v hu hv huv
  have mix {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |u * s + v * t| ≤ 1 := by
    apply abs_le.mpr
    exact convex_Icc (-1 : ℝ) 1 (abs_le.mp hs) (abs_le.mp ht) hu hv huv
  refine ⟨fun i => mix (hx.1 i) (hy.1 i), ?_, ?_⟩
  · rw [affineRow_mix a α x y u v huv]
    exact mix hx.2.1 hy.2.1
  · rw [affineRow_mix b β x y u v huv]
    exact mix hx.2.2 hy.2.2

/-- The first bit selects the strip and the second selects its orientation. -/
noncomputable def twoStripRows (a b : Fin d → ℝ) (r : Bool × Bool) : Fin d → ℝ :=
  let c := if r.1 then b else a
  if r.2 then c else -c

private theorem centeredEval_neg (c p x : Fin d → ℝ) :
    centeredEval (-c) p x = -centeredEval c p x := by
  simp only [centeredEval, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- Recenter both affine strips at their common zero and use both signs. -/
theorem mem_twoStripBox_iff {a b p : Fin d → ℝ} {α β : ℝ}
    (ha : affineRow a α p = 0) (hb : affineRow b β p = 0) (x : Fin d → ℝ) :
    x ∈ twoStripBox a b α β ↔ InCutBox (twoStripRows a b) p x := by
  have eval {c : Fin d → ℝ} {γ : ℝ} (hc : affineRow c γ p = 0) :
      centeredEval c p x = affineRow c γ x := by
    simp only [centeredEval, mul_sub, sum_sub_distrib, affineRow, sub_eq_zero.mp hc]
  have signs (z : ℝ) : (-z ≤ 1 ∧ z ≤ 1) ↔ |z| ≤ 1 := by rw [abs_le, neg_le]
  simp [twoStripBox, InCutBox, twoStripRows, centeredEval_neg, eval ha, eval hb, signs]

/-- At most one orientation per strip can be tight, even for coincident strips. -/
theorem sparse_twoStripRows (a b p : Fin d → ℝ) : SparseCuts (twoStripRows a b) p := by
  intro x _ r s hrs hr hs t ht
  have unique (q w : Bool × Bool) (hq : centeredEval (twoStripRows a b q) p x = 1)
      (hw : centeredEval (twoStripRows a b w) p x = 1) (e : q.1 = w.1) : q = w := by
    obtain ⟨i, σ⟩ := q
    obtain ⟨j, τ⟩ := w
    change i = j at e
    subst j
    cases σ <;> cases τ <;> try rfl
    all_goals
      simp [twoStripRows, centeredEval_neg] at hq hw
      linarith only [hq, hw]
  have cover : ∀ i j k : Bool, i ≠ j → k = i ∨ k = j := by decide
  exact (cover r.1 s.1 t.1 fun e => hrs (unique r s hr hs e)).imp
    (unique t r ht hr) (unique t s ht hs)

private theorem twoStripRows_minor {a b : Fin d → ℝ}
    (hminor : ∀ i j, i ≠ j → |a i * b j - a j * b i| ≤ 1)
    (r s : Bool × Bool) (i j : Fin d) (hij : i ≠ j) :
    |twoStripRows a b r i * twoStripRows a b s j -
      twoStripRows a b r j * twoStripRows a b s i| ≤ 1 := by
  have flip (c e : Fin d → ℝ) (σ τ : Bool) :
      |(if σ then c else -c) i * (if τ then e else -e) j -
        (if σ then c else -c) j * (if τ then e else -e) i| =
        |c i * e j - c j * e i| := by
    cases σ <;> cases τ <;> simp <;> rw [add_comm, ← sub_eq_add_neg, abs_sub_comm]
  unfold twoStripRows
  rw [flip]
  cases r.1 <;> cases s.1 <;> simp [mul_comm, hminor i j hij, hminor j i hij.symm]

/-- Normalized two-strip illumination. Only the unsigned coefficient and minor
bounds and contact with all four strip levels in the intersection are needed.
A single family of at most `2^d` directions works for the whole intersection. -/
theorem two_strip_illumination (a b : Fin d → ℝ) (α β : ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hminor : ∀ i j, i ≠ j → |a i * b j - a j * b i| ≤ 1)
    (hAm : ∃ x ∈ twoStripBox a b α β, affineRow a α x = -1)
    (hAp : ∃ x ∈ twoStripBox a b α β, affineRow a α x = 1)
    (hBm : ∃ x ∈ twoStripBox a b α β, affineRow b β x = -1)
    (hBp : ∃ x ∈ twoStripBox a b α β, affineRow b β x = 1) :
    ∃ V : (Fin d → Bool) → Fin d → ℝ, ∀ x ∈ twoStripBox a b α β, ∃ σ, ∃ t : ℝ,
      0 < t ∧ x - t • V σ ∈ interior (twoStripBox a b α β) := by
  obtain ⟨p, hp, hA, hB⟩ := commonReferencePoint (convex_twoStripBox a b α β)
    (A := affineRow a α) (B := affineRow b β)
    (fun x _ y _ u v _ _ huv => affineRow_mix a α x y u v huv)
    (fun x _ y _ u v _ _ huv => affineRow_mix b β x y u v huv)
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2) hAm hAp hBm hBp
  have bounds (r : Bool × Bool) (i : Fin d) : |twoStripRows a b r i| ≤ 1 := by
    unfold twoStripRows
    cases r.1 <;> cases r.2 <;> simp [ha, hb]
  have eq : twoStripBox a b α β = {x | InCutBox (twoStripRows a b) p x} :=
    Set.ext (mem_twoStripBox_iff hA hB)
  rw [eq]
  exact sparse_box_illumination _ p bounds hp.1 (twoStripRows_minor hminor)
    (sparse_twoStripRows a b p)

end Illumination
