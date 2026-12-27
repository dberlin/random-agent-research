import Mathlib
import OutputGate.Boxes

/-!
# The remark on output gates for squarefree moduli: the converse of `box_poly`

* `nonzeroSet_is_box_compl`: for squarefree `m`, the nonzero set of *every* polynomial over
  `ZMod m` is the complement of a box.  With `box_poly` this says that the accepting sets covered
  by the polynomial method are exactly the boxes and the complements of boxes.
* `zero_one_mod_six_not_box`: `{0, 1} ⊆ ZMod 6` is neither a box nor the complement of a box.
* `zero_one_mod_six_no_poly`: no polynomial over `ZMod 6` has nonzero set `{0, 1}` or its
  complement.
-/

namespace DepthThree

open Polynomial

/-- **Converse of `box_poly`.**  For squarefree `m`, the nonzero set of any polynomial over
`ZMod m` is the complement of a box. -/
theorem nonzeroSet_is_box_compl {m : ℕ} (hm : Squarefree m) (p : (ZMod m)[X]) :
    ∃ B : ∀ q : ℕ, Set (ZMod q), ∀ r : ZMod m, p.eval r ≠ 0 ↔
      ¬ ∀ q : ℕ, q.Prime → q ∣ m → (ZMod.cast r : ZMod q) ∈ B q := by
  refine ⟨fun q => {a | ∀ r : ZMod m, (ZMod.cast r : ZMod q) = a →
      (ZMod.cast (p.eval r) : ZMod q) = 0}, fun r => ?_⟩
  rw [Ne, zmod_eq_zero_iff_of_squarefree hm]
  refine not_congr (forall_congr' (fun q => forall_congr' (fun hq => forall_congr' (fun hqm => ?_))))
  constructor
  · intro h0 r' hr'
    have e : ∀ x : ZMod m, (ZMod.cast (p.eval x) : ZMod q)
        = eval₂ (ZMod.castHom hqm (ZMod q)) (ZMod.cast x : ZMod q) p := by
      intro x
      have := Polynomial.eval₂_hom (p := p) (ZMod.castHom hqm (ZMod q)) x
      simpa [ZMod.castHom_apply] using this.symm
    rw [e, hr', ← e]
    exact h0
  · intro h
    exact h r rfl

/-- Both box descriptions fail for `{0, 1} ⊆ ZMod 6`. -/
theorem zero_one_mod_six_not_box :
    (¬ ∃ (B₂ : Set (ZMod 2)) (B₃ : Set (ZMod 3)), ∀ r : ZMod 6,
        r ∈ ({0, 1} : Set (ZMod 6)) ↔
          ((ZMod.cast r : ZMod 2) ∈ B₂ ∧ (ZMod.cast r : ZMod 3) ∈ B₃)) ∧
    (¬ ∃ (B₂ : Set (ZMod 2)) (B₃ : Set (ZMod 3)), ∀ r : ZMod 6,
        r ∉ ({0, 1} : Set (ZMod 6)) ↔
          ((ZMod.cast r : ZMod 2) ∈ B₂ ∧ (ZMod.cast r : ZMod 3) ∈ B₃)) := by
  have c0a : (ZMod.cast (0 : ZMod 6) : ZMod 2) = 0 := by decide
  have c0b : (ZMod.cast (0 : ZMod 6) : ZMod 3) = 0 := by decide
  have c1a : (ZMod.cast (1 : ZMod 6) : ZMod 2) = 1 := by decide
  have c1b : (ZMod.cast (1 : ZMod 6) : ZMod 3) = 1 := by decide
  have c3a : (ZMod.cast (3 : ZMod 6) : ZMod 2) = 1 := by decide
  have c3b : (ZMod.cast (3 : ZMod 6) : ZMod 3) = 0 := by decide
  have c4a : (ZMod.cast (4 : ZMod 6) : ZMod 2) = 0 := by decide
  have c4b : (ZMod.cast (4 : ZMod 6) : ZMod 3) = 1 := by decide
  have m0 : (0 : ZMod 6) ∈ ({0, 1} : Set (ZMod 6)) := by simp
  have m1 : (1 : ZMod 6) ∈ ({0, 1} : Set (ZMod 6)) := by simp
  have m3 : (3 : ZMod 6) ∉ ({0, 1} : Set (ZMod 6)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have m4 : (4 : ZMod 6) ∉ ({0, 1} : Set (ZMod 6)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  constructor
  · rintro ⟨B₂, B₃, h⟩
    have h0 := (h 0).1 m0
    have h1 := (h 1).1 m1
    rw [c0a, c0b] at h0
    rw [c1a, c1b] at h1
    exact m3 ((h 3).2 (by rw [c3a, c3b]; exact ⟨h1.1, h0.2⟩))
  · rintro ⟨B₂, B₃, h⟩
    have h3 := (h 3).1 m3
    have h4 := (h 4).1 m4
    rw [c3a, c3b] at h3
    rw [c4a, c4b] at h4
    exact (h 0).2 (by rw [c0a, c0b]; exact ⟨h4.1, h3.2⟩) m0

/-- **"It does not cover every set."**  No polynomial over `ZMod 6` is nonzero exactly on
`{0, 1}`, and none is nonzero exactly off `{0, 1}`. -/
theorem zero_one_mod_six_no_poly (p : (ZMod 6)[X]) :
    (¬ ∀ r : ZMod 6, p.eval r ≠ 0 ↔ r ∈ ({0, 1} : Set (ZMod 6))) ∧
    (¬ ∀ r : ZMod 6, p.eval r ≠ 0 ↔ r ∉ ({0, 1} : Set (ZMod 6))) := by
  have hsq : Squarefree 6 := by
    have : (6 : ℕ) = 2 * 3 := rfl
    rw [this]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  obtain ⟨B, hB⟩ := nonzeroSet_is_box_compl hsq p
  have key : ∀ r : ZMod 6, (∀ q : ℕ, q.Prime → q ∣ 6 → (ZMod.cast r : ZMod q) ∈ B q) ↔
      ((ZMod.cast r : ZMod 2) ∈ B 2 ∧ (ZMod.cast r : ZMod 3) ∈ B 3) := by
    intro r
    constructor
    · intro h
      exact ⟨h 2 Nat.prime_two (by decide), h 3 Nat.prime_three (by decide)⟩
    · rintro ⟨h2, h3⟩ q hq hq6
      have hle : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
      interval_cases q
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact h2
      · exact h3
      · exact absurd hq (by decide)
      · exact absurd hq6 (by decide)
      · exact absurd hq (by decide)
  constructor
  · intro h
    refine zero_one_mod_six_not_box.2 ⟨B 2, B 3, fun r => ?_⟩
    rw [← key r, ← h r, hB r, not_not]
  · intro h
    refine zero_one_mod_six_not_box.1 ⟨B 2, B 3, fun r => ?_⟩
    rw [← key r]
    have h1 := h r
    have h2 := hB r
    constructor
    · intro hr
      by_contra hc
      exact (h1.1 (h2.2 hc)) hr
    · intro hbox
      by_contra hc
      exact (h2.1 (h1.2 hc)) hbox

end DepthThree
