module

public import Model
public import Family

@[expose] public section

namespace VectorScores

private theorem xorWeight_zero_of_val {k m L : ℕ} (x : Var k m L → Bool)
    (h : ∀ s, x (.val s) = false) : xorWeight x = 0 := by
  simp [xorWeight, xorBit, selBit, groupOut, h]

private theorem fam_aux_flip {k m' L : ℕ} (a₀ : Fin L) :
    fam k m' L (fun _ => false) ≠
      fam k m' L (Function.update (fun _ => false) (Var.aux a₀) true) := by
  have h0 : xorWeight (k := k) (m := 16 * m') (L := L) (fun _ => false) = 0 :=
    xorWeight_zero_of_val _ fun _ => rfl
  have h1 : xorWeight (k := k) (m := 16 * m') (L := L)
      (Function.update (fun _ => false) (Var.aux a₀) true) = 0 :=
    xorWeight_zero_of_val _ fun s => by simp [Function.update]
  have p0 : auxParity (k := k) (m := 16 * m') (L := L) (fun _ => false) = false := by
    simp [auxParity]
  have p1 : auxParity (k := k) (m := 16 * m') (L := L)
      (Function.update (fun _ => false) (Var.aux a₀) true) = true := by
    have hf : (Finset.univ.filter fun a : Fin L =>
        Function.update (fun _ : Var k (16 * m') L => false) (Var.aux a₀) true (Var.aux a) = true)
        = {a₀} := by
      ext a
      simp [Function.update]
    simp only [auxParity, hf]
    simp
  simp only [fam, h0, h1, p0, p1]
  simp

/-- The first family is not constant: toggling one auxiliary bit toggles the value. -/
theorem spec1_famN_not_const {N : ℕ} (hN : spec1.len 4 ≤ N) :
    ∃ x y : Fin N → Bool, spec1.famN N x ≠ spec1.famN N y := by
  have hP : 4 ≤ spec1.scale N ∧ spec1.len (spec1.scale N) ≤ N :=
    Nat.findGreatest_spec (P := fun j => 4 ≤ j ∧ spec1.len j ≤ N)
      ((spec1.le_len 4).trans hN) ⟨le_refl 4, hN⟩
  obtain ⟨ι, -, hfam⟩ := Spec.famN_ext spec1 hP.1 rfl hP.2
  have hpos : 0 < spec1.aux (spec1.scale N) := by
    change 0 < 8 * spec1.scale N ^ 3
    have : 0 < spec1.scale N := by omega
    positivity
  refine ⟨ext ι fun _ => false,
    ext ι (Function.update (fun _ => false) (Var.aux ⟨0, hpos⟩) true), ?_⟩
  rw [hfam, hfam]
  exact fam_aux_flip _

/-- Corollary 2, constant masks: a weighted MOD 6 output whose accepting set is empty or
everything does not compute the family. -/
theorem corollary2_const {N : ℕ} (hN : spec1.len 4 ≤ N) {Γ I : Type} [Fintype Γ] [Fintype I]
    (R : Rep6 (Fin N) Γ I) (hacc : ∀ z z', R.acc z = R.acc z') :
    ¬ ∀ x, R.eval x = spec1.famN N x := by
  intro h
  obtain ⟨x, y, hxy⟩ := spec1_famN_not_const hN
  exact hxy (by rw [← h x, ← h y]; exact hacc _ _)

end VectorScores
