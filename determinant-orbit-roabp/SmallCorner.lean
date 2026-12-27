module

public import SmallD7
public import DetExtras

@[expose] public section

/-! The upper witness for the 24-cell case. The translated restriction reduces
  to a four-by-four determinant with constant bottom-right entry. Split it
  as A + B with A₃₃ = 0 and B₃₃ = 1. In the 70-term Laplace sum the singleton
  A₃₃ vanishes; the complementary term has right factor 1 and can be absorbed
  into the full left determinant. The formulas work in every characteristic. -/

namespace DetOrbit
open MvPolynomial
noncomputable section

namespace Corner

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

private def minor2 (A : Matrix (Fin 4) (Fin 4) R) (i j a b : Fin 4) :=
  A i a * A j b - A i b * A j a

private def minor3 (A : Matrix (Fin 4) (Fin 4) R) (i j k a b c : Fin 4) :=
  A i a * minor2 A j k b c - A i b * minor2 A j k a c + A i c * minor2 A j k a b

/-- Each component is formed entirely in its own coefficient ring. -/
private def terms (A : Matrix (Fin 4) (Fin 4) R) (B : Matrix (Fin 4) (Fin 4) S) :
    List (R × S) :=
  [(1, B.det),
   (A 0 0, minor3 B 1 2 3 1 2 3),
   (-(A 0 1), minor3 B 1 2 3 0 2 3),
   (A 0 2, minor3 B 1 2 3 0 1 3),
   (-(A 0 3), minor3 B 1 2 3 0 1 2),
   (-(A 1 0), minor3 B 0 2 3 1 2 3),
   (A 1 1, minor3 B 0 2 3 0 2 3),
   (-(A 1 2), minor3 B 0 2 3 0 1 3),
   (A 1 3, minor3 B 0 2 3 0 1 2),
   (A 2 0, minor3 B 0 1 3 1 2 3),
   (-(A 2 1), minor3 B 0 1 3 0 2 3),
   (A 2 2, minor3 B 0 1 3 0 1 3),
   (-(A 2 3), minor3 B 0 1 3 0 1 2),
   (-(A 3 0), minor3 B 0 1 2 1 2 3),
   (A 3 1, minor3 B 0 1 2 0 2 3),
   (-(A 3 2), minor3 B 0 1 2 0 1 3),
   (minor2 A 0 1 0 1, minor2 B 2 3 2 3),
   (-(minor2 A 0 1 0 2), minor2 B 2 3 1 3),
   (minor2 A 0 1 0 3, minor2 B 2 3 1 2),
   (minor2 A 0 1 1 2, minor2 B 2 3 0 3),
   (-(minor2 A 0 1 1 3), minor2 B 2 3 0 2),
   (minor2 A 0 1 2 3, minor2 B 2 3 0 1),
   (-(minor2 A 0 2 0 1), minor2 B 1 3 2 3),
   (minor2 A 0 2 0 2, minor2 B 1 3 1 3),
   (-(minor2 A 0 2 0 3), minor2 B 1 3 1 2),
   (-(minor2 A 0 2 1 2), minor2 B 1 3 0 3),
   (minor2 A 0 2 1 3, minor2 B 1 3 0 2),
   (-(minor2 A 0 2 2 3), minor2 B 1 3 0 1),
   (minor2 A 0 3 0 1, minor2 B 1 2 2 3),
   (-(minor2 A 0 3 0 2), minor2 B 1 2 1 3),
   (minor2 A 0 3 0 3, minor2 B 1 2 1 2),
   (minor2 A 0 3 1 2, minor2 B 1 2 0 3),
   (-(minor2 A 0 3 1 3), minor2 B 1 2 0 2),
   (minor2 A 0 3 2 3, minor2 B 1 2 0 1),
   (minor2 A 1 2 0 1, minor2 B 0 3 2 3),
   (-(minor2 A 1 2 0 2), minor2 B 0 3 1 3),
   (minor2 A 1 2 0 3, minor2 B 0 3 1 2),
   (minor2 A 1 2 1 2, minor2 B 0 3 0 3),
   (-(minor2 A 1 2 1 3), minor2 B 0 3 0 2),
   (minor2 A 1 2 2 3, minor2 B 0 3 0 1),
   (-(minor2 A 1 3 0 1), minor2 B 0 2 2 3),
   (minor2 A 1 3 0 2, minor2 B 0 2 1 3),
   (-(minor2 A 1 3 0 3), minor2 B 0 2 1 2),
   (-(minor2 A 1 3 1 2), minor2 B 0 2 0 3),
   (minor2 A 1 3 1 3, minor2 B 0 2 0 2),
   (-(minor2 A 1 3 2 3), minor2 B 0 2 0 1),
   (minor2 A 2 3 0 1, minor2 B 0 1 2 3),
   (-(minor2 A 2 3 0 2), minor2 B 0 1 1 3),
   (minor2 A 2 3 0 3, minor2 B 0 1 1 2),
   (minor2 A 2 3 1 2, minor2 B 0 1 0 3),
   (-(minor2 A 2 3 1 3), minor2 B 0 1 0 2),
   (minor2 A 2 3 2 3, minor2 B 0 1 0 1),
   (-(minor3 A 0 1 2 0 1 3), B 3 2),
   (minor3 A 0 1 2 0 2 3, B 3 1),
   (-(minor3 A 0 1 2 1 2 3), B 3 0),
   (-(minor3 A 0 1 3 0 1 2), B 2 3),
   (minor3 A 0 1 3 0 1 3, B 2 2),
   (-(minor3 A 0 1 3 0 2 3), B 2 1),
   (minor3 A 0 1 3 1 2 3, B 2 0),
   (minor3 A 0 2 3 0 1 2, B 1 3),
   (-(minor3 A 0 2 3 0 1 3), B 1 2),
   (minor3 A 0 2 3 0 2 3, B 1 1),
   (-(minor3 A 0 2 3 1 2 3), B 1 0),
   (-(minor3 A 1 2 3 0 1 2), B 0 3),
   (minor3 A 1 2 3 0 1 3, B 0 2),
   (-(minor3 A 1 2 3 0 2 3), B 0 1),
   (minor3 A 1 2 3 1 2 3, B 0 0),
   (A.det + minor3 A 0 1 2 0 1 2, 1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem expand (A : Matrix (Fin 4) (Fin 4) R) (B : Matrix (Fin 4) (Fin 4) S)
    (f : R →+* T) (g : S →+* T) (ha : f (A 3 3) = 0) (hb : g (B 3 3) = 1) :
    (Matrix.of fun i j => f (A i j) + g (B i j)).det =
      ((terms A B).map fun p => f p.1 * g p.2).sum := by
  simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    small_det_fin_4, Matrix.of_apply, minor3, minor2, map_add, map_sub, map_mul,
    map_neg, map_one, ha, hb]
  ring

variable {K σ : Type*} [Field K] {s : Set σ}

private theorem sep_terms (ps : List (supported K s × supported K sᶜ)) :
    Sep s (ps.map fun p => (p.1 : MvPolynomial σ K) * (p.2 : MvPolynomial σ K)).sum ps.length := by
  induction ps with
  | nil =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    simp
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    refine ⟨Fin.cons p.1.val a, Fin.cons p.2.val b, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact p.1.property
      | succ j => simpa using ha j
    · intro i
      cases i using Fin.cases with
      | zero => exact p.2.property
      | succ j => simpa using hb j
    · rw [List.map_cons, List.sum_cons, h]
      let a' : Fin (ps.length + 1) → MvPolynomial σ K := Fin.cons p.1.val a
      let b' : Fin (ps.length + 1) → MvPolynomial σ K := Fin.cons p.2.val b
      simpa [a', b'] using (Fin.sum_univ_succ (fun i => a' i * b' i)).symm

theorem sep (A : Matrix (Fin 4) (Fin 4) (supported K s))
    (B : Matrix (Fin 4) (Fin 4) (supported K sᶜ))
    (ha : (A 3 3).val = 0) (hb : (B 3 3).val = 1) :
    Sep s (Matrix.of fun i j => (A i j).val + (B i j).val).det 68 := by
  have h := expand A B (supported K s).val.toRingHom (supported K sᶜ).val.toRingHom ha hb
  apply (congrArg (fun z => Sep s z 68) h).mpr
  exact sep_terms (terms A B)

end Corner

def smallUD7 : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter fun c => c.1.val < 3 ∨ c.1.val = 3 ∧ c.2.val < 3

set_option maxHeartbeats 1200000 in
lemma small_sep_UD7 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 7) (smallOne K 7) (famA smallUD7) (famA smallUD7)) 68 := by
  let s := Set.range (Sum.inl : Fin (7 * 7) → BVar 7)
  let e : Fin 4 → Fin 7 := Fin.castLE (by decide)
  let A : Matrix (Fin 4) (Fin 4) (supported K s) := Matrix.of fun i j =>
    if (e i, e j) ∈ smallUD7 then ⟨X (Sum.inl (cellE 7 (e i, e j))), X_inl_mem _⟩ else 0
  let B : Matrix (Fin 4) (Fin 4) (supported K sᶜ) := Matrix.of fun i j =>
    (⟨C (smallOne K 7 (e i, e j)), C_mem_supported _⟩ : supported K sᶜ) +
    if (e i, e j) ∈ smallUD7 then ⟨X (Sum.inr (cellE 7 (e i, e j))), X_inr_mem _⟩ else 0
  have h := Corner.sep A B (by simp [A, e, smallUD7]) (by simp [B, e, smallUD7, smallOne])
  rw [rows_restr_eq, rows_det_block (show 4 ≤ 7 by decide) _ ?_]
  · have hm : (Matrix.of fun i j => (A i j).val + (B i j).val) =
        (Matrix.of fun a b => C (smallOne K 7 (a, b)) +
          ∑ i, C (famA smallUD7 i (a, b)) * X (Sum.inl i) +
          ∑ i, C (famA smallUD7 i (a, b)) * X (Sum.inr i)).submatrix e e := by
      ext i j : 1
      simp only [Matrix.submatrix_apply, Matrix.of_apply, small_sum_famA]
      by_cases hij : (e i, e j) ∈ smallUD7
      · simp [A, B, hij]
        rw [← add_assoc, add_comm (X _)]
      · simp [A, B, hij]
    rw [hm] at h
    exact h
  · intro i hi
    funext j
    have hn : (i, j) ∉ smallUD7 := by simp [smallUD7]; omega
    simp only [Matrix.of_apply, small_sum_famA]
    simp only [ite_eq_right hn, map_zero, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [smallOne, hij, eq_comm]

theorem small_upper_7 {K : Type*} [Field K] [Infinite K] :
    ∃ U V : Submodule K (Fin 7 × Fin 7 → K), Module.finrank K U = 24 ∧
      Module.finrank K V = 24 ∧ CutLE (detPoly K 7) U V 68 :=
  small_upper_of_sep (by unfold IsNWFin smallUD7; decide +kernel) (by decide +kernel) small_sep_UD7

/-- Both halves of the exact minimum for 24-dimensional subspaces. -/
theorem small_exact_7 {K : Type*} [Field K] [Infinite K] :
    (∃ U V : Submodule K (Fin 7 × Fin 7 → K), Module.finrank K U = 24 ∧
      Module.finrank K V = 24 ∧ CutLE (detPoly K 7) U V 68) ∧
    ∀ U V : Submodule K (Fin 7 × Fin 7 → K), Module.finrank K U = 24 →
      Module.finrank K V = 24 → ∀ w, CutLE (detPoly K 7) U V w → 68 ≤ w :=
  ⟨small_upper_7, fun _ _ hU hV _ h => small_lower_7 hU hV h⟩

end
end DetOrbit
