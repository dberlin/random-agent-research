import Mathlib
import Rectangle
import Local
import Engine

/-!
# Output gates with a polynomial test: definitions and the algebra step

Section 7, paragraph "The output gate".  The output gate of a `GCircuit` tests whether the top
residue is nonzero.  Here the test is `p(top residue) ≠ 0` for a polynomial `p` over `ZMod m`
(`GCircuit.outP`), or membership of the top residue in a set `A` (`GCircuit.outSet`).

The algebra step: if `D x y = ∑ i, u i x * v i y` and `p` has degree at most `Δ`, then
`p (D x y)` is a sum of at most `(|I| + 1) ^ Δ` products (`poly_products`), so Lemma 7 applies to
the entrywise matrix `p(D)` (`diagonal_bound_poly`).
-/

namespace DepthThree

open Finset Polynomial

namespace GCircuit

variable {m : ℕ} {Ω : Type} (Γ : GCircuit m Ω)

/-- Output bit of a circuit whose top gate accepts when `p(top residue) ≠ 0`, optionally
negated.  With `p = X` this is `GCircuit.out`. -/
noncomputable def outP (p : (ZMod m)[X]) (ω : Ω) : Bool :=
  xor Γ.negate (decide (p.eval (Γ.topRes ω) ≠ 0))

/-- Output bit of a circuit whose top gate accepts the set `A` of residues.  (The offset is part
of `topRes`; the field `negate` is not used.) -/
def outSet (A : Set (ZMod m)) [DecidablePred (· ∈ A)] (ω : Ω) : Bool :=
  decide (Γ.topRes ω ∈ A)

theorem outP_X (ω : Ω) : Γ.outP X ω = Γ.out ω := by
  unfold outP out
  rw [eval_X]

/-- The same circuit with the negation flag set to `b`. -/
def setNeg (b : Bool) : GCircuit m Ω := { Γ with negate := b }

@[simp] theorem setNeg_wires (b : Bool) : (Γ.setNeg b).wires = Γ.wires := rfl

@[simp] theorem setNeg_topRes (b : Bool) (ω : Ω) : (Γ.setNeg b).topRes ω = Γ.topRes ω := rfl

theorem setNeg_local {ι S : Type} (Γ : GCircuit m (ι → S)) {d : ℕ} (h : Γ.Local d) (b : Bool) :
    (Γ.setNeg b).Local d := h

/-- If the nonzero set of `p` is `A`, the accepting-set output is the polynomial output without
negation. -/
theorem outSet_eq_outP (A : Set (ZMod m)) [DecidablePred (· ∈ A)] (p : (ZMod m)[X])
    (hp : ∀ r, p.eval r ≠ 0 ↔ r ∈ A) (ω : Ω) :
    Γ.outSet A ω = (Γ.setNeg false).outP p ω := by
  unfold outSet outP
  simp only [setNeg_topRes]
  show _ = xor false _
  rw [Bool.false_xor]
  exact decide_eq_decide.2 (hp _).symm

/-- If the nonzero set of `p` is the complement of `A`, the accepting-set output is the
polynomial output with negation. -/
theorem outSet_eq_outP_compl (A : Set (ZMod m)) [DecidablePred (· ∈ A)] (p : (ZMod m)[X])
    (hp : ∀ r, p.eval r ≠ 0 ↔ r ∉ A) (ω : Ω) :
    Γ.outSet A ω = (Γ.setNeg true).outP p ω := by
  unfold outSet outP
  simp only [setNeg_topRes]
  show _ = xor true _
  rw [Bool.true_xor]
  by_cases h : Γ.topRes ω ∈ A
  · have : ¬ (p.eval (Γ.topRes ω) ≠ 0) := fun h' => (hp _).1 h' h
    simp [h, this]
  · have : p.eval (Γ.topRes ω) ≠ 0 := (hp _).2 h
    simp [h, this]

end GCircuit

/-! ### Products -/

theorem sum_pow_le_succ_pow (n Δ : ℕ) : ∑ j ∈ range (Δ + 1), n ^ j ≤ (n + 1) ^ Δ := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ range (Δ + 1), n ^ j + n ^ (Δ + 1) ≤ (n + 1) ^ Δ + (n + 1) ^ Δ * n :=
          Nat.add_le_add ih (by
            rw [pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) Δ))
      _ = (n + 1) ^ (Δ + 1) := by ring

/-- The index type of the products making up `p(D)`: a degree `j ≤ Δ` and a `j`-tuple of indices
of the products making up `D`. -/
abbrev PolyIdx (I : Type) (Δ : ℕ) : Type := Σ j : Fin (Δ + 1), (Fin j.1 → I)

theorem card_polyIdx_le (I : Type) [Fintype I] (Δ : ℕ) :
    Fintype.card (PolyIdx I Δ) ≤ (Fintype.card I + 1) ^ Δ := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => Fintype.card I ^ j) (Δ + 1)]
  exact sum_pow_le_succ_pow _ _

/-- Row factors of `p(D)`. -/
noncomputable def polyU {R X I : Type} [CommRing R] (p : R[X]) (Δ : ℕ) (u : I → X → R) :
    PolyIdx I Δ → X → R :=
  fun i x => p.coeff i.1.1 * ∏ t, u (i.2 t) x

/-- Column factors of `p(D)`. -/
def polyV {R Y I : Type} [CommRing R] (Δ : ℕ) (v : I → Y → R) : PolyIdx I Δ → Y → R :=
  fun i y => ∏ t, v (i.2 t) y

/-- **The algebra step.**  If `D x y = ∑ i, u i x * v i y` and `p` has degree at most `Δ`, then
`p (D x y)` is the sum of the products `polyU p Δ u j x * polyV Δ v j y` over the index type
`PolyIdx I Δ`, which has at most `(|I| + 1) ^ Δ` elements (`card_polyIdx_le`). -/
theorem poly_products {R X Y I : Type} [CommRing R] [Fintype I] (u : I → X → R) (v : I → Y → R)
    (p : R[X]) {Δ : ℕ} (hp : p.natDegree ≤ Δ) (x : X) (y : Y) :
    p.eval (∑ i, u i x * v i y) = ∑ j, polyU p Δ u j x * polyV Δ v j y := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (∑ i, u i x * v i y) ^ j) (Δ + 1)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [polyU, polyV]
  rw [Finset.prod_mul_distrib]
  ring

/-- **Existential form of the algebra step**: `p(D)` is a sum of at most `(|I| + 1) ^ Δ`
products. -/
theorem exists_poly_products {R X Y I : Type} [CommRing R] [Fintype I] (u : I → X → R)
    (v : I → Y → R) (p : R[X]) {Δ : ℕ} (hp : p.natDegree ≤ Δ) :
    ∃ (J : Type) (_ : Fintype J) (u' : J → X → R) (v' : J → Y → R),
      Fintype.card J ≤ (Fintype.card I + 1) ^ Δ ∧
      ∀ x y, p.eval (∑ i, u i x * v i y) = ∑ j, u' j x * v' j y :=
  ⟨PolyIdx I Δ, inferInstance, polyU p Δ u, polyV Δ v, card_polyIdx_le I Δ,
    fun x y => poly_products u v p hp x y⟩

/-- **Lemma 7 for `p(D)`.**  If `D = ∑ i, u i ⊗ v i` over a finite commutative ring and the
entrywise matrix `p(D)` is nonzero exactly on the diagonal, then
`2 ^ |X| ≤ |R| ^ ((|I| + 1) ^ Δ)`. -/
theorem diagonal_bound_poly {X I R : Type} [Fintype X] [Fintype I] [CommRing R] [Fintype R]
    (u v : I → X → R) (p : R[X]) {Δ : ℕ} (hp : p.natDegree ≤ Δ)
    (hdiag : ∀ x y, p.eval (∑ i, u i x * v i y) ≠ 0 ↔ x = y) :
    2 ^ Fintype.card X ≤ Fintype.card R ^ ((Fintype.card I + 1) ^ Δ) := by
  have key := diagonal_bound (polyU p Δ u) (polyV Δ v)
    (fun x y hxy => by
      rw [← poly_products u v p hp]
      by_contra h
      exact hxy ((hdiag x y).1 h))
    (fun x => by
      rw [← poly_products u v p hp]
      exact (hdiag x x).2 rfl)
  exact key.trans (Nat.pow_le_pow_right Fintype.card_pos (card_polyIdx_le I Δ))

/-- The diagonal step of the engine with a polynomial test: the matrix of top residues is a sum
of `m · nMW + 2` products, so if `p` of it is nonzero exactly on the diagonal there are few
rows. -/
theorem diag_of_gsplit_poly {m : ℕ} [NeZero m] {X : Type} [Fintype X] {nM nMW : ℕ}
    (mwSrc : Fin nMW → Fin nM) (mwFn : Fin nMW → ZMod m → ZMod m)
    (ma mb : Fin nM → X → ZMod m) (TA TB : X → ZMod m) (top : X → X → ZMod m)
    (htop : ∀ x y, top x y =
      TA x + TB y + ∑ e : Fin nMW, mwFn e (ma (mwSrc e) x + mb (mwSrc e) y))
    (p : (ZMod m)[X]) {Δ : ℕ} (hp : p.natDegree ≤ Δ)
    (hdiag : ∀ x y, p.eval (top x y) ≠ 0 ↔ x = y) :
    2 ^ Fintype.card X ≤ m ^ ((nMW * m + 3) ^ Δ) := by
  classical
  let u : (Fin nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i x =>
    match i with
    | Sum.inl (e, ρ) => if ma (mwSrc e) x = ρ then 1 else 0
    | Sum.inr false => TA x
    | Sum.inr true => 1
  let v : (Fin nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i y =>
    match i with
    | Sum.inl (e, ρ) => mwFn e (ρ + mb (mwSrc e) y)
    | Sum.inr false => 1
    | Sum.inr true => TB y
  have huv : ∀ x y, ∑ i, u i x * v i y = top x y := by
    intro x y
    rw [htop, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∀ e : Fin nMW, ∑ ρ : ZMod m, u (Sum.inl (e, ρ)) x * v (Sum.inl (e, ρ)) y =
        mwFn e (ma (mwSrc e) x + mb (mwSrc e) y) := by
      intro e
      simp only [u, v, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl (fun e _ => h1 e)]
    simp only [u, v]
    ring
  have key := diagonal_bound_poly u v p hp (fun x y => by rw [huv]; exact hdiag x y)
  have hcard : Fintype.card ((Fin nMW × ZMod m) ⊕ Bool) = nMW * m + 2 := by
    simp [ZMod.card]
  rwa [hcard, ZMod.card] at key

end DepthThree
