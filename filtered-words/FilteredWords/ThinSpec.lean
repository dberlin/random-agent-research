module

public import FilteredWords.Basic

@[expose] public section

/-! # Interface of a per-gate thinning step

A list of records is a `List (R × ℝ)`: a record identity (in the estimator: a full parse) and a mass.
`thin n L ω` is a randomized thinning of the list `L` (of length at most `n`) driven by the coin
`ω : Coin n` (a uniform element of `Fin n → Fin (2^n)`, i.e. `n²` fair bits).
`ThinProps` collects the properties of the rank sampler of note §2 used by the estimator analysis
(§§3–4); `FilteredWords.Thin` constructs the sampler of §2 and proves them. -/

namespace FilteredWords

open Finset

variable {R : Type*} [DecidableEq R]

/-- Total mass of the records with identity `r`. -/
def meas (L : List (R × ℝ)) (r : R) : ℝ :=
  ((L.filter (fun p => decide (p.1 = r))).map Prod.snd).sum

/-- Live mass of a list for a linear test `ℓ`: mass of records whose vector has nonzero image. -/
noncomputable def liveMass {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (vec : R → V) (ℓ : V →ₗ[F] W) (L : List (R × ℝ)) : ℝ := by
  classical exact ((L.filter (fun p => decide (ℓ (vec p.1) ≠ 0))).map Prod.snd).sum

/-- The coin of one thinning step on lists of length at most `n`. -/
abbrev Coin (n : ℕ) := Fin n → Fin (2 ^ n)

/-- Well-formed record lists: distinct identities, positive masses, nonzero vectors. -/
structure GoodList {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (vec : R → V) (L : List (R × ℝ)) : Prop where
  nodup : (L.map Prod.fst).Nodup
  pos : ∀ p ∈ L, 0 < p.2
  ne : ∀ p ∈ L, vec p.1 ≠ 0

/-- Properties of a thinning step used in §§3–4 (`K` is the accuracy parameter, `W` the codomain
of the linear tests). -/
structure ThinProps (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (W : Type*) [AddCommGroup W] [Module F W]
    (vec : R → V) (K : ℝ) (thin : (n : ℕ) → List (R × ℝ) → Coin n → List (R × ℝ)) : Prop where
  good : ∀ n L, GoodList (F := F) vec L → L.length ≤ n → ∀ ω, GoodList (F := F) vec (thin n L ω)
  sub : ∀ n L, GoodList (F := F) vec L → L.length ≤ n → ∀ ω, ∀ p ∈ thin n L ω, p.1 ∈ L.map Prod.fst
  /-- every record keeps its expected mass -/
  mean : ∀ n L, GoodList (F := F) vec L → L.length ≤ n → ∀ r,
    Ex (fun ω => meas (thin n L ω) r) = meas L r
  /-- forcing a record raises expected live mass by at most `W/K` (display (3) of the note) -/
  mix : ∀ n L, GoodList (F := F) vec L → L.length ≤ n → ∀ e, 0 < meas L e →
    ∃ exc : ℝ, 0 ≤ exc ∧ (∀ ℓ : V →ₗ[F] W, ℓ (vec e) ≠ 0 → exc ≤ liveMass vec ℓ L / K) ∧
      ∀ q, Ex (fun ω => meas (thin n L ω) e * meas (thin n L ω) q) ≤
        meas L e * (meas L q + if q = e then exc else 0)
  /-- the retained vectors span the input vectors on every tape -/
  span : ∀ n L, GoodList (F := F) vec L → L.length ≤ n → ∀ ω, ∀ p ∈ L,
    vec p.1 ∈ Submodule.span F ((fun q : R × ℝ => vec q.1) '' {q | q ∈ thin n L ω})

end FilteredWords
