module

public import FilteredWords.Defs
public import FilteredWords.ThinSpec

@[expose] public section

/-! # The estimator of note §2 and the objects of §§3–4

* `subAt τ g`: the subparse of `τ` at gate `g` (the planted parse `e_g`).
* `Gop M t`: one step of the expected-measure recursion (`B_g` from child measures `M`), without
  zero-state removal (an upper bound for it).
* `extra τ a t`: the extra point mass `a_g [e_g]` of display (3).
* `ParseInv h ℓ`: the linear test `ℓ` on states of gate `h` gives the same bit for all parses of a
  word (the promise of §1 at the root; induced tests in §4).
* `Zlive h ℓ`: true weight of distinct live words of `h`.
* `cand`, `procX`: candidate lists and the thinned lists of the estimator, computed bottom up with
  an independent coin per gate.
* `Xw x`, `Zhat`: returned accepted mass of a word and the estimate of `Z`. -/

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)
variable [DecidableEq G]

/-- The subparse of `t` at gate `g` (the first occurrence; `t` itself if `g` does not occur). -/
def subAt (t : Tree Pc) (g : G) : Tree Pc :=
  match t with
  | .leaf _ => t
  | .un π t₁ => if P.owner π = g then t else subAt t₁ g
  | .bin π t₁ t₂ =>
      if P.owner π = g then t else if g ∈ P.gates t₁ then subAt t₁ g else subAt t₂ g

variable [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq (Pos → Option Sym)]

/-- One step of the expected-measure recursion (`B_g` in the note, before zero-state removal). -/
noncomputable def Gop (wt : Pos → Sym → ℝ) (M : Tree Pc → ℝ) (t : Tree Pc) : ℝ :=
  ((P.mult (P.gate t) (P.word t) : ℕ) : ℝ)⁻¹ *
    match t with
    | .leaf _ => wordWeight wt (P.word t)
    | .un _ t₁ => M t₁
    | .bin _ t₁ t₂ => M t₁ * M t₂

/-- The extra point mass `a_g [e_g]` at planted gates (the gates of `τ`). -/
noncomputable def extra (τ : Tree Pc) (a : G → ℝ) (t : Tree Pc) : ℝ := by
  classical exact
    if P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t) then a (P.gate t) else 0

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- Parse invariance of a linear test on the states of gate `h`. -/
def ParseInv (hP : P.WF) (h : G) (ℓ : V →ₗ[F] W) : Prop :=
  ∀ t ∈ P.parses hP h, ∀ t' ∈ P.parses hP h, P.word t = P.word t' →
    (ℓ (P.vec t) ≠ 0 ↔ ℓ (P.vec t') ≠ 0)

/-- `Z_h(L)`: total weight of the distinct words of `h` that are live for `ℓ`. -/
noncomputable def Zlive (hP : P.WF) (wt : Pos → Sym → ℝ) (h : G) (ℓ : V →ₗ[F] W) : ℝ := by
  classical exact ∑ y ∈ P.lang hP h,
    if (∃ t ∈ P.parses hP h, P.word t = y ∧ ℓ (P.vec t) ≠ 0) then wordWeight wt y else 0

/-- Accepted words of the root `r` for the root test `ℓ`. -/
noncomputable def acc (hP : P.WF) (r : G) (ℓ : V →ₗ[F] W) : Finset (Pos → Option Sym) := by
  classical exact (P.lang hP r).filter (fun y => ∃ t ∈ P.parses hP r, P.word t = y ∧ ℓ (P.vec t) ≠ 0)

/-- `Z`: total weight of the distinct accepted words. -/
noncomputable def Zacc (hP : P.WF) (wt : Pos → Sym → ℝ) (r : G) (ℓ : V →ₗ[F] W) : ℝ :=
  ∑ y ∈ P.acc hP r ℓ, wordWeight wt y

/-! ## The estimator -/

open Classical in
/-- Candidate records contributed by piece `π` of gate `g`, from child lists `Y`: the fixed word
with its position weight, copies of child records, or products of child records; masses divided by
the multiplicity of the candidate's word; zero masses and zero vectors removed. -/
noncomputable def pieceCands (wt : Pos → Sym → ℝ) (g : G) (Y : G → List (Tree Pc × ℝ)) (π : Pc) :
    List (Tree Pc × ℝ) :=
    List.filter (fun r : Tree Pc × ℝ => decide (0 < r.2 ∧ P.vec r.1 ≠ 0))
      (List.map (fun r : Tree Pc × ℝ => (r.1, r.2 / (P.mult g (P.word r.1) : ℝ)))
        (if P.arity π = 0 then [(Tree.leaf π, wordWeight wt (P.leafWord π))]
          else if P.arity π = 1 then (Y (P.child1 π)).map (fun r => (Tree.un π r.1, r.2))
          else (Y (P.child1 π)).flatMap
            (fun r₁ => (Y (P.child2 π)).map (fun r₂ => (Tree.bin π r₁.1 r₂.1, r₁.2 * r₂.2)))))

open Classical in
/-- All candidates of gate `g` (pieces in a fixed order). -/
noncomputable def cand (wt : Pos → Sym → ℝ) (g : G) (Y : G → List (Tree Pc × ℝ)) :
    List (Tree Pc × ℝ) :=
    ((Finset.univ.filter (fun π : Pc => P.owner π = g)).toList).flatMap (P.pieceCands wt g Y)

/-- Size bound for the lists at gate `g` (number of parses). -/
noncomputable def nPar (hP : P.WF) (g : G) : ℕ := (P.parses hP g).card

/-- The tape: one thinning coin per gate. -/
abbrev Tape (hP : P.WF) := ∀ g : G, Coin (P.nPar hP g)

/-- The thinned list of every gate on a tape, computed bottom up (one thinning per gate, shared
by all pieces that use the gate). -/
noncomputable def procX (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ))
    (ω : P.Tape hP) (g : G) : List (Tree Pc × ℝ) :=
  thin (P.nPar hP g)
    (P.cand wt g (fun h => if P.rank h < P.rank g then procX hP wt thin ω h else [])) (ω g)
termination_by P.rank g

/-- Returned accepted mass of the word `x`: the root mass of records with word `x`. -/
noncomputable def Xw (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)) (r : G)
    (x : Pos → Option Sym) (ω : P.Tape hP) : ℝ := by
  classical exact
    (((P.procX hP wt thin ω r).filter (fun p => decide (P.word p.1 = x))).map Prod.snd).sum

/-- The estimate `Ẑ`: total root mass of live records. -/
noncomputable def Zhat (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)) (r : G)
    (ℓ : V →ₗ[F] W) (ω : P.Tape hP) : ℝ :=
  liveMass P.vec ℓ (P.procX hP wt thin ω r)

end Program

end FilteredWords
