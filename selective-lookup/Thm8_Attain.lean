module

public import Theorem8Statement

/-!
# Theorem 8: elementary facts about the optimum, and nonadaptive probe trees

`corr ≤ 1`, so the achievable set is bounded; it is nonempty, so `Cstar` is a genuine
supremum. The tree `listTree f ps` probes the positions of `ps` in order and then outputs
`f` of the answers: this is the decoder shape used in the attainment construction
("read the first `⌊t/b⌋` complete addresses, fixed publicly in advance").
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

theorem abs_tableSign (s : Bool) : |tableSign s| = 1 := by
  cases s <;> norm_num [tableSign]

theorem abs_lookupSign (g : Table b) (x : Tuple b B) : |lookupSign g x| = 1 := by
  unfold lookupSign
  rw [abs_prod]
  exact prod_eq_one fun i _ => abs_tableSign _

theorem corr_le_one {n : ℕ} (enc : Tuple b B → Fin n)
    (dec : Table b → Fin n → ProbeTree (Pos b B)) : corr enc dec ≤ 1 := by
  unfold corr
  calc |𝔼 g, 𝔼 x, tableSign ((dec g (enc x)).eval (bits x)) * lookupSign g x|
      ≤ 𝔼 g : Table b, |𝔼 x, tableSign ((dec g (enc x)).eval (bits x)) * lookupSign g x| :=
        abs_expect_le _ _
    _ ≤ 𝔼 _g : Table b, (1 : ℝ) := by
        refine expect_le_expect fun g _ => ?_
        refine (abs_expect_le _ _).trans ?_
        refine (expect_le_expect fun x _ => ?_).trans
          (le_of_eq (expect_const univ_nonempty (1 : ℝ)))
        rw [abs_mul, abs_tableSign, abs_lookupSign, one_mul]
    _ = 1 := expect_const univ_nonempty (1 : ℝ)

theorem corr_nonneg {n : ℕ} (enc : Tuple b B → Fin n)
    (dec : Table b → Fin n → ProbeTree (Pos b B)) : 0 ≤ corr enc dec := abs_nonneg _

theorem achievable_bddAbove (b B t : ℕ) (r : ℝ) : BddAbove (achievable b B t r) := by
  refine ⟨1, ?_⟩
  rintro c ⟨n, enc, dec, -, -, rfl⟩
  exact corr_le_one enc dec

theorem achievable_nonempty (b B t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (achievable b B t r).Nonempty := by
  refine ⟨corr (fun _ => (0 : Fin 1)) (fun _ _ => ProbeTree.out false), 1,
    fun _ => (0 : Fin 1), fun _ _ => ProbeTree.out false, ?_, ?_, rfl⟩
  · have h0 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    rw [Nat.cast_one, h0]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  · intro g u
    simp [ProbeTree.depth]

theorem le_Cstar {b B t : ℕ} {r c : ℝ} (hc : c ∈ achievable b B t r) : c ≤ Cstar b B t r :=
  le_csSup (achievable_bddAbove b B t r) hc

theorem Cstar_le {b B t : ℕ} {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ c ∈ achievable b B t r, c ≤ M) : Cstar b B t r ≤ M :=
  csSup_le (achievable_nonempty b B t hr) h

/-- Probe the positions of `ps` in order, then output `f` of the answers. -/
def listTree {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    List P → (P → Bool) → ProbeTree P
  | [], acc => ProbeTree.out (f acc)
  | p :: ps, acc => ProbeTree.probe p (fun v => listTree f ps (Function.update acc p v))

theorem listTree_depth {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    ∀ (ps : List P) (acc : P → Bool), (listTree f ps acc).depth = ps.length := by
  intro ps
  induction ps with
  | nil => intro acc; simp [listTree, ProbeTree.depth]
  | cons p ps ih =>
      intro acc
      simp [listTree, ProbeTree.depth, ih, List.length_cons]
      omega

theorem listTree_eval {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    ∀ (ps : List P) (acc v : P → Bool),
      (listTree f ps acc).eval v = f (fun q => if q ∈ ps then v q else acc q) := by
  intro ps
  induction ps with
  | nil =>
      intro acc v
      simp [listTree, ProbeTree.eval]
  | cons p ps ih =>
      intro acc v
      rw [listTree, ProbeTree.eval, ih]
      congr 1
      funext q
      by_cases hq : q ∈ ps
      · simp [hq]
      · by_cases hp : q = p
        · subst hp
          simp [hq]
        · simp [hq, hp]

end

end ReadPrice

end SelectiveLookup
