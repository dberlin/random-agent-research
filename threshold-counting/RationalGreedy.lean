module

public import Recursive

@[expose] public section

/-! Exact rational selection with replacement, in a supplied enumeration order.
The stored occurrences, not an existential realization of their counts, are used
for the next prefix. -/
namespace ThresholdCounting
open Finset

variable {P : Type}

/-- Compare the earlier candidate first on ties. -/
def firstMinimum (cost : P → ℚ) (p : P) : List P → P
  | [] => p
  | q :: qs =>
    let r := firstMinimum cost q qs
    if cost p ≤ cost r then p else r

lemma firstMinimum_le (cost : P → ℚ) (p : P) (ps : List P) (q : P) (hq : q ∈ p :: ps) :
    cost (firstMinimum cost p ps) ≤ cost q := by
  induction ps generalizing p with
  | nil => simp at hq; simp [firstMinimum,hq]
  | cons r rs ih =>
    rw [firstMinimum]
    rcases List.mem_cons.mp hq with h|h
    · subst q
      split
      · exact le_rfl
      · exact (le_of_not_ge (by assumption))
    · have e := ih r h
      split
      · exact le_trans (by assumption) e
      · exact e

/-- `head` and `tail` are explicit program inputs; no choice of an order from
an unordered finite set is part of the computation. -/
structure Roster (P : Type) where
  head : P
  tail : List P
  unique : (head :: tail).Nodup
  all : ∀ p, p ∈ head :: tail

def Roster.total (a : Roster P) (v : P → ℚ) := ((a.head :: a.tail).map v).sum

lemma Roster.total_eq [Fintype P] (a : Roster P) (v : P → ℚ) : a.total v = ∑ p, v p := by
  classical
  have e : (a.head :: a.tail).toFinset = univ := by
    ext p; simp only [List.mem_toFinset, a.all p, mem_univ]
  rw [total,← List.sum_toFinset _ a.unique,e]

def drawScore (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) (c : P → ℕ) (j : ℕ) (q : P) : ℚ :=
  2 * a.total (fun p => ((c p : ℚ) - j * w p) * K p q) + K q q

lemma drawScore_cast [Fintype P] (a : Roster P) (K : P → P → ℚ) (w : P → ℚ)
    (c : P → ℕ) (j : ℕ) (q : P) :
    (drawScore a K w c j q : ℝ) = score (fun p r => K p r)
      (residual (fun p => w p) c j) q := by
  rw [drawScore,a.total_eq,score]
  simp [residual]

variable [DecidableEq P]

/-- Store newest first. The order of retained occurrences does not affect the
average; the order used for each minimization is always the supplied roster. -/
def rationalDraws (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) :
    (m : ℕ) → (P → ℕ) × (Fin m → P)
  | 0 => (fun _ => 0, Fin.elim0)
  | j+1 =>
    let prev := rationalDraws a K w j
    let q := firstMinimum (drawScore a K w prev.1 (j+1)) a.head a.tail
    (fun p => prev.1 p + if p = q then 1 else 0, Fin.cons q prev.2)

variable [Fintype P]

theorem rationalDraws_spec (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) (m : ℕ) :
    let D := rationalDraws a K w m
    Greedy (fun p q => K p q) (fun p => w p) m D.1 ∧
      ∀ z : P → ℂ, ∑ j, z (D.2 j) = ∑ p, (D.1 p : ℂ) * z p := by
  induction m with
  | zero => exact ⟨.start, fun z => by simp [rationalDraws]⟩
  | succ j ih =>
    let prev := rationalDraws a K w j
    let v := drawScore a K w prev.1 (j+1)
    let q := firstMinimum v a.head a.tail
    constructor
    · refine Greedy.draw (c := prev.1) ih.1 q (fun p => ?_)
      have e : (v q : ℝ) ≤ v p := by exact_mod_cast firstMinimum_le v a.head a.tail p (a.all p)
      simpa only [v,drawScore_cast] using e
    · intro z
      change (∑ k : Fin (j+1), z ((Fin.cons q prev.2 : Fin (j+1) → P) k)) =
        ∑ p, ((prev.1 p + if p = q then 1 else 0 : ℕ) : ℂ) * z p
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_add,add_mul,sum_add_distrib]
      rw [show (∑ i, z (prev.2 i)) = ∑ p, (prev.1 p : ℂ) * z p from ih.2 z]
      simp [ite_mul,add_comm]

lemma rationalDraws_mix (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) (m : ℕ) (z : P → ℂ) :
    let D := rationalDraws a K w m
    mix (uniform m) (fun j => z (D.2 j)) = mix (empirical D.1 m) z := by
  intro D
  simp only [mix,uniform,empirical,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_div,← mul_sum]
  rw [show (∑ i, z (D.2 i)) = ∑ p, (D.1 p : ℂ) * z p from (rationalDraws_spec a K w m).2 z, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Entrywise error in the rational table suffices for the actual list of
chosen occurrences, for every component and every common unread contraction. -/
theorem rational_selection {U Y : Type} [Fintype U] [Nonempty U] [Fintype Y]
    (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) {μ : Y → ℝ} {f : P → U → Y → ℂ}
    {m : ℕ} {γ δ : ℝ} (hw : ∀ p, 0 ≤ (w p : ℝ)) (hw1 : ∑ p, (w p : ℝ) = 1)
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hf : ∀ p u y, ‖f p u y‖ ≤ 1)
    (hγ : 0 ≤ γ) (he : ∀ p q, |(K p q : ℝ) - gram μ f p q| ≤ γ)
    (hm : 0 < m) (hδ : 0 ≤ δ) (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2) (u : U) (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1) :
    let D := (rationalDraws a K w m).2
    ‖mix (uniform m) (fun j => mix μ (fun y => f (D j) u y * g y)) -
      mix (fun p => (w p : ℝ)) (fun p => mix μ (fun y => f p u y * g y))‖ ≤ δ := by
  dsimp only
  rw [rationalDraws_mix a K w m (fun p => mix μ (fun y => f p u y * g y))]
  exact ((rationalDraws_spec a K w m).1.compress hw hw1 hμ hμ1 hf hγ he hm hδ size prec).2 u g hg

end ThresholdCounting
