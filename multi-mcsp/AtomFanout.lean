module

public import AtomPrefix

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms.Schedule
open Exec Finset

/-- Compare a variable power with a budget by saturating at s+1, so an
    unsuccessful trial cannot hide an operation on a huge integer. -/
lemma clipped_code {X : Type} {Γ : X → Env} {s a h : X → ℕ}
    (hs : N Γ s) (ha : N Γ a) (hh : N Γ h) (pos : ∀ x, 1 ≤ a x) :
    N Γ (fun x => min (a x ^ h x) (s x+1)) := by
  have cap := hs.add (N.const 1)
  refine iterate_code hh cap (fun x i => min (a x^i) (s x+1)) ?_
    (fun _ _ _ => min_le_right ..) ?_
  · exact (N.const 1).congr fun x => by simp
  intro Y ρ f i under _ old
  have prod := old.mul (under.lift ha)
  have limit := under.lift cap
  refine (((prod.le limit).ite prod limit)).congr fun y => ?_
  trans min (min (a (f y)^i y) (s (f y)+1) * a (f y)) (s (f y)+1)
  · split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm
  rw [pow_succ]
  rcases le_total (a (f y)^i y) (s (f y)+1) with small|big
  · rw [min_eq_left small]
  rw [min_eq_right big,min_eq_right (Nat.le_mul_of_pos_right _ (pos (f y))),
    min_eq_right (big.trans (Nat.le_mul_of_pos_right _ (pos (f y))))]

/-- Count exactly the positive integers with (10h)-th power at most s. -/
def cap (s : ℕ) := ((univ : Finset (Fin s)).filter fun i => (i.val+1)^(10*height s) ≤ s).card

lemma cap_le (s : ℕ) : cap s ≤ s := (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma cap_iff {s : ℕ} (h : 0 < height s) (d : ℕ) : d ≤ cap s ↔ d^(10*height s) ≤ s := by
  have e : 0 < 10*height s := by omega
  constructor
  · intro le
    by_contra! high
    have low : cap s ≤ d-1 := by
      refine le_trans (card_le_card (t:=(univ : Finset (Fin s)).filter fun i => i.val < d-1) ?_) ?_
      · intro i hi
        have lt : i.val+1 < d := lt_of_not_ge fun bad =>
          high.not_ge ((Nat.pow_le_pow_left bad _).trans (mem_filter.mp hi).2)
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      rw [Fin.card_filter_val_lt]; omega
    have z : d = 0 := by omega
    rw [z,zero_pow e.ne'] at high
    omega
  intro ok
  have ds : d ≤ s := (Nat.le_self_pow e.ne' d).trans ok
  have sub : (univ : Finset (Fin s)).filter (fun i => i.val < d) ⊆
      univ.filter (fun i : Fin s => (i.val+1)^(10*height s) ≤ s) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(Nat.pow_le_pow_left (mem_filter.mp hi).2 _).trans ok⟩
  refine le_trans ?_ (card_le_card sub)
  rw [Fin.card_filter_val_lt]; omega

lemma cap_code {X : Type} {Γ : X → Env} {s : X → ℕ} (hs : N Γ s) :
    N Γ (fun x => cap (s x)) := by
  have i := (N.idx Γ s).add (N.const 1)
  have pow := clipped_code (hs.up s) i (((N.const 10).mul (height_code hs)).up s) (fun _ => Nat.succ_pos _)
  refine (hs.count (fun x j => (j.val+1)^(10*height (s x)) ≤ s x) ?_).congr ?_
  · exact (pow.le (hs.up s)).congr fun y => by rw [min_le_iff]; omega
  · intro x
    apply congrArg Finset.card
    ext i
    simp

end Multi.UnorderedGap.Atoms.Schedule
