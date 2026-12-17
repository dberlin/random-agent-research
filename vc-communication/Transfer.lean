module

public import Area

@[expose] public section

namespace VC
open Finset
noncomputable section
variable {X Y : Type} [DecidableEq Y] {q δ K D L : ℝ}

/-- One-scale covering numbers, not a hypothesis about protocols or correlation.
    Use inverse fourth-power radii so that the geometric sum has ratio 1/2. -/
def Nets (Q : Test X Y) (K D : ℝ) : Prop :=
  ∀ (A : Finset X) (B : Finset Y) (j : ℕ), ∃ p : Finset Y → Finset Y,
    (∀ r ∈ A.image Q, p r ∈ A.image Q) ∧
    (((A.image Q).image p).card : ℝ) ≤ K * ((2:ℝ)^j) ^ D ∧
    ∀ r ∈ A.image Q, ∀ W : Finset Y, W ⊆ B →
      (W ⊆ r \ p r ∨ W ⊆ p r \ r) → (W.card : ℝ) ≤ B.card / ((2:ℝ)^(j+1)) ^ (4:ℝ)

structure Rates (q δ K D : ℝ) : Prop where
  q0 : 0 ≤ q
  d0 : 0 ≤ δ
  total : q + δ = 1
  decay : D * δ = 1
  k1 : 1 ≤ K
  D1 : 1 ≤ D

theorem full_scale (H : Rates q δ K D) (A : Finset X) (n : ℕ) (h : n ≤ A.card) :
    (n : ℝ) ≤ K * ((2:ℝ)^A.card) ^ D := by
  have f : (A.card : ℝ) < 2 ^ A.card := by exact_mod_cast (Nat.lt_two_pow_self (n := A.card))
  have a := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 ^ A.card by exact one_le_pow₀ (by norm_num)) H.D1
  rw [Real.rpow_one] at a
  exact (Nat.cast_le.mpr h).trans ((f.le.trans a).trans (le_mul_of_one_le_left (by positivity) H.k1))

/-- Successively coarsen the row set. At each stage the representatives
    are actual rows of Q, so the next coarsening uses the same net theorem. -/
theorem chain (h : Rates q δ K D) {Q : Test X Y} (net : Nets Q K D)
    {f : X → Y → ℝ} (hf : Bound f q L) (hl : 0 ≤ L) :
    Bound (mask Q f) q (4 * K ^ δ * L) := by
  intro A B
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one h.k1
  let T := 2 * L * (cost q A B * K ^ δ)
  have ht : 0 ≤ T := by unfold T cost; positivity
  have aux (j : ℕ) (R : Test X Y) (sub : A.image R ⊆ A.image Q)
      (card : ((A.image R).card : ℝ) ≤ K * ((2:ℝ)^j) ^ D) :
      |rect A B (mask R f)| ≤ T * (2 - 1 / (2:ℝ)^j) := by
    induction j generalizing R with
    | zero =>
      have base := step hf hl h.q0 h.d0 h.total h.decay hk
        (show (0:ℝ) < 2^0 by norm_num) A B R (fun _ => ∅) card
        (fun _ _ W hw _ => by simpa using (show (W.card : ℝ) ≤ B.card by exact_mod_cast card_le_card hw))
      have z : rect A B (mask (fun _ => ∅) f) = 0 := by simp [rect, mask]
      rw [show (fun _ : Finset Y => (∅ : Finset Y)) ∘ R = (fun _ => ∅) from rfl, z, sub_zero] at base
      unfold T
      convert base using 1; ring
    | succ j ih =>
      obtain ⟨p, hp, hc, he⟩ := net A B j
      have sub' : A.image (p ∘ R) ⊆ A.image Q := by
        intro r hr
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
        exact hp _ (sub (mem_image_of_mem _ hx))
      have card' : ((A.image (p ∘ R)).card : ℝ) ≤ K * ((2:ℝ)^j) ^ D := by
        rw [← image_image]
        exact (Nat.cast_le.mpr (card_le_card (image_mono p sub))).trans hc
      have st := step hf hl h.q0 h.d0 h.total h.decay hk (show 0 < (2:ℝ)^(j+1) by positivity) A B R p card
        (fun r hr => he r (sub hr))
      have prev := ih (p ∘ R) sub' card'
      have diff := (abs_sub_abs_le_abs_sub (rect A B (mask R f)) (rect A B (mask (p ∘ R) f))).trans st
      refine (sub_le_iff_le_add.mp diff).trans ((add_le_add le_rfl prev).trans_eq ?_)
      unfold T
      rw [pow_succ]
      ring
  have final := aux A.card Q (Subset.refl _) (full_scale h A _ card_image_le)
  refine final.trans ?_
  calc
    _ ≤ T * 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ht
    _ = _ := by unfold T; ring

/-- Depth-indexed adaptive comparison tree. Children are unrestricted and may
    use different tests. A leaf has a real payoff controlled in absolute value. -/
inductive Tree (X Y : Type) [DecidableEq Y] (K D : ℝ) : ℕ → Type where
  | leaf (v : ℝ) (hv : |v| ≤ 1) : Tree X Y K D 0
  | fork {m : ℕ} (Q : Test X Y) (net : Nets Q K D)
      (yes no : Tree X Y K D m) : Tree X Y K D (m+1)

def Tree.eval {m : ℕ} (t : Tree X Y K D m) (x : X) (y : Y) : ℝ :=
  match t with
  | .leaf v _ => v
  | .fork Q _ yes no => if y ∈ Q x then yes.eval x y else no.eval x y

theorem transfer (h : Rates q δ K D) {f : X → Y → ℝ} (hf : Bound f q L) (hl : 0 ≤ L)
    {m : ℕ} (t : Tree X Y K D m) :
    Bound (fun x y => f x y * t.eval x y) q ((1 + 8 * K ^ δ)^m * L) := by
  induction t with
  | leaf v hv =>
    intro A B
    simp only [Tree.eval, rect, ← sum_mul, pow_zero, one_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (hf A B)
  | @fork m Q nq yes no iy ino =>
    intro A B
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one h.k1
    have hl' : 0 ≤ (1 + 8 * K ^ δ)^m * L := by positivity
    have eq : rect A B (fun x y => f x y * (Tree.fork Q nq yes no).eval x y) =
        rect A B (mask Q (fun x y => f x y * yes.eval x y)) +
        rect A B (fun x y => f x y * no.eval x y) -
        rect A B (mask Q (fun x y => f x y * no.eval x y)) := by
      simp only [rect, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ Q x <;> simp [mask, Tree.eval, hy]
    rw [eq]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
    refine (add_le_add (add_le_add (chain h nq iy hl' A B) (ino A B)) (chain h nq ino hl' A B)).trans_eq ?_
    rw [pow_succ]; ring

end
end VC
