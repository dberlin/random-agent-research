module

public import WorstForcing

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset ParityPrice
open scoped Classical
variable {N : ℕ} {X : Board N} {l : List ℕ}

/-- A is the product of the actual local minima (`exact_local`). -/
def product (X : Board N) : List ℕ → ℕ
  | [] => 1
  | _::l => product X l * amount X l

def gain (N : ℕ) : ℝ := 1 + 1/(10*(groups N:ℝ))

def count (enabled : Bool) (l : List ℕ) := if enabled then l.length-1 else l.length-2

private lemma split_count (enabled : Bool) (t : ℕ) (l : List ℕ) :
    count enabled (t::l) = count true l + (if enabled = true ∧ l ≠ [] then 1 else 0) := by
  cases enabled <;> cases l <;> simp [count]

lemma multiplier (h : Separated X) (r : Room N l) (enabled : Bool) :
    gain N ^ (if enabled = true ∧ l ≠ [] then (1:ℕ) else 0) * amount X l ≤ factor X enabled l := by
  unfold factor extra
  split
  · have g : 0 < (groups N:ℝ) := by unfold groups; positivity
    rw [pow_one,gain,add_mul,one_mul,one_div,inv_mul_eq_div]
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [(counts h r).2]
  simp

/-- Every projection determining the color must pay for all h local
    prices, and a strict extra factor for each of the h-2 internal ones. -/
theorem lower (large : 16 ≤ depth N) (h : Separated X) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) (P : Place N l → Moves) (w : Place N l → ℝ)
    (enabled : Bool) (C : ℝ) (hc : 0 < C) (pr : ∀ p, Profile l enabled C (w p) (P p))
    (det : Forces h l P) :
    gain N ^ count enabled l * product X l * C ≤ ∑ p ∈ sites N l, w p := by
  induction l generalizing enabled C with
  | nil =>
    have bound : C ≤ w () := by
      by_contra! bad
      obtain ⟨a,move⟩ := (pr ()).cheap bad
      apply Bool.false_ne_true
      refine det false true ?_
      rintro ⟨⟩
      refine ⟨true,false,a,?_,move⟩
      change (0:ℕ) ^^^ 1 = 1
      decide
    let W : Unit → ℝ := w
    change _ ≤ ∑ p ∈ ({()} : Finset Unit), W p
    rw [sum_singleton]
    simpa [count,product] using bound
  | cons t l ih =>
    have r := label_room large fit.tail.1 chain.tail
    let f := factor X enabled l
    have hf : 0 < f := (factor_limits h r enabled).1
    have q := ih fit.tail.1 chain.tail (fun p => parent X l (fun j => P (p,j)))
      (fun p => ∑ j, w (p,j)) true (f*C) (mul_pos hf hc)
      (fun p => step h r hc (fun j => pr (p,j))) (force_parent h r det)
    let W : Place N l × Group N → ℝ := w
    have sum_eq : (∑ p ∈ sites N l ×ˢ (univ : Finset (Group N)), W p) =
        ∑ p ∈ sites N l, ∑ j, W (p,j) := by rw [sum_product]
    refine le_trans ?_ (q.trans_eq sum_eq.symm)
    rw [split_count,pow_add,product,Nat.cast_mul]
    have gp : 0 ≤ gain N := by unfold gain; positivity
    have u := mul_le_mul_of_nonneg_left (multiplier h r enabled)
      (show 0 ≤ gain N ^ count true l * (product X l:ℝ) * C by positivity)
    unfold f
    linarith only [u]

end PartialComposition.Secret.Linear.Worst
