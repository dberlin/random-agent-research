module

public import PlanarPolar

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set MeasureTheory

/-- Support endpoint atoms as well as absolutely continuous laws. Neither
color is required to split at the other color's cut. -/
structure Thirds (μ ν : Measure Plane) (p : Plane) (θ : ℤ → ℝ) : Prop where
  period : ∀ i, θ (i+3) = θ i + 2*π
  ordered : ∀ i, θ i ≤ θ (i+1)
  left : ∀ i, 1/3 ≤ μ.real (sector p (θ i) (θ (i+1)))
  right : ∀ i, 1/3 ≤ ν.real (sector p (θ i+π) (θ (i+1)+π))

def Split (μ : Measure Plane) (p : Plane) (a t b : ℝ) :=
  t ∈ Icc a b ∧ 1/6 ≤ μ.real (sector p a t) ∧ 1/6 ≤ μ.real (sector p t b)

lemma Split.period {μ : Measure Plane} {p : Plane} {a b t : ℝ} (h : Split μ p a t b) (k : ℤ) :
    Split μ p (a+k*(2*π)) (t+k*(2*π)) (b+k*(2*π)) := by
  rw [Split,sector_period,sector_period]
  exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,h.2⟩

lemma shift_three {θ : ℤ → ℝ} (period : ∀ i, θ (i+3) = θ i+2*π) (i k : ℤ) :
    θ (i+3*k) = θ i+k*(2*π) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i+3*(↑n+1) = i+3*(n:ℤ)+3 by ring,period,ih]
    push_cast; ring
  | pred n ih =>
    have h := period (i+3*(-↑n-1))
    rw [show i+3*(-↑n-1)+3 = i+3*(-↑n) by ring,ih] at h
    push_cast at h ⊢
    linarith only [h]

/-- Complete a choice on representatives to a choice on all lifted
indices, with a full turn for each three steps. -/
lemma periodic_splits {μ : Measure Plane} {p : Plane} {θ : ℤ → ℝ}
    (period : ∀ i, θ (i+3) = θ i+2*π) (c : ℝ)
    (h : ∀ i, ∃ t, Split μ p (θ i+c) t (θ (i+1)+c)) :
    ∃ α : ℤ → ℝ, (∀ i, α (i+3) = α i+2*π) ∧
      ∀ i, Split μ p (θ i+c) (α i+c) (θ (i+1)+c) := by
  choose f hf using h
  let α (i : ℤ) := f (i%3)-c+((i/3:ℤ):ℝ)*(2*π)
  refine ⟨α,?_,?_⟩
  · intro i
    unfold α
    rw [show (i+3)%3 = i%3 by omega,show (i+3)/3 = i/3+1 by omega]
    push_cast; ring
  · intro i
    have h₁ := shift_three period (i%3) (i/3)
    have h₂ := shift_three period (i%3+1) (i/3)
    rw [show i%3+3*(i/3) = i by omega] at h₁
    rw [show i%3+1+3*(i/3) = i+1 by omega] at h₂
    have he := (hf (i%3)).period (i/3)
    rw [h₁,h₂,show α i+c = f (i%3)+((i/3:ℤ):ℝ)*(2*π) by unfold α; ring,
      add_right_comm (θ (i%3)),add_right_comm (θ (i%3+1))]
    exact he

def walkCut (θ : ℤ → ℝ) (i : ℤ) (j : Fin 6) := θ (i-j.val) + j.val*π

def walkSwap (j : Fin 6) : Bool := decide (j.val%2 ≠ 0)

/-- Both mass requirements and the order of the first two cuts hold
even on a step later discarded because its last sector is backward. -/
theorem walk_row {p : Plane} {μ ν : Measure Plane} {θ α β : ℤ → ℝ}
    (ha : ∀ k, Split μ p (θ k) (α k) (θ (k+1)))
    (hb : ∀ k, Split ν p (θ k+π) (β k+π) (θ (k+1)+π)) (i : ℤ) (j : Fin 6) :
    let a := nextStart α β i j
    let d := walkCut θ i j
    let b := endpoint α β i j.val
    a ≤ d ∧ d ≤ b ∧ 1/6 ≤ μ.real (first p a d b (walkSwap j)) ∧
      1/6 ≤ ν.real (first p a d b (!(walkSwap j))) := by
  let k := i-(j.val:ℤ)
  let m : ℤ := ↑(j.val/2)
  have hp : i-((j.val+1:ℕ):ℤ) = k-1 := by unfold k; omega
  have hα := ha (k-1)
  have hβ := hb (k-1)
  rw [sub_add_cancel] at hα hβ
  by_cases h : j.val%2 = 0
  · have he : (j.val:ℝ) = 2*(m:ℝ) := by unfold m; exact_mod_cast (show j.val=2*(j.val/2) by omega)
    have h₁ : nextStart α β i j = α (k-1)+m*(2*π) := by
      rw [nextStart,endpoint,ite_eq_right (show ¬(j.val+1)%2=0 by omega),hp,Nat.cast_add,
        Nat.cast_one,he]; ring
    have h₂ : walkCut θ i j = θ k+m*(2*π) := by rw [walkCut,he]; unfold k; ring
    have h₃ : endpoint α β i j.val = β k+m*(2*π) := by
      rw [endpoint,ite_eq_left h,he]; unfold k; ring
    have h₄ := hα.period m
    have h₅ := (hb k).period m
    have hs : walkSwap j = false := by simp [walkSwap,h]
    simp only [h₁,h₂,h₃,hs,first,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨h₄.1.2,by linarith only [h₅.1.1],h₄.2.2,?_⟩
    rw [add_right_comm (θ k),add_right_comm (β k)]; exact h₅.2.1
  · have he : (j.val:ℝ) = 2*(m:ℝ)+1 := by
      unfold m; exact_mod_cast (show j.val=2*(j.val/2)+1 by omega)
    have h₁ : nextStart α β i j = β (k-1)+π+m*(2*π) := by
      rw [nextStart,endpoint,ite_eq_left (show (j.val+1)%2=0 by omega),hp,Nat.cast_add,
        Nat.cast_one,he]; ring
    have h₂ : walkCut θ i j = θ k+π+m*(2*π) := by rw [walkCut,he]; unfold k; ring
    have h₃ : endpoint α β i j.val = α k+π+m*(2*π) := by
      rw [endpoint,ite_eq_right h,he]; unfold k; ring
    have h₄ := hβ.period m
    have h₅ := (ha k).period (m+1)
    have hs : walkSwap j = true := by simp [walkSwap,h]
    simp only [h₁,h₂,h₃,hs,first,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨h₄.1.2,by linarith only [(ha k).1.1],?_,h₄.2.2⟩
    rw [show θ k+π+m*(2*π)+π = θ k+((m+1:ℤ):ℝ)*(2*π) by push_cast; ring,
      show α k+π+m*(2*π)+π = α k+((m+1:ℤ):ℝ)*(2*π) by push_cast; ring]
    exact h₅.2.1

end PachSelection.OppositeThirds
