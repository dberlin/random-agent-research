module

public import RankBias
public import RankRelabel

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart GraphWitness

universe u
variable {k : ℕ} {F : Type u} {X : Type*} [Field F] [Fintype X]

def zeros [Fintype F] (T : Tensor k X F) :=
  ∑ z : Inputs k X F, if ∀ a, Weight.value (fun b y => T (insertSelector y b)) z a = 0
    then 1 else (0:ℕ)

/-- Chen–Ye v2, Theorem 1.1 in integer threshold form. The probability
that the contraction in all ordinary slots is zero is at least `q^(-n)`.
The tensor has no missing entries; no graph or completion occurs here. -/
def Analytic (A : ℕ → ℕ) (X : Type*) [Fintype X] : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ), 1 ≤ k → ∀ (T : Tensor k X F) (n : ℕ),
    Fintype.card (Inputs k X F) ≤ Fintype.card F ^ n * zeros T → Cost T (A (k+1) * n)

theorem padded (B : Box k X) (T : Tensor k X F) (z : Inputs k X F) (a : X) :
    Weight.value (fun b y => pad B T (insertSelector y b)) z a =
    if a ∈ B none then part univ T (restrictTo B z) (fun _ => a) else 0 := by
  rw [part_full]
  unfold Weight.value
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro y _
  by_cases e : Accepts B (insertSelector y a)
  · have h : a ∈ B none := e none
    have q (i : Fin k) : restrictTo B z i (y i) = z i (y i) := ite_eq_left (e (some i))
    simp only [pad,e,h,↓reduceIte,q]
  · simp only [pad,e,↓reduceIte,zero_mul]
    split
    next h =>
      have miss : ∃ i, y i ∉ B (some i) := by
        by_contra! ok; apply e; rintro (_|i); exact h; exact ok i
      obtain ⟨i,hi⟩ := miss
      rw [prod_eq_zero (mem_univ i) (by simp [restrictTo,clip,hi]),mul_zero]
    next => rfl

theorem zeros_pad [Fintype F] (B : Box k X) (T : Tensor k X F) : hits B univ T = zeros (pad B T) := by
  apply sum_congr rfl
  intro z _
  have iff : vanish B univ T z ↔ ∀ a, Weight.value (fun b y => pad B T (insertSelector y b)) z a = 0 := by
    simp only [padded,ite_eq_right_iff]
    rfl
  simp only [iff]

theorem Light.fit [Fintype F] {A : ℕ → ℕ} (cy : Analytic.{u} A X) (hk : 1 ≤ k)
    {B : Box k X} {t : List (Fin k)} {T : Tensor k X F} {n : ℕ}
    (h : Light B t T n) (nd : t.Nodup) (all : t.toFinset = univ) :
    Fits T B (A (k+1) * (2*n)) := by
  have ne : t ≠ [] := by
    intro e; rw [e,List.toFinset_nil] at all
    have eq := congrArg Finset.card all
    simp at eq; omega
  have b := h.bias B t T n nd ne
  rw [all,zeros_pad] at b
  exact ⟨_,cy F k hk _ _ b,fun _ hx => ite_eq_left hx⟩

end PartitionRank.Release
end
