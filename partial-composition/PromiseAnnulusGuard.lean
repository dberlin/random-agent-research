module

public import PromiseAnnulusPeak
public import PromiseGuardOuter
public import PromiseGuardMeans

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Unbounded.PromiseCode Weighted

variable {G L : ℕ} {J : Fin G → Type} {I A : Type} [∀ i, Fintype (J i)] [Fintype I] [Fintype A]

/-- Only the external code data: in particular no polynomial or peak hypothesis. -/
structure Input (J : Fin G → Type) (I A : Type) [∀ i, Fintype (J i)] [Fintype I] [Fintype A]
    (L : ℕ) where
  main : ∀ i, A → Cube (J i)
  aux : A → Cube I
  label : A → Bool
  B : ℕ
  n : ℕ
  size : Fintype.card A = 2^n
  price : 8*n ≤ B*L
  main_coh : ∀ i a b, a ≠ b → |corr (word (main i) a) (word (main i) b)| ≤
    PromiseGuard.radius B (dyadic i)
  aux_coh : ∀ a b, a ≠ b → |corr (word aux a) (word aux b)| ≤ 1/10

def Input.frame (C : Input J I A L) {w D d target e}
    (z : Annular (dyadic (G := G)) w L D d target e) : Frame J I A (d+2) where
  main := C.main
  aux := C.aux
  label := C.label
  v := dyadic
  B := C.B
  L := L
  n := C.n
  P := z.P
  pos := by omega
  size := C.size
  price := C.price
  order := fun α h => (z.low α h).le
  main_coh := C.main_coh
  aux_coh := C.aux_coh
  mass := mass_extra _ z.mass
  cubeBound := fun t h => (z.unit t h).trans (by norm_num)

variable [∀ i, Nonempty (J i)] [Nonempty I]

/-- An ordinary-degree witness after physical substitution. The signs may
come from arbitrary total or partial inner functions satisfying the margin. -/
theorem majority_guard (h : Good G) (small : rate G ≤ 1/100)
    (C : Input J I A (threshold G (4^G))) {K : Wire J I → Type}
    [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] (g : ∀ j, Promise (Cube (K j)))
    (main : ∀ i j x b, g (.inl ⟨i,j⟩) x = some b → 1/(dyadic i:ℝ) ≤ sgn b * average x)
    (aux : ∀ j x b, g (.inr j) x = some b → average x = sgn b) :
    ∃ z : lowerSeries G, degree (blocks K) (composition (C.frame z).only g) ≤ 48*(4^G+2) := by
  obtain ⟨z⟩ := lower_exists h
  refine ⟨z,(C.frame z).blocks_degree g ?_ main aux ?_⟩
  · intro α ha
    have l : ∑ i, α i ≤ 8*4^G := by simpa using z.high α ha
    exact l.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  intro t unit high
  have a := z.near t unit
  rw [lower_profile h high] at a
  exact le_trans (by norm_num) (uniform_plateau a small)

/-- The widened legal region survives without changing the Taylor grid or
asking the guard to preserve a peak merely at one special vector. -/
theorem weighted_guard (h : Good G) (small : rate G ≤ 1/100)
    (C : Input J I A (threshold 1 (4^G))) (k : ℕ) :
    ∃ z : upperSeries G, ∃ p : Cube (Wire J I) → ℝ,
      Budget (cost (fun i => k*dyadic i)) bit (32*(4^G+2)+2*(k*(10*4^G))) p ∧
      (∀ x, |p x| ≤ 1) ∧ ∀ x b, (C.frame z).outer (fun t => ∀ i, 1/(2*(G:ℝ)) ≤ t i) x = some b →
        1/3 ≤ sgn b * p x := by
  obtain ⟨z⟩ := upper_exists h
  refine ⟨z,(C.frame z).outer_witness _ ?_ ?_⟩
  · intro α ha
    simp only [Nat.mul_assoc,← mul_sum]
    exact Nat.mul_le_mul_left _ (z.high α ha)
  intro t unit high
  have a := z.near t unit
  rw [upper_profile h high] at a
  exact le_trans (by norm_num) (uniform_plateau a small)

end PartialComposition.PromiseGuard.Annulus
