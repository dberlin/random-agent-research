module

public import WDrop
public import WCalculus

@[expose] public section

/-! Consequences of rigidity. The argument does not require the constant
matrix to be an identity or even to have high rank. -/
namespace WeakRank
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {m r D : ℕ} {A : Matrix (Fin m) (Fin m) K}
  {p : Poly K m r}

/-- Syzygies in the range needed by degree descent. -/
def RigidThrough (K : Type*) [Field K] (m r : ℕ) : Prop :=
  ∀ {d : ℕ}, d < r → ∀ q : Ix m → Poly K m r, (∀ a, (q a).IsHomogeneous d) →
    ∑ a, q a * gram K r a.1 a.2 = 0 → Koszul r d q

theorem degree_drop (h : RigidThrough K m r) (hlo : 2 ≤ D) (hhi : D ≤ r+1)
    (hp : NS A r D p) (hd : p.totalDegree < D) : NS A r (D-1) p := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2, by omega⟩
  have hr : 1 ≤ r := by omega
  obtain ⟨q,hq,rfl⟩ := hp
  have hk := h (d := d) (by omega) (fun a => homogeneousComponent d (q a))
    (fun a => homogeneousComponent_isHomogeneous d (q a)) (Drop.top_relation A hr q hq hd)
  exact Drop.lower A q (fun a => Drop.coefficient A hr a (q a) (hq a)) hk hr

theorem descend_to (h : RigidThrough K m r) {d : ℕ} (hlo : 1 ≤ d) (hd : d ≤ D)
    (hhi : D ≤ r+1) (hp : NS A r D p) (hdeg : p.totalDegree ≤ d) : NS A r d p := by
  induction D, hd using Nat.le_induction with
  | base => exact hp
  | succ n hn ih =>
    exact ih (by omega) (degree_drop h (by omega) hhi hp (by omega))

theorem pc_static (h : RigidThrough K m r) (hr : 1 ≤ r) :
    PC A r (r+1) p ↔ NS A r (r+1) p := by
  refine ⟨fun hp => ?_, NS.toPC⟩
  induction hp with
  | zero => exact NS.zero _ _ _
  | ax i j ha => exact NS.ax i j ha
  | add _ _ ih iq => exact ih.add iq
  | smul c _ ih => exact ih.smul c
  | mulX v _ hd ih =>
    have hn : NS A r r _ := degree_drop h (by omega) le_rfl ih hd
    exact hn.mulX v

theorem NS.one_bound (hr : 1 ≤ r) (hp : NS A r 1 p) : p = 0 := by
  obtain ⟨q,hq,rfl⟩ := hp
  refine sum_eq_zero fun a _ => ?_
  by_contra hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  have hd := hq a
  rw [totalDegree_mul_of_isDomain h₁ h₂,Drop.degree A hr] at hd
  omega

theorem nonrefutation (h : RigidThrough K m r) (A : Matrix (Fin m) (Fin m) K)
    (hr : 1 ≤ r) (hD : D < r+2) : ¬ PC A r D 1 := by
  intro hp
  have hs := (pc_static h hr).mp (hp.mono (show D ≤ r+1 by omega))
  have h₁ := descend_to h (d := 1) le_rfl (by omega) le_rfl hs (by simp)
  exact one_ne_zero (NS.one_bound hr h₁)

end
end WeakRank
