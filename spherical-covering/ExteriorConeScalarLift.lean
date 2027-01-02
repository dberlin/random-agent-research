module

public import ExteriorConeHomogeneousLift
public import ExteriorConeFiniteSeeds

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Hermite

def Model.ofFunctions (a x : ℝ) (p q y : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Model where
  p k := hermite a x (p k)
  q k := hermite a x (q k)
  y k := hermite a x (y k)
  g := hermite a x g

def scalarYRow (τ u T : ℝ) (p q y : ℕ → ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (1+((k:ℝ)-1)*τ)*(y (k+1) z + z*q (k+1) z) - (k:ℝ)*u*p (k-1) z - T^k

def scalarQRow (τ u T : ℝ) (p q : ℕ → ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  (1+(m:ℝ)*τ)*(1-τ*z^2)*q (m+2) z - (1-τ)*(T-u*z)*p m z -
    (m:ℝ)*(τ*T^2+u^2-2*τ*u*T*z)*q m z - T^m*(u-τ*T*z)

variable {a x : ℝ} {p q y : ℕ → ℝ → ℝ}

private lemma hermite_const (hne : x ≠ a) (c : ℝ) : hermite a x (fun _ => c) = const c := by
  simp [hermite, diffAt, const, hne]

lemma hermite_scalarYRow (hne : x ≠ a) (hp : ∀ k, DifferentiableAt ℝ (p k) a)
    (hq : ∀ k, DifferentiableAt ℝ (q k) a) (hy : ∀ k, DifferentiableAt ℝ (y k) a)
    (τ u T : ℝ) (k : ℕ) :
    hermite a x (scalarYRow τ u T p q y k) =
      yRow τ u a x (fun i => hermite a x (p i)) (fun i => hermite a x (q i))
        (fun i => hermite a x (y i)) k - const (T^k) := by
  unfold scalarYRow yRow
  simp (disch := fun_prop) only [hermite_sub hne, hermite_scale hne, hermite_add hne,
    hermite_timesX hne, hermite_const hne]

lemma hermite_scalarQRow (hne : x ≠ a) (hp : ∀ k, DifferentiableAt ℝ (p k) a)
    (hq : ∀ k, DifferentiableAt ℝ (q k) a) (τ u T : ℝ) (m : ℕ) :
    hermite a x (scalarQRow τ u T p q m) =
      qRow τ u T a x (fun i => hermite a x (p i)) (fun i => hermite a x (q i)) m -
        T^m • (const u - (τ*T) • timesX a x (const 1)) := by
  have he : scalarQRow τ u T p q m = fun z =>
      (1+(m:ℝ)*τ)*(q (m+2) z - τ*(z*(z*q (m+2) z))) -
        ((1-τ)*(T*p m z - u*(z*p m z)) +
          (m:ℝ)*((τ*T^2+u^2)*q m z - (2*τ*u*T)*(z*q m z))) -
        T^m*(u-(τ*T)*(z*1)) := by
    funext z
    unfold scalarQRow
    ring
  rw [he]
  unfold qRow radial
  simp (disch := fun_prop) only [hermite_sub hne, hermite_scale hne, hermite_add hne,
    hermite_timesX hne, hermite_const hne]

theorem Model.finiteTest_of_functions {s : Strip} {n : ℕ} {K T : ℝ} {g : ℝ → ℝ}
    (hne : x ≠ a) (hp : ∀ k, DifferentiableAt ℝ (p k) a)
    (hq : ∀ k, DifferentiableAt ℝ (q k) a) (hy : ∀ k, DifferentiableAt ℝ (y k) a)
    (seedP : (Horner.M n a x - hermite a x (p 0)).norm ≤ 0.99/10^14)
    (seedQ : (Horner.N n a x - hermite a x (q 1)).norm ≤ 0.99/10^14)
    (guide : (Horner.G n a x - hermite a x g).norm ≤ 0.99/10^14)
    (exactP : ∀ k ≤ degree s, ∀ z, p (k+1) z = T*q (k+1) z + (√K/n)*y (k+1) z)
    (rowY : ∀ k ≤ degree s, (hermite a x (scalarYRow (1/n) (√K/n) T p q y k)).norm ≤ 1/10^14)
    (rowQ : ∀ m < degree s, (hermite a x (scalarQRow (1/n) (√K/n) T p q m)).norm ≤ 1/10^14)
    (safe : (ofFunctions a x p q y g).Safe s n K T a x) :
    (ofFunctions a x p q y g).FiniteTest s n K T a x := by
  refine ⟨seedP, seedQ, guide, ?_, ?_, ?_, safe⟩
  · intro k hk
    dsimp only [ofFunctions]
    rw [funext (exactP k hk), hermite_add hne ((hq _).const_mul _) ((hy _).const_mul _),
      hermite_scale hne (hq _), hermite_scale hne (hy _)]
  · intro k hk
    have h := rowY k hk
    rw [hermite_scalarYRow hne hp hq hy] at h
    exact h
  · intro m hm
    have h := rowQ m hm
    rw [hermite_scalarQRow hne hp hq] at h
    exact h

end SphericalCovering.AngularLoss.Exterior.C16.Cone
