module

public import PachRefineLightFiber
public import PachRefineSampleLists

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix MeasureTheory WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  {P : ∀ i, Pack (X i) (p i) r} {ρ : ∀ i, (P i).I → ℝ}
  {s : Fin d → ℝ} {a b t α U : ℝ}
  {Q : ∀ i : Fin d, Set (ShiftSpace i)} {H B : Fin d → ℝ}
  {A : ∀ i, (P i).I → Set (EuclideanSpace ℝ (Fin d))}

structure Sampling (P : ∀ i, Pack (X i) (p i) r) (s : Fin d → ℝ) (a b t α : ℝ)
    (Q : ∀ i : Fin d, Set (ShiftSpace i)) (H : Fin d → ℝ)
    (A : ∀ i, (P i).I → Set (EuclideanSpace ℝ (Fin d))) where
  draw : ∀ (J : (∀ l, Ω l)) (i : Fin d), Selected (matrix (capRescale X s) J) i (capRescale X s i)
    (p i) (Q i) a b α t (H i) (A i) (fun l => (P i).ν l (J i))

namespace Sampling
variable (S : Sampling P s a b t α Q H A)

def risk (J : (∀ l, Ω l)) (i : Fin d) := (S.draw J i).μ.real (lightEvent (matrix (capRescale X s) J)
  i (capRescale X s i) (p i) (Q i) (S.draw J i).body a b α)

lemma risk_sum (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1) (mix : law ρ)
    (hd : ∀ J, (matrix (capRescale X s) J).det ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α)
    (low : U^2 ≤ capZ (packMix P ρ) (capRescale X s) 2)
    (hq : ∀ i, IsCompact (Q i)) (box : ∀ i z, z ∈ Q i → lightBox i a b (lightPad i z))
    (compact : ∀ i l, IsCompact (A i l)) (convex : ∀ i l, Convex ℝ (A i l)) (zero : ∀ i l, 0 ∈ A i l)
    (hn : ∀ i, 0 ≤ H i) (bn : ∀ i, 0 ≤ B i) (density : ∀ i l j, (P i).ν l j ≤ B i*p i j)
    (cost : ∀ i l, 2*d*√((d:ℝ)^12)*B i*H i*((d:ℝ)*(α*volume.real (A i l))) ≤ U) (i : Fin d) :
    (2*d:ℝ)*(∑ J, capWeight (packMix P ρ) (capRescale X s) 2 J*S.risk J i) ≤
      capZ (packMix P ρ) (capRescale X s) 2 := by
  refine integrate_fiber i (hp i) (hs i) (fun l => (packMix_sub P mix l).1)
    (fun l => (packMix_sub P mix l).2) low (fun J => S.risk J i) ?_
  intro J
  exact masked_fiber J (P i).mask (s i) (v:=capRescale X s) (fun _ => rfl) (mix.1 i) (mix.2 i)
    (P i).nn (hp i) hα hd ha hb (box i) (hq i) (compact i) (convex i) (zero i)
    (by positivity) (bn i) (hn i) (density i) (fun K => S.risk K i) (fun _ => measureReal_nonneg)
    (fun K => (S.draw K i).charge) (cost i)

end Sampling
end PachSelection.Refine
