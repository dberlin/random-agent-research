module

public import PromiseCodeDecode
public import PromiseCodeProbes

import all PromiseCodeConstruction

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

private theorem field_decoder {B : Type} {g : Promise (Cube B)} {η K : ℝ}
    {d a m k q : ℕ} (H : Hints g m k q η) (R : Polynomial ℝ)
    (deg : R.natDegree ≤ 2*(2*(2*d))*a)
    (good : ∀ t u : ℝ, 1/(m:ℝ) ≤ t → t ≤ 1 → |u-t| ≤ η →
      |t^(2*(2*d))*R.eval u-1| ≤ 1/6)
    (kn : 0 ≤ K) (cap : ∀ {A I : Type} [Fintype I] [Nonempty I] (c : A → Cube I)
      (x : I → Cube B) (i : A), |R.eval (useHint H c x i)| ≤ K)
    (F : Type) [_root_.Field F] [Fintype F]
    (size : ⌈12 * (d:ℝ) * K⌉₊ + d^2 + d + 1 ≤ Fintype.card F) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : Promise (Cube I)),
      udeg (ordinary I) f (1/3) = d ∧
      udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) ≤
        q + (2*(2*d)*k + 2*(2*(2*d))*a) := by
  let δ := (d:ℝ)/Fintype.card F
  have pos : (0:ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have large : d < Fintype.card F := by omega
  have cheap : δ < 1 := (div_lt_one pos).mpr (Nat.cast_lt.mpr large)
  have small : δ*K*2 ≤ 1/6 := by
    have room : 12 * (d:ℝ) * K ≤ Fintype.card F := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    unfold δ
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [room]
  have paid : Fintype.card (Message F d) * δ^(2*d) ≤ 1 := by
    unfold δ Message
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact budget d pos (by exact_mod_cast (show d^2 ≤ Fintype.card F by omega))
  let c := encode (K:=F) (d:=d)
  let l := testZero (secret (K:=F) (d:=d))
  have coh : ∀ u v, u ≠ v → |corr (word c u) (word c v)| ≤ δ := coherence
  have lo := hard (K:=F) d (injective cheap coh)
  have hi := exact_outer (K:=F) large l
  have cost := decoded (r:=2*d) H c l R good (by unfold δ; positivity) kn small coh paid (cap c)
  exact ⟨Index F,inferInstance,inferInstance,outer c l,le_antisymm hi lo,
    cost.trans (Nat.add_le_add_left (Nat.add_le_add_left deg _) _)⟩

/-- Order of choices: first the degree parameters, then the tolerance η,
then the hint alphabet and all of its actual costs, and only last the prime. -/
theorem sharp_decoder {d a m : ℕ} (hd : 0 < d) (hm : 0 < m) (fit : 64*m ≤ a^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {B : Type} [Fintype B] {g : Promise (Cube B)} {k q : ℕ},
      Hints g m k q η → ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : Promise (Cube I)),
        udeg (ordinary I) f (1/3) = d ∧
        udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) ≤
          q + (2*(2*d)*k + 2*(2*(2*d))*a) := by
  obtain ⟨R,η,hη,deg,good⟩ := precise_gate (r:=2*d) (by positivity) hm fit
  refine ⟨η,hη,?_⟩
  intro B fin g k q H
  obtain ⟨K,kn,cap⟩ := hint_price H R
  obtain ⟨p,size,prime⟩ := Nat.exists_infinite_primes (⌈12 * (d:ℝ) * K⌉₊ + d^2 + d + 1)
  let fact : Fact (Nat.Prime p) := ⟨prime⟩
  apply field_decoder (d:=d) (a:=a) H R deg good kn cap (ZMod p)
  rw [ZMod.card]
  exact size

end PartialComposition.Unbounded.PromiseCode
