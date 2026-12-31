module

public import ObservedJoint
import all ObservedPrices
import all GuardCertifiedLoop

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed.Bank
open Finset ProductPanel ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.Gcost

private theorem passes {n t T H m v a b d : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ T) (hh : 1 ≤ H)
    (cap : T ≤ n^11+t) (hv : v ≤ T) (hm : m ≤ (H*T)^10)
    (price : a+b ≤ H^650 * T^((familyExponent+1)*2^d)) :
    CertifiedRows.outer H v m + a + b ≤ H^650 * (n+t)^(12*((familyExponent+2)*2^d)) := by
  have lo := Nat.le_mul_of_pos_left T hh
  have hi : H ≤ H*T := Nat.le_mul_of_pos_right _ (by omega)
  have outer := CertifiedRows.outer_cost (hb.trans lo) hi lo (hv.trans lo) hm
  have extra : CertifiedRows.outer H v m ≤ H^650*T^128 := by
    exact (Nat.le_add_left ..).trans (outer.trans
      (CertifiedRows.widen_product (m:=650) (p:=128) hh (by omega) (by decide) (by decide)))
  have sum := Query.include_family hb (by decide : 128 ≤ familyExponent+1) price extra
  rw [Nat.add_assoc,Nat.add_comm (CertifiedRows.outer H v m)]
  exact sum.trans (Nat.mul_le_mul_left _ (phase hn le_rfl (Nat.pow_le_pow_left cap _)))

variable {F : Type} {K : F → Type} {d v : ℕ} [Fintype F] [Nonempty F]
    [∀ f, Fintype (K f)] (B : Bank K d v) (L E : ∀ f, B.Mat f)

/-- Charge dictionary retrieval outside the per-circuit time. Only the
list-price term is amplified by the scope exponent. -/
theorem charge (h : B.Valid L E) {m a b : ℕ} (hm : m = familyLen K B.ε)
    (fee : a+b ≤ (Fintype.card F)^650 * (B.fullSize L E)^((familyExponent+1)*2^d)) :
    CertifiedRows.outer (Fintype.card F) v m + a + b ≤
      (Fintype.card F)^650 * (B.size+B.overhead L)^(12*((familyExponent+2)*2^d)) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have hs : 2 ≤ B.size := by
    refine le_trans ?_ (le_sup (f:=fun f => (B.gate f).size) (mem_univ f₀))
    unfold Input.size circuitSize
    omega
  let H := Fintype.card F
  let T := B.fullSize L E
  have pay (f : F) := budget_each (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ B.μ B.pos (h f₀).one f
  have data := pay f₀
  have hv : v ≤ T := by simpa only [Fintype.card_fin] using data.cols
  have ht : 2 ≤ T := data.two
  have hp : 1 ≤ H := Fintype.card_pos
  have step : T ≤ H*T := Nat.le_mul_of_pos_left _ hp
  have pk : Families.patterns K ≤ H*T := Finset.sup_le fun f _ => (pay f).patterns.trans step
  have rounds : m ≤ (H*T)^10 := hm.le.trans
    (family_length (ht.trans step) pk (Nat.le_mul_of_pos_right _ (by omega)) B.pos (data.prec.trans step))
  exact passes hs ht hp (B.fullSize_le L E h) hv rounds fee

end ThresholdCounting.Recover.Observed.Bank
