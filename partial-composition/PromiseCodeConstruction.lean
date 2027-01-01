module

public import PromiseCodeTensor
public import PromiseCodeCoherence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {d L : ℕ} {γ K : ℝ}

private lemma budget (d : ℕ) {q : ℝ} (pos : 0 < q) (enough : (d:ℝ)^2 ≤ q) :
    q^d * (d/q)^(2*d) ≤ 1 := by
  rw [pow_mul,← mul_pow]
  apply pow_le_one₀ (by positivity)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,sq q]
  exact mul_le_mul_of_nonneg_left enough pos.le

private lemma field_bound {B : Type} [Fintype B] {g : Promise (Cube B)} (score : Score g γ)
    (G : Gate γ (2*d) L K) (F : Type) [_root_.Field F] [Fintype F]
    (size : ⌈12 * (d:ℝ) * K⌉₊ + d^2 + d + 1 ≤ Fintype.card F) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)), d ≤ udeg (ordinary I) f (1/3) ∧
      udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) ≤ Fintype.card B + L := by
  let δ := (d:ℝ)/Fintype.card F
  have pos : (0:ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have cheap : δ < 1 := by
    apply (div_lt_one pos).mpr
    exact_mod_cast (show d < Fintype.card F by omega)
  have small : δ*K*2 ≤ 1/6 := by
    have room : 12 * (d:ℝ) * K ≤ Fintype.card F := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by omega))
    unfold δ
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [room]
  have paid : Fintype.card (Message F d) * δ^(2*d) ≤ 1 := by
    unfold δ Message
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact budget d pos (by exact_mod_cast (show d^2 ≤ Fintype.card F by omega))
  let c := encode (K:=F) (d:=d)
  let l := testZero (secret (K:=F) (d:=d))
  have coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ := coherence
  have inj : Function.Injective c := injective cheap coh
  have lo := hard (K:=F) d inj
  have hi := code_bound c l G coh (by unfold δ; positivity) small paid score
  exact ⟨Index F,inferInstance,outer c l,lo,hi⟩

/-- Choose the prime *after* the gate. One exact sign factor now suffices,
and the outer arity, not the composed polynomial degree, pays for its size. -/
theorem construct {B : Type} [Fintype B] {g : Promise (Cube B)} (score : Score g γ)
    (G : Gate γ (2*d) L K) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)), d ≤ udeg (ordinary I) f (1/3) ∧
      udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) ≤ Fintype.card B + L := by
  obtain ⟨q,size,prime⟩ := Nat.exists_infinite_primes (⌈12 * (d:ℝ) * K⌉₊ + d^2 + d + 1)
  let fact : Fact (Nat.Prime q) := ⟨prime⟩
  apply field_bound score G (ZMod q)
  rw [ZMod.card]
  exact size

end PartialComposition.Unbounded.PromiseCode
