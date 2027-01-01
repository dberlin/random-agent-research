module

public import PromiseMajoritySeparation

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus ParityReset Unbounded Unbounded.PromiseCode
variable {G : ℕ}

/-- Actual occupied dyadic prices on the final outer wires. Repetitions
are included; there is no distinct-price assumption on the votes. -/
def bins (G : ℕ) := univ.image (fun a => Nat.log 2 (actual (amplified G) a))

lemma few_bins (h : Good G) : (bins G).card ≤ G := by
  suffices sub : bins G ⊆ Finset.range G by simpa using card_le_card sub
  intro n hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp hn
  rw [mem_range]
  have e : actual (amplified G) a ≤ model (Main G) (Aux G) a.2 := (inner_cost a.2).2
  apply Nat.log_lt_of_lt_pow' h.pos.ne'
  apply lt_of_le_of_lt e
  cases a.2 with
  | inl p => exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) p.1.isLt
  | inr _ => exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) h.pos.ne'

lemma many_bins (h : Good G) : G ≤ 7*(bins G).card := by
  let chooseWire (i : Fin G) : Fin (copies G) × Wires G :=
    (⟨0,pow_pos (arity_pos h) _⟩,.inl ⟨i,⟨0,by positivity⟩⟩)
  let priceAt (i) := actual (amplified G) (chooseWire i)
  let bin (i) := Nat.log 2 (priceAt i)
  have upper (i : Fin G) : bin i ≤ i.val := by
    have e : priceAt i ≤ 2^i.val := (inner_cost (chooseWire i).2).2
    exact (Nat.log_mono_right e).trans_eq (Nat.log_pow (by decide) _)
  have lower (i : Fin G) : i.val < bin i + 7 := by
    have l : 2^i.val ≤ 36*priceAt i := (inner_cost (chooseWire i).2).1
    have e : 2^i.val < 2^(bin i+7) := by
      calc
        _ ≤ 36*priceAt i := l
        _ ≤ 64*priceAt i := Nat.mul_le_mul_right _ (by decide)
        _ < 64*2^(bin i+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
        _ = 2^(bin i+7) := by rw [show (64:ℕ)=2^6 by decide,← pow_add,Nat.add_comm 6,Nat.add_assoc]
    exact lt_of_not_ge fun bad => e.not_ge (Nat.pow_le_pow_right (by decide) bad)
  let tag (i : Fin G) : Fin 7 × ↥(bins G) :=
    (⟨i.val-bin i,by have := lower i; omega⟩,⟨bin i,mem_image.mpr ⟨chooseWire i,mem_univ _,rfl⟩⟩)
  have inj : Function.Injective tag := by
    intro i j e
    have a : i.val-bin i = j.val-bin j := congrArg (fun x => x.1.val) e
    have b : bin i = bin j := congrArg (fun x => x.2.val) e
    apply Fin.ext
    have := upper i
    have := upper j
    omega
  simpa using Fintype.card_le_of_injective tag inj

theorem occupied (h : Good G) (small : rate G ≤ 1/100) (C : Code G) :
    G ≤ 7*(bins G).card ∧ (bins G).card ≤ G ∧
      (bins G).card*C.finalD ≤ constant*C.finalW :=
  ⟨many_bins h,few_bins h,(Nat.mul_le_mul_right _ (few_bins h)).trans (C.actual_ratio h small)⟩

end PartialComposition.MajoritySeed
