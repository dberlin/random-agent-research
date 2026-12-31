module
public import MixedCertifiedScore
public import MixedSketchInput

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ParityScope
variable {n d : ℕ} {J : Type} (P : MixedInput (Fin n) Unit (fun _ => J) d)
  (D U : Unit → ℕ) (j : ℕ) (u : Fin n → Bool) (l : ℕ)

/-- Both copies retain the original multiplier and final-score width.
    Weight slices are integral with absolute range at most 2j+l+1. -/
def lift (a : Unit → ℕ) (w : ℕ) : Slot → ℕ
  | .left | .right => a ()
  | .low | .high => w

private theorem copy_dvd (hd : P.ClearsAt D) (c : Bool) (t)
    (ht : t ∈ (double P j u l).par (cpSlot c)) : t.2.den ∣ D () := by
  rw [dPar_cp] at ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact hd.parity () s hs

theorem clears (hd : P.ClearsAt D) : (double P j u l).ClearsAt (lift D 1) := by
  constructor
  · intro i
    cases i <;> first | exact hd.pos () | exact Nat.zero_lt_one
  · intro i a r
    cases i with
    | left => exact hd.table () a (assignEquiv (emInl n) (P.tab () a).scope r)
    | right => exact hd.table () a (assignEquiv (emMix n j) (P.tab () a).scope r)
    | low | high => simp only [double_tab, dTab, unitT, lift]; split <;> simp
  · intro i
    cases i with
    | left | right => exact hd.threshold ()
    | low => simp [dThr,lift]
    | high =>
      change ((l:ℚ)+1).den ∣ 1
      rw [← Nat.cast_add_one,Rat.den_natCast]
  · intro i t ht
    cases i with
    | left => exact copy_dvd P D j u l hd false t ht
    | right => exact copy_dvd P D j u l hd true t ht
    | low | high => simp [dPar] at ht

variable [Fintype J]

theorem copy_total (hd : P.ClearsAt D) (x : Bits (Pair n)) (c : Bool) :
    (double P j u l).totalAt dOrder (lift D 1) x (cpSlot c) =
      P.totalAt ordUnit D (x ∘ cpEm j c) () := by
  apply Int.cast_injective (α:=ℚ)
  rw [totalAt_cast _ _ _ (clears P D j u l hd), totalAt_cast _ _ _ hd, dThr_cp, dStrict_cp]
  cases c with
  | false => rw [cpSlot,double_total_left]; rfl
  | true => rw [cpSlot,double_total_right]; rfl

private theorem weight (hd : P.ClearsAt D) (x : Bits (Pair n)) (s : Slot)
    (hs : s = .low ∨ s = .high) :
    ((double P j u l).totalAt dOrder (lift D 1) x s).natAbs ≤ 2*j+l+1 := by
  let w := if s = .low then l else l+1
  have slot : (lift D 1 s = 1) ∧ (double P j u l).thr s = (w:ℚ) ∧ (double P j u l).strict s = false := by
    rcases hs with rfl | rfl <;> simp [w, lift, dThr, dStrict]
  have eq : (double P j u l).totalAt dOrder (lift D 1) x s = (Hn j u x:ℤ) - w := by
    apply Int.cast_injective (α:=ℚ)
    rw [totalAt_cast _ _ _ (clears P D j u l hd), double_total_weight _ _ _ _ _ _ hs,
      slot.1,slot.2.1,slot.2.2]
    simp
  rw [eq]
  have := Hn_le j u x
  unfold w
  split <;> omega

theorem range (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U) :
    (double P j u l).RangeAt dOrder (lift D 1) (lift U (2*j+l+1)) := by
  intro x s
  cases s with
  | left => exact (congrArg Int.natAbs (copy_total P D j u l hd x false)).trans_le (hu _ ())
  | right => exact (congrArg Int.natAbs (copy_total P D j u l hd x true)).trans_le (hu _ ())
  | low => exact weight P D j u l hd x .low (.inl rfl)
  | high => exact weight P D j u l hd x .high (.inr rfl)

end ThresholdCounting.Mixed.CertifiedDouble
