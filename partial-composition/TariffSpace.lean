module

public import TariffCache

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead
variable {N t : ℕ} {l : List ℕ}

lemma slots_cubic (large : 16 ≤ depth N) (h : Fits N l) :
    weight (bits N) l ≤ 2^27*N^3 := by
  have n := base_size large
  cases l with
  | nil =>
    have : 0 < N := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons t l =>
    have d : degree (bits N) (t::l) ≤ N := power_bound large h
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (alphabet_bound large h.tail.2)) d).trans_eq
      (by ring)

lemma slots_squared (large : 16 ≤ depth N) (h : Fits N l) :
    groups N * (2^weightBits (bits N) l)^2 ≤ 2^labels N := by
  have bound : 2^51*groups N ≤ N := (scale large).1
  have eight : 8 ≤ N := (by decide : 8 ≤ 2^51).trans (base_size large)
  rw [← weight_dyadic]
  calc
    _ ≤ groups N * (2^27*N^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (slots_cubic large h) 2)
    _ = ((2^51*groups N)*8)*N^6 := by ring
    _ ≤ (N*N)*N^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul bound eight)
    _ = N^8 := by ring
    _ ≤ _ := label_bound N

lemma paths (large : 16 ≤ depth N) : groups N^(plan N).length ≤ N := (Sweep.bit_scale large).2.2

lemma plan_fits (large : 16 ≤ depth N) : (plan N).length ≤ groups N := by
  have two : 2 ≤ groups N := (by decide : 2 ≤ 128).trans (group_bound large).2.1
  have a := (Nat.pow_le_pow_left two (plan N).length).trans (paths large)
  have b := (a.trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)).trans (label_bound N)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b).trans (valid large).le

lemma widths (large : 16 ≤ depth N) (fit : Fits N (t::l)) :
    labels N ≤ groups N ∧ weightBits (bits N) l ≤ labels N ∧
      2*t+24+bits N ≤ labels N ∧ N < 2^groups N := by
  obtain ⟨a,k,_⟩ := group_bound large
  have n := base_size large
  have slot := slots_bound large fit.tail.1
  rw [weight_dyadic] at slot
  have sn := slot.trans ((Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 6 ≤ 8)).trans
    (label_bound N))
  have lim := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp sn
  have room : 2^(2*t+24+bits N) ≤ 2^labels N := by
    have ga : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
    calc
      _ = groups N * alphabet t := by rw [groups,alphabet,← pow_add]; congr 1; omega
      _ ≤ N * (2^24 * N^2) := Nat.mul_le_mul ga (alphabet_bound large fit.tail.2)
      _ ≤ N * (N * N^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = N^4 := by ring
      _ ≤ N^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := label_bound N
  exact ⟨by omega,lim,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp room,
    ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end PartialComposition.Secret.Linear.ParityPrice.Tariff
