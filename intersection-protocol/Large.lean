import CoreTree
import Recovery

/-! Theorem 10: the exact-recovery tree may be run outside the large-label
promise. Joint verification is required before accepting its answer. -/
namespace IntersectionProtocol.Layer
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A uniform polynomial bound on the explicit finite alphabet calculation. -/
theorem recoveryBits_le (H L : ℕ) (hh : 0 < H) :
    recoveryBits H L ≤ 600000000 * H^2 * (L+1)^2 := by
  have h1 : 10*H+1 ≤ 11*H := by omega
  have h2 : 1 + 8*H*(L+1) + 1 + (L+3) ≤ 14*H^2*(L+1) := by
    have hu : 1 ≤ H^2 := by exact Nat.one_le_pow _ _ hh
    have hl : H ≤ H^2 := by nlinarith
    have hu' := Nat.mul_le_mul_right (L+1) hu
    have hl' := Nat.mul_le_mul_right (L+1) hl
    nlinarith
  have sketch : Buckets.bits (10*H+1) L ≤ Buckets.bits (11*H) L := by
    unfold Buckets.bits Buckets.rows Buckets.width
    gcongr
  have p : prefixBits H L ≤ 200000000*H^2*(L+1) := by
    unfold prefixBits
    refine le_trans (b := 14*H^2*(L+1) + Buckets.bits (11*H) L) (by omega) ?_
    unfold Buckets.bits Buckets.rows Buckets.width
    ring_nf
    omega
  exact (Nat.mul_le_mul_left (3*(L+1)) p).trans_eq (by ring)

/-- All gaps. Only the labels with `2q|S| > g` have a frequency restriction. -/
theorem large_protocol (P : Finset (Finset α)) (col : Finset α → Bool) (k g h : ℕ)
    (hg : Fintype.card α = 2*k+g) (hh : 0 < h)
    (freq : ∀ x, (P.filter (fun S => g < 2*Core.order P col k g*S.card ∧ x ∈ S)).card ≤ h) :
    let q := Core.order P col k g
    let L := Nat.clog 2 P.card
    ∃ t : Tree (Finset α) (Finset α) Bool,
      t.depth ≤ 2*(L+1)*Core.bits q L + 2 + recoveryBits (h*(q+1)) L ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = col (x ∩ y) := by
  intro q L
  let Q := P.filter (fun S => g < 2*q*S.card)
  have load : Loads Q id g h (h*(q+1)) := by
    refine ⟨hh, Nat.le_mul_of_pos_right _ (Nat.succ_pos _), fun _ _ => subset_rfl, ?_, ?_⟩
    · intro x _
      unfold Q
      rw [filter_filter]
      exact freq x
    · intro S hs _
      have sz : g < 2*q*S.card := (mem_filter.mp hs).2
      calc _ ≤ h * (2*q*S.card + S.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right sz.le _)
        _ ≤ 2 * (h*(q+1)) * (id S).card := by simp only [id_eq]; nlinarith [Nat.zero_le (h*S.card)]
  obtain ⟨t, ht, he⟩ := load.recover k hg
  have dt : t.depth ≤ recoveryBits (h*(q+1)) L := by
    have le : Nat.clog 2 Q.card ≤ L := Nat.clog_le_of_le_pow ((card_filter_le _ _).trans
      (Nat.le_pow_clog one_lt_two _))
    refine ht.trans ?_
    unfold recoveryBits prefixBits Buckets.bits Buckets.rows
    gcongr
  obtain ⟨core, dc, ec⟩ := Core.protocol P col k g ∅
  let c := 2*(L+1)*Core.bits q L
  let F := fun x y : Finset α => col (x ∩ y)
  have fallback : Can c (fun x y => inputs k P x y ∧ x ∩ y ∉ Q) F := by
    refine ⟨core, dc, fun x y h => ec x y h.1.1 h.1.2.2 (empty_subset _) ?_⟩
    rw [sdiff_empty, card_empty, add_zero]
    exact le_of_not_gt (fun hgt => h.2 (mem_filter.mpr ⟨h.1.2.2, hgt⟩))
  have final : Can (c+2+recoveryBits (h*(q+1)) L) (inputs k P) F := by
    refine Can.follow t _ dt ?_
    intro Z
    have eq (x y) (hd : inputs k P x y) (hz : t.eval x y = Z) (hl : x ∩ y ∈ Q) :
        Z = x ∩ y := hz.symm.trans (he x y hd.1 hd.2.1 hl)
    by_cases hz : Z ∈ Q
    · refine Can.ask false (Z ⊆ ·) (Can.ask true (Z ⊆ ·) ?_ ?_) ?_
      · refine Can.constant (col Z) fun x y h => congrArg col (eq x y h.1.1.1 h.1.1.2 ?_)
        refine mem_filter.mpr ⟨h.1.1.1.2.2, ?_⟩
        exact lt_of_lt_of_le (mem_filter.mp hz).2 (Nat.mul_le_mul_left _ (card_le_card
          (subset_inter (show Z ⊆ x from h.1.2) (show Z ⊆ y from h.2))))
      · exact fallback.mono le_rfl fun x y h => ⟨h.1.1.1, fun hq => h.2
          ((eq x y h.1.1.1 h.1.1.2 hq).le.trans inter_subset_right)⟩
      · exact fallback.mono (by omega) fun x y h => ⟨h.1.1, fun hq => h.2
          ((eq x y h.1.1 h.1.2 hq).le.trans inter_subset_left)⟩
    · exact fallback.mono (by omega) fun x y h => ⟨h.1, fun hq => hz ((eq x y h.1 h.2 hq).symm ▸ hq)⟩
  obtain ⟨u, du, eu⟩ := final
  exact ⟨u, du, fun x y hx hy hz => eu x y ⟨hx, hy, hz⟩⟩
end IntersectionProtocol.Layer
