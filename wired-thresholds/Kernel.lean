import Power
import RowLaw

/-! # Information sets and the constrained first difference -/
namespace WiredThresholds
open Finset Real
open scoped BigOperators ComplexConjugate
noncomputable section

variable {Y L : Type} [Fintype Y] [DecidableEq Y]

/-- Eliminate one equation at a time. A pivot costs at most one coordinate
on which the shift must agree with its uniform seed. -/
theorem information_set (A : Bits Y →+ Bits L) (s : Finset L) :
    ∃ (φ : Bits Y →+ Bits Y) (I : Finset Y),
      Fintype.card Y ≤ I.card + s.card ∧ (∀ x i, i ∈ I → φ x i = x i) ∧
      ∀ x l, l ∈ s → A (φ x) l = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨AddMonoidHom.id _, univ, by simp⟩
  | @insert l s hl ih =>
    obtain ⟨φ, I, hc, hi, hz⟩ := ih
    by_cases h : ∀ x, A (φ x) l = 0
    · refine ⟨φ, I, by rw [card_insert_of_notMem hl]; omega, hi, ?_⟩
      intro x k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact h x
      · exact hz x k hk
    have hp : ∃ i, ∃ z : ZMod 2, A (φ (Pi.single i z)) l ≠ 0 := by
      by_contra! hn
      apply h
      intro x
      have hx : x = ∑ i, Pi.single i (x i) := by
        funext j
        simp [Pi.single_apply]
      rw [hx, map_sum, map_sum]
      simp [hn]
    obtain ⟨i, z, hp⟩ := hp
    have hp' : A (φ (Pi.single i z)) l = 1 := by
      revert hp
      generalize A (φ (Pi.single i z)) l = v
      exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) v
    let v := φ (Pi.single i z)
    let ψ : Bits Y →+ Bits Y := AddMonoidHom.mk' (fun x => φ x + A (φ x) l • v) (by
      intro x y
      simp only [map_add, Pi.add_apply, add_smul]
      abel)
    have map (a : ZMod 2) : A (a • v) = a • A v := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl <;> simp
    refine ⟨ψ, I.erase i, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hl]
      have := card_le_card (show I ⊆ insert i (I.erase i) by
        intro j hj; by_cases he : j = i <;> simp [he, hj])
      have := card_insert_le i (I.erase i)
      omega
    · intro x j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      change (φ x + A (φ x) l • v) j = _
      simp [v, hi _ j hj, hne]
    · intro x k hk
      change A (φ x + A (φ x) l • v) k = _
      rw [map_add, map, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hk with rfl|hk
      · rw [show A v k = 1 from hp', mul_one]
        exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
      · simp [v, hz _ k hk]

private def slope (h z : ZMod 2) : ℂ :=
  ZMod.stdAddChar (N := 5) ((z.val : ZMod 5) - ((z + h).val : ZMod 5))

def fifthGap : ℝ := 1 - ‖𝔼 z, slope 1 z‖

theorem fifthGap_pos : 0 < fifthGap := by
  have ne : slope 1 0 ≠ slope 1 1 := by
    intro he
    unfold slope at he
    have := ZMod.injective_stdAddChar (N := 5) he
    exact (by decide : ¬(((0 : ZMod 2).val : ZMod 5) - ((0:ZMod 2) + 1).val =
      ((1 : ZMod 2).val : ZMod 5) - ((1:ZMod 2) + 1).val)) this
  have hnorm (z : ZMod 2) : ‖slope 1 z‖ = 1 := by unfold slope; rw [AddChar.norm_apply]
  have gap := norm_add_lt_of_not_sameRay (x := slope 1 0) (y := slope 1 1)
    (fun h => ne (h.eq_of_norm_eq (by rw [hnorm, hnorm])))
  rw [hnorm, hnorm] at gap
  have hu : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [fifthGap, sub_pos, Fintype.expect_eq_sum_div_card, hu, sum_pair (by decide : (0:ZMod 2) ≠ 1),
    ZMod.card, norm_div]
  norm_num
  linarith

lemma fifthGap_le : fifthGap ≤ 1 := sub_le_self _ (norm_nonneg _)

private lemma slope_pow (h z : ZMod 2) : slope h z ^ 6 = slope h z := by
  unfold slope
  generalize (z.val : ZMod 5) - ((z + h).val : ZMod 5) = a
  have hh : a + a + a + a + a + a = a :=
    (show ∀ b : ZMod 5, b + b + b + b + b + b = b by decide) a
  have eq := congrArg (ZMod.stdAddChar (N := 5)) hh
  simp only [AddChar.map_add_eq_mul] at eq
  convert eq using 1
  ring

private lemma weight_diff (h x : Bits Y) :
    diff (fun y => ZMod.stdAddChar (weight y)) h x = ∏ i, slope (h i) (x i) := by
  have char (s : Finset Y) (f : Y → ZMod 5) : ZMod.stdAddChar (∑ i ∈ s, f i) =
      ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
  simp only [diff, slope, ← char, sum_sub_distrib, weight, Pi.add_apply]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- Decay after a single kernel difference. Uniformity of the seed on `S`
is used directly in a generating function, with no exceptional tail. -/
theorem kernel_decay {T : Type} [Fintype T] (φ : Bits Y →+ Bits Y)
    (w : Bits Y → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (hinv : ∀ x h, w (x + φ h) = w x)
    (S : Finset Y) (hs : ∀ x i, i ∈ S → φ x i = x i)
    (r : ℕ) (F : T → Bits Y → ℂ) (hF : ∀ t u, F t u ^ 6 = 1)
    (hl : ∀ t, LocalOn S r (F t)) :
    ‖𝔼 u, w u * (ZMod.stdAddChar (weight u) * ∏ t, F t u)‖ ≤
      exp (-(fifthGap * S.card / (4 * 384 ^ r))) := by
  have hδ' : fifthGap / 384 ^ r ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact fifthGap_le.trans (one_le_pow₀ (by norm_num))
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le (by decide : 2 ≠ (0:ℕ))).mp
  refine (sketch_square φ w _ hw hinv).trans ?_
  calc
    _ ≤ 𝔼 h : Bits Y, (1 - fifthGap / 384 ^ r) ^ (S.filter (fun i => h i = 1)).card := by
      refine expect_le_expect fun h _ => ?_
      let D (t : T) := diff (F t) (φ h)
      let η (i : Y) := slope (φ h i)
      have eq (u : Bits Y) : diff (fun y => ZMod.stdAddChar (weight y) * ∏ t, F t y) (φ h) u =
          (∏ i, η i (u i)) * (∏ t, D t u) := by
        unfold η D
        rw [← weight_diff]
        simp only [diff, map_mul, map_prod, prod_mul_distrib]
        ring
      simp_rw [eq]
      apply sixth_power_decay r _ η D fifthGap fifthGap_le
      · intro i z; unfold η slope; rw [AddChar.norm_apply]
      · exact fun _ _ => slope_pow _ _
      · intro i hi
        obtain ⟨his, he⟩ := mem_filter.mp hi
        unfold η
        rw [hs h i his, he, fifthGap]
        linarith
      · intro t u
        unfold D
        rw [diff, mul_pow, ← map_pow, hF, hF, map_one, one_mul]
      · intro t
        obtain ⟨M, hm, he⟩ := hl t
        refine ⟨M, (card_le_card (inter_subset_inter (Subset.refl _) (filter_subset _ _))).trans hm,
          fun u v huv => ?_⟩
        unfold D diff
        rw [he u v huv, he (u + φ h) (v + φ h) (fun i hi => by simp [huv i hi])]
    _ = (1 - fifthGap / 384 ^ r / 2) ^ S.card := by
      rw [mean_filter_power S 1, ZMod.card, Nat.cast_ofNat]
    _ ≤ exp (-(fifthGap / 384 ^ r / 2)) ^ S.card := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [add_one_le_exp (-(fifthGap / 384 ^ r / 2))]
    _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring

end
end WiredThresholds
