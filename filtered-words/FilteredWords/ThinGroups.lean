module

public import FilteredWords.ThinSpec
public import FilteredWords.MomentsProb

@[expose] public section

/-! # Bands, groups and the slot coin of the rank sampler (note §2, second paragraph)

Positions `k : Fin N` of the list of all records in layer order carry a layer index `lay k`
(numbered from `0`; it is nondecreasing along the positions). The note's layer is `lay k + 1`; the
band of `k` is `t = ⌊log₂ (lay k + 1)⌋`, i.e. the note's band `b ≤ i < 2b` with `b = 2^t`. Within a
band the records are cut consecutively into groups of `a = 2^(t - κ) = max 1 (b / K)` records
(`K = 2^κ`); group number `g` of band `t` occupies the positions `off t + g a, …, off t + g a + a - 1`
(the last group may be short: the missing slots are nulls). The group reads the coin coordinate
`off t + g a` (the position of its first record, a number `< N ≤ n`) and selects the slot
`(ω (off t + g a)) mod a`; `a ∣ 2^n` makes the slot uniform. Distinct groups read distinct
coordinates, hence are independent. -/

namespace FilteredWords

open Finset

section Groups

variable {N : ℕ} (lay : Fin N → ℕ) (κ : ℕ)

/-- Band of a position: `⌊log₂ (lay k + 1)⌋`. -/
def thBand (k : Fin N) : ℕ := Nat.log 2 (lay k + 1)

/-- Group size of a position: `2^(t - κ) = max 1 (2^t / 2^κ)`. -/
def thSize (k : Fin N) : ℕ := 2 ^ (thBand lay k - κ)

/-- Number of positions in bands `< t` (start of band `t`). -/
def thOff (t : ℕ) : ℕ := (univ.filter (fun j : Fin N => lay j + 1 < 2 ^ t)).card

/-- Position relative to the start of the band. -/
def thRel (k : Fin N) : ℕ := k.val - thOff lay (thBand lay k)

/-- Number of the group within its band. -/
def thIdx (k : Fin N) : ℕ := thRel lay k / thSize lay κ k

/-- Coin coordinate read by the group of a position (position of the group's first slot). -/
def thHead (k : Fin N) : ℕ := thOff lay (thBand lay k) + thIdx lay κ k * thSize lay κ k

/-- Slot of a position within its group. -/
def thSlot (k : Fin N) : ℕ := thRel lay k % thSize lay κ k

/-- Reading coordinate `j` of the coin (`0` outside the range, never used). -/
def thRd {n : ℕ} (ω : Coin n) (j : ℕ) : ℕ := if h : j < n then (ω ⟨j, h⟩).val else 0

/-- Position `k` is the selected slot of its group. -/
def thSel {n : ℕ} (ω : Coin n) (k : Fin N) : Prop :=
  thRd ω (thHead lay κ k) % thSize lay κ k = thSlot lay κ k

instance {n : ℕ} (ω : Coin n) : DecidablePred (thSel lay κ ω) := fun k => by
  unfold thSel; infer_instance

variable {lay κ}

lemma thSize_pos (k : Fin N) : 0 < thSize lay κ k := by unfold thSize; positivity

/-- The group size is the note's `a = max 1 (b / K)` with `b = 2^t`, `K = 2^κ`. -/
lemma thSize_eq_max (k : Fin N) : thSize lay κ k = max 1 (2 ^ thBand lay k / 2 ^ κ) := by
  unfold thSize
  by_cases hb : thBand lay k ≤ κ
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero]
    refine (max_eq_left (Nat.div_le_of_le_mul ?_)).symm
    rw [mul_one]
    exact Nat.pow_le_pow_right (by norm_num) hb
  · rw [Nat.pow_div (by omega) (by norm_num)]
    exact (max_eq_right Nat.one_le_two_pow).symm

lemma thOff_mono {t t' : ℕ} (h : t ≤ t') : thOff lay t ≤ thOff lay t' := by
  unfold thOff
  refine card_le_card (fun j hj => ?_)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) h)

variable (hmono : Monotone lay)
include hmono

lemma thOff_le (k : Fin N) : thOff lay (thBand lay k) ≤ k.val := by
  unfold thOff
  have hsub : univ.filter (fun j : Fin N => lay j + 1 < 2 ^ thBand lay k) ⊆ Iio k := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have h2 : 2 ^ thBand lay k ≤ lay k + 1 := Nat.pow_log_le_self 2 (by omega)
    rw [mem_Iio]
    by_contra hcon
    have := hmono (not_lt.1 hcon)
    omega
  exact (card_le_card hsub).trans (by simp)

lemma lt_thOff_succ (k : Fin N) : k.val < thOff lay (thBand lay k + 1) := by
  unfold thOff
  have hsub : Iic k ⊆ univ.filter (fun j : Fin N => lay j + 1 < 2 ^ (thBand lay k + 1)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and]
    have h2 : lay k + 1 < 2 ^ (thBand lay k).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have := hmono (mem_Iic.1 hj)
    exact lt_of_le_of_lt (by omega) h2
  have := card_le_card hsub
  simp only [Fin.card_Iic] at this
  omega

lemma thHead_le (k : Fin N) : thHead lay κ k ≤ k.val := by
  have h1 := thOff_le hmono k
  have h2 : thIdx lay κ k * thSize lay κ k ≤ thRel lay k := Nat.div_mul_le_self _ _
  unfold thHead
  unfold thRel at h2
  omega

lemma thBand_eq_of_thHead_eq {k k' : Fin N} (h : thHead lay κ k = thHead lay κ k') :
    thBand lay k = thBand lay k' := by
  have key : ∀ k k' : Fin N, thBand lay k < thBand lay k' →
      thHead lay κ k < thHead lay κ k' := by
    intro k k' hlt
    have h1 := thHead_le (κ := κ) hmono k
    have h2 := lt_thOff_succ hmono k
    have h3 := thOff_mono (lay := lay) (by omega : thBand lay k + 1 ≤ thBand lay k')
    have h4 : thOff lay (thBand lay k') ≤ thHead lay κ k' := by unfold thHead; omega
    omega
  rcases lt_trichotomy (thBand lay k) (thBand lay k') with hlt | heq | hgt
  · exact absurd h (key k k' hlt).ne
  · exact heq
  · exact absurd h (key k' k hgt).ne'

lemma eq_of_thSel {n : ℕ} {ω : Coin n} {k k' : Fin N} (hk : thSel lay κ ω k)
    (hk' : thSel lay κ ω k') (h : thHead lay κ k = thHead lay κ k') : k = k' := by
  have hb := thBand_eq_of_thHead_eq hmono h
  have hs : thSize lay κ k = thSize lay κ k' := by unfold thSize; rw [hb]
  have hidx : thIdx lay κ k = thIdx lay κ k' := by
    unfold thHead at h
    rw [hb, hs] at h
    have := Nat.eq_of_mul_eq_mul_right (thSize_pos k') (Nat.add_left_cancel h)
    exact this
  have hslot : thSlot lay κ k = thSlot lay κ k' := by
    unfold thSel at hk hk'
    rw [← hk, ← hk', h, hs]
  have hrel : thRel lay k = thRel lay k' := by
    have e1 := Nat.div_add_mod (thRel lay k) (thSize lay κ k)
    have e2 := Nat.div_add_mod (thRel lay k') (thSize lay κ k')
    unfold thIdx at hidx
    unfold thSlot at hslot
    rw [← e1, ← e2, hidx, hslot, hs]
  have h1 := thOff_le hmono k
  have h2 := thOff_le hmono k'
  unfold thRel at hrel
  rw [hb] at hrel h1
  exact Fin.ext (by omega)

omit hmono in
lemma thSel_of_size_one {n : ℕ} (ω : Coin n) {k : Fin N} (h : thSize lay κ k = 1) :
    thSel lay κ ω k := by
  unfold thSel thSlot
  rw [h, Nat.mod_one, Nat.mod_one]

/-! ### Counting the output -/

omit hmono in
lemma thOff_succ_le (D : ℕ) (hcount : ∀ m, (univ.filter (fun j : Fin N => lay j = m)).card ≤ D)
    (t : ℕ) : thOff lay (t + 1) ≤ thOff lay t + D * 2 ^ t := by
  unfold thOff
  have hsub : univ.filter (fun j : Fin N => lay j + 1 < 2 ^ (t + 1)) ⊆
      univ.filter (fun j : Fin N => lay j + 1 < 2 ^ t) ∪
        (Ico (2 ^ t - 1) (2 ^ (t + 1) - 1)).biUnion
          (fun m => univ.filter (fun j : Fin N => lay j = m)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [mem_union]
    by_cases h : lay j + 1 < 2 ^ t
    · left; simp [h]
    · right
      rw [mem_biUnion]
      exact ⟨lay j, mem_Ico.2 ⟨by omega, by omega⟩, by simp⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_biUnion_le).trans ?_
  refine (sum_le_sum (fun m _ => hcount m)).trans ?_
  rw [sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hp : 0 < 2 ^ t := by positivity
  rw [this]
  exact Nat.mul_le_mul_left _ (by omega)

lemma thIdx_lt (D : ℕ) (hcount : ∀ m, (univ.filter (fun j : Fin N => lay j = m)).card ≤ D)
    (k : Fin N) : thIdx lay κ k < D * 2 ^ κ := by
  have hrel : thRel lay k < D * 2 ^ thBand lay k := by
    have h1 := thOff_le hmono k
    have h2 := lt_thOff_succ hmono k
    have h3 := thOff_succ_le D hcount (thBand lay k)
    unfold thRel
    omega
  unfold thIdx thSize
  by_cases hb : thBand lay k ≤ κ
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero, Nat.div_one]
    exact lt_of_lt_of_le hrel (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hb))
  · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (by omega)]
    exact hrel

/-- At most one record per group is output, and there are at most `D * K` groups per band. -/
lemma card_thSel_le {n : ℕ} (ω : Coin n) (D T : ℕ)
    (hcount : ∀ m, (univ.filter (fun j : Fin N => lay j = m)).card ≤ D)
    (hband : ∀ k, thBand lay k ≤ T) :
    (univ.filter (thSel lay κ ω)).card ≤ (T + 1) * (D * 2 ^ κ) := by
  have := card_le_card_of_injOn (fun k : Fin N => (thBand lay k, thIdx lay κ k))
    (s := univ.filter (thSel lay κ ω)) (t := range (T + 1) ×ˢ range (D * 2 ^ κ))
    (fun k _ => by
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨Nat.lt_succ_of_le (hband k), thIdx_lt hmono D hcount k⟩)
    (fun k hk k' hk' hkk => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
      simp only [Prod.mk.injEq] at hkk
      refine eq_of_thSel hmono hk hk' ?_
      have hs : thSize lay κ k = thSize lay κ k' := by unfold thSize; rw [hkk.1]
      unfold thHead
      rw [hkk.1, hkk.2, hs])
  simpa [card_product] using this

end Groups

/-! ### The slot coin -/

section Coin

lemma sum_range_mod_eq (a c : ℕ) (hc : c < a) :
    ∀ q : ℕ, ∑ x ∈ range (q * a), (if x % a = c then (1 : ℝ) else 0) = q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∑ x ∈ range a, (if (q * a + x) % a = c then (1 : ℝ) else 0) = 1 := by
      rw [sum_congr rfl (g := fun x => if x = c then (1 : ℝ) else 0) (fun x hx => by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hx)])]
      simp [hc]
    rw [this]
    push_cast
    ring

lemma Ex_mod_eq (n a c : ℕ) (ha : a ∣ 2 ^ n) (hc : c < a) :
    Ex (fun x : Fin (2 ^ n) => if x.val % a = c then (1 : ℝ) else 0) = 1 / a := by
  unfold Ex
  obtain ⟨q, hq⟩ := ha
  rw [Fin.sum_univ_eq_sum_range (fun x => if x % a = c then (1 : ℝ) else 0), Fintype.card_fin,
    hq, mul_comm a q, sum_range_mod_eq a c hc q]
  have hq0 : (q : ℝ) ≠ 0 := by
    have : 2 ^ n ≠ 0 := by positivity
    rw [hq] at this
    exact_mod_cast right_ne_zero_of_mul this
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  push_cast
  field_simp

instance (n : ℕ) : Nonempty (Fin (2 ^ n)) := ⟨⟨0, by positivity⟩⟩

variable {N : ℕ} {lay : Fin N → ℕ} {κ : ℕ}

/-- Each slot is selected with probability `1 / a`. -/
lemma Ex_thSel {n : ℕ} (k : Fin N) (hk : thHead lay κ k < n) (hdvd : thSize lay κ k ∣ 2 ^ n) :
    Ex (fun ω : Coin n => if thSel lay κ ω k then (1 : ℝ) else 0) = 1 / thSize lay κ k := by
  have : (fun ω : Coin n => if thSel lay κ ω k then (1 : ℝ) else 0) =
      (fun ω : Coin n => (fun x : Fin (2 ^ n) =>
        if x.val % thSize lay κ k = thSlot lay κ k then (1 : ℝ) else 0) (ω ⟨_, hk⟩)) := by
    funext ω
    simp only [thSel, thRd, hk, dite_true]
  rw [this]
  exact (Ex_pi_single (Ω := Fin (2 ^ n)) (⟨_, hk⟩ : Fin n) _).trans
    (Ex_mod_eq n _ _ hdvd (Nat.mod_lt _ (thSize_pos k)))

/-- Two distinct slots: probability `0` in the same group, `1/(a a')` in different groups. -/
lemma Ex_thSel_pair (hmono : Monotone lay) {n : ℕ} {k k' : Fin N} (hne : k ≠ k')
    (hk : thHead lay κ k < n) (hk' : thHead lay κ k' < n)
    (hdvd : thSize lay κ k ∣ 2 ^ n) (hdvd' : thSize lay κ k' ∣ 2 ^ n) :
    Ex (fun ω : Coin n => (if thSel lay κ ω k then (1 : ℝ) else 0) *
      (if thSel lay κ ω k' then (1 : ℝ) else 0)) ≤
      1 / thSize lay κ k * (1 / thSize lay κ k') := by
  by_cases hh : thHead lay κ k = thHead lay κ k'
  · have : (fun ω : Coin n => (if thSel lay κ ω k then (1 : ℝ) else 0) *
        (if thSel lay κ ω k' then (1 : ℝ) else 0)) = fun _ => 0 := by
      funext ω
      by_cases h1 : thSel lay κ ω k
      · by_cases h2 : thSel lay κ ω k'
        · exact absurd (eq_of_thSel hmono h1 h2 hh) hne
        · simp [h2]
      · simp [h1]
    rw [this, Ex_const]
    positivity
  · have hij : (⟨_, hk⟩ : Fin n) ≠ ⟨_, hk'⟩ := fun h => hh (Fin.mk.inj_iff.1 h)
    have e := Ex_pi_pair (Ω := Fin (2 ^ n)) hij
      (fun x : Fin (2 ^ n) => if x.val % thSize lay κ k = thSlot lay κ k then (1 : ℝ) else 0)
      (fun x : Fin (2 ^ n) => if x.val % thSize lay κ k' = thSlot lay κ k' then (1 : ℝ) else 0)
    rw [Ex_mod_eq n (thSize lay κ k) (thSlot lay κ k) hdvd (Nat.mod_lt _ (thSize_pos k)),
      Ex_mod_eq n (thSize lay κ k') (thSlot lay κ k') hdvd' (Nat.mod_lt _ (thSize_pos k'))] at e
    refine le_of_eq (Eq.trans (Ex_congr fun ω => ?_) e)
    simp only [thSel, thRd, hk, hk', dite_true]

end Coin

end FilteredWords
