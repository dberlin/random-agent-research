import Layer

/-! Selecting the large half of a light list and bounding all loads, including
the representative-set and positive-gap variants of Theorem 7. -/
namespace IntersectionProtocol.Layer
open Finset
variable {α : Type*} [DecidableEq α]

/-- A maximum-total-size half implements an initial segment of decreasing
size, without having to specify how ties are broken. -/
theorem cut (A : Finset (Finset α)) (ha : 2 ≤ A.card) :
    ∃ I ⊆ A, I.card = A.card/2 ∧ ∃ S ∈ I, 0 < S.card ∧
      (∀ R ∈ I, S.card ≤ R.card) ∧ (∀ R ∈ A, R ∉ I → R.card ≤ S.card) := by
  obtain ⟨I, hi, best⟩ := exists_max_image (A.powersetCard (A.card/2))
    (fun I => ∑ R ∈ I, R.card) (powersetCard_nonempty.mpr (by omega))
  obtain ⟨sub, half⟩ := mem_powersetCard.mp hi
  obtain ⟨S, hs, lo⟩ := exists_min_image I Finset.card (card_pos.mp (by omega))
  have outside (R) (hr : R ∈ A) (hn : R ∉ I) : R.card ≤ S.card := by
    have h : R ∉ I.erase S := fun h => hn (erase_subset _ _ h)
    have h' : insert R (I.erase S) ∈ A.powersetCard (A.card/2) := by
      refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hr, (erase_subset _ _).trans sub⟩, ?_⟩
      rw [card_insert_of_notMem h, card_erase_of_mem hs]
      omega
    have b := best _ h'
    rw [sum_insert h, ← sum_erase_add I _ hs] at b
    omega
  refine ⟨I, sub, half, S, hs, ?_, lo, outside⟩
  have hpos : 0 < (A \ I).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨R, hr⟩ := card_pos.mp hpos
  obtain ⟨hr, hn⟩ := mem_sdiff.mp hr
  have b := outside R hr hn
  by_contra h
  have he : R = S := (card_eq_zero.mp (by omega : R.card = 0)).trans
    (card_eq_zero.mp (by omega : S.card = 0)).symm
  exact hn (he.symm ▸ hs)

noncomputable def uniform (r : Finset α → Finset α) (S : Finset α) (x : α) : ℝ :=
  if x ∈ r S then 1 / (r S).card else 0

theorem uniform_nn (r : Finset α → Finset α) (S : Finset α) (x : α) : 0 ≤ uniform r S x := by
  unfold uniform; split <;> positivity

theorem uniform_mass (r : Finset α → Finset α) (S U : Finset α) (sub : r S ⊆ U) :
    mass (uniform r S) U = if (r S).Nonempty then 1 else 0 := by
  have he : U.filter (· ∈ r S) = r S := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  unfold mass uniform
  rw [← sum_filter, he, sum_const, nsmul_eq_mul]
  split
  · rename_i h
    have : (0 : ℝ) < (r S).card := by exact_mod_cast card_pos.mpr h
    field_simp
  · rename_i h
    simp [not_nonempty_iff_eq_empty.mp h]

/-- `H` absorbs the gap and the representative loss. Frequency counts original
labels, but only at points in the union of the representatives. -/
structure Loads (Q : Finset (Finset α)) (r : Finset α → Finset α) (g h H : ℕ) : Prop where
  pos : 0 < h
  le : h ≤ H
  sub : ∀ S ∈ Q, r S ⊆ S
  freq : ∀ x ∈ Q.biUnion r, (Q.filter (x ∈ ·)).card ≤ h
  ratio : ∀ S ∈ Q, 0 < S.card → h*(g+S.card) ≤ 2*H*(r S).card

variable {Q : Finset (Finset α)} {r : Finset α → Finset α} {g h H : ℕ}

theorem Loads.mono (hc : Loads Q r g h H) {U} (hu : U ⊆ Q) : Loads U r g h H := by
  refine ⟨hc.pos, hc.le, fun _ h => hc.sub _ (hu h), ?_, fun _ h => hc.ratio _ (hu h)⟩
  intro x hx
  obtain ⟨S, hs, he⟩ := mem_biUnion.mp hx
  exact (card_le_card (filter_subset_filter _ hu)).trans (hc.freq x (mem_biUnion.mpr ⟨S, hu hs, he⟩))

theorem Loads.nonempty (hc : Loads Q r g h H) (S : Finset α) (hs : S ∈ Q) (hp : 0 < S.card) :
    (r S).Nonempty := by
  have hpos := hc.pos
  have hr := hc.ratio S hs hp
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn, card_empty, mul_zero] at hr
  exact (not_lt_of_ge hr) (by positivity)

theorem Loads.negative (hc : Loads Q r g h H) (I : Finset (Finset α)) (sub : I ⊆ Q)
    (L : ℕ) (hp : 0 < L) (lo : ∀ S ∈ I, L ≤ S.card) (U : Finset α) (hu : U.card ≤ g+L) :
    ∑ S ∈ I, mass (uniform r S) U ≤ 2*(H : ℝ) := by
  have hpos := hc.pos
  have den : (0 : ℝ) < h * (g+(L : ℝ)) := by positivity
  unfold mass
  rw [sum_comm]
  calc _ ≤ ∑ _x ∈ U, (h : ℝ) * (2*H / (h*(g+(L : ℝ)))) := by
          refine sum_le_sum fun x _ => ?_
          unfold uniform
          rw [← sum_filter]
          have freq : (I.filter (fun S => x ∈ r S)).card ≤ h := by
            rcases (I.filter (fun S => x ∈ r S)).eq_empty_or_nonempty with he | ⟨S, hs⟩
            · simp [he]
            obtain ⟨hS, hX⟩ := mem_filter.mp hs
            refine le_trans (card_le_card ?_) (hc.freq x (mem_biUnion.mpr ⟨S, sub hS, hX⟩))
            intro R hr
            obtain ⟨hm, hx⟩ := mem_filter.mp hr
            exact mem_filter.mpr ⟨sub hm, hc.sub R (sub hm) hx⟩
          refine le_trans (sum_le_card_nsmul _ _ (2*(H : ℝ)/(h*(g+(L : ℝ)))) ?_) ?_
          · intro S hs
            have hi := (mem_filter.mp hs).1
            have ls := lo S hi
            have hr := hc.ratio S (sub hi) (hp.trans_le ls)
            have pr : (0 : ℝ) < (r S).card := by
              exact_mod_cast card_pos.mpr (hc.nonempty S (sub hi) (hp.trans_le ls))
            rw [div_le_div_iff₀ pr den, one_mul]
            exact_mod_cast (Nat.mul_le_mul_left h (Nat.add_le_add_left ls g)).trans hr
          · rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast freq) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hle : (U.card : ℝ) ≤ g + (L : ℝ) := by exact_mod_cast hu
      refine (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (h : ℝ) * (2*H / (h*(g+(L : ℝ)))))).trans ?_
      have gh : (0 : ℝ) < g+(L : ℝ) := by positivity
      field_simp
      exact le_rfl

variable [Fintype α]

theorem Loads.choose (hc : Loads Q r g h H) :
    ∃ A ⊆ Q, 3*Q.card ≤ 4*A.card ∧ ∀ Z ∈ A, ∀ I ⊆ Q,
      ∑ S ∈ I, mass (uniform r S) Z ≤ 4*(H : ℝ) := by
  let V := fun x => ∑ S ∈ Q, uniform r S x
  have eq (Z) : mass V Z = ∑ S ∈ Q, mass (uniform r S) Z := sum_comm
  have hv (x) : 0 ≤ V x := sum_nonneg fun S _ => uniform_nn r S x
  have tot : mass V univ ≤ Q.card := by
    rw [eq]
    calc _ ≤ ∑ _S ∈ Q, (1 : ℝ) := by
            apply sum_le_sum
            intro S _
            rw [uniform_mass r S univ (subset_univ _)]
            split <;> norm_num
      _ = _ := by simp
  have freq (x) (hx : 0 < V x) : ((Q.filter (x ∈ ·)).card : ℝ) ≤ H := by
    have hm : x ∈ Q.biUnion r := by
      by_contra hn
      have he : V x = 0 := sum_eq_zero fun S hs => by
        simp [uniform, show x ∉ r S from fun h => hn (mem_biUnion.mpr ⟨S, hs, h⟩)]
      exact hx.ne' he
    exact_mod_cast (hc.freq x hm).trans hc.le
  have hp : (0 : ℝ) < H := by exact_mod_cast hc.pos.trans_le hc.le
  refine ⟨light Q V H, filter_subset _ _, light_many Q V H hp hv tot freq, ?_⟩
  intro Z hz I hi
  have bound := (mem_filter.mp hz).2
  rw [eq] at bound
  exact (sum_le_sum_of_subset_of_nonneg hi (fun S _ _ => sum_nonneg fun x _ => uniform_nn r S x)).trans bound
end IntersectionProtocol.Layer
