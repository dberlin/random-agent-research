import Mathlib
import Switching.Encode

/-!
# Lemma 11 (switching whole letters), counting form
-/

namespace DepthThree
namespace Switching

open Classical

variable {ι α : Type}

/-- The restrictions with exactly `l` live positions. -/
noncomputable def Restr (ι α : Type) [Fintype ι] [Fintype α] (l : ℕ) : Finset (ι → Option α) :=
  Finset.univ.filter (fun ρ => liveCount ρ = l)

theorem mem_Restr [Fintype ι] [Fintype α] {l : ℕ} {ρ : ι → Option α} :
    ρ ∈ Restr ι α l ↔ liveCount ρ = l := by simp [Restr]

theorem card_fiber [Fintype ι] [Fintype α] (S : Finset ι) :
    (Finset.univ.filter (fun ρ : ι → Option α =>
      Finset.univ.filter (fun p => ρ p = none) = S)).card
      = Fintype.card α ^ (Fintype.card ι - S.card) := by
  have e : Finset.univ.filter (fun ρ : ι → Option α =>
      Finset.univ.filter (fun p => ρ p = none) = S)
      = Fintype.piFinset (fun p => if p ∈ S then ({none} : Finset (Option α))
          else Finset.univ.image some) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      by_cases hp : p ∈ S
      · have hp2 := hp
        rw [← h] at hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp2
        simp [hp, hp2]
      · have hp' := hp
        rw [← h] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hp
        simp [hp', ha]
    · intro h
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := h p
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte, Finset.mem_singleton] at hp
        simp [hp, hpS]
      · simp only [hpS, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨a, ha⟩ := hp
        simp [← ha, hpS]
  rw [e, Fintype.card_piFinset]
  have h1 : ∀ p : ι, (if p ∈ S then ({none} : Finset (Option α))
      else Finset.univ.image some).card = if p ∈ S then 1 else Fintype.card α := by
    intro p
    by_cases hp : p ∈ S
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      rw [Finset.card_image_of_injective _ (Option.some_injective α), Finset.card_univ]
  simp only [h1]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have : Finset.univ.filter (fun p => ¬ p ∈ S) = Sᶜ := by ext p; simp
  rw [this, Finset.card_compl]

/-- The number of restrictions with `l` live positions. -/
theorem card_Restr [Fintype ι] [Fintype α] (l : ℕ) :
    (Restr ι α l).card
      = (Fintype.card ι).choose l * Fintype.card α ^ (Fintype.card ι - l) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Restr ι α l)
    (t := Finset.powersetCard l (Finset.univ : Finset ι))
    (f := fun ρ : ι → Option α => Finset.univ.filter (fun p => ρ p = none))
    (fun ρ hρ => by
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, mem_Restr.1 hρ⟩)
  rw [h]
  have h2 : ∀ S ∈ Finset.powersetCard l (Finset.univ : Finset ι),
      ((Restr ι α l).filter (fun ρ : ι → Option α =>
        Finset.univ.filter (fun p => ρ p = none) = S)).card
        = Fintype.card α ^ (Fintype.card ι - l) := by
    intro S hS
    have hSc := (Finset.mem_powersetCard.1 hS).2
    rw [← hSc, ← card_fiber S]
    congr 1
    ext ρ
    rw [Finset.mem_filter, mem_Restr, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, liveCount]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h], h⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

theorem Restr_ratio [Fintype ι] [Fintype α] (k j : ℕ) (hj : j ≤ k) (hk : k ≤ Fintype.card ι) :
    (Restr ι α (k - j)).card * (Fintype.card ι - k) ^ j
      ≤ (Restr ι α k).card * (Fintype.card α * k) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    rw [card_Restr] at ih ⊢
    set L := Fintype.card ι
    set σ := Fintype.card α
    set T := (Restr ι α k).card
    obtain ⟨l, hl⟩ : ∃ l, l = k - (j + 1) := ⟨_, rfl⟩
    have hl1 : k - j = l + 1 := by omega
    rw [hl1] at ih
    rw [← hl]
    have hch : L.choose (l + 1) * (l + 1) = L.choose l * (L - l) := Nat.choose_succ_right_eq L l
    have hpow : σ ^ (L - l) = σ ^ (L - (l + 1)) * σ := by
      rw [← pow_succ]; congr 1; omega
    set a := L.choose l
    set b := L.choose (l + 1)
    set p := σ ^ (L - (l + 1))
    set M := L - k
    have hM : M ≤ L - l := by omega
    calc a * σ ^ (L - l) * M ^ (j + 1) = (a * M) * (p * σ * M ^ j) := by rw [hpow]; ring
      _ ≤ (a * (L - l)) * (p * σ * M ^ j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
      _ = (b * p * M ^ j) * ((l + 1) * σ) := by rw [← hch]; ring
      _ ≤ (T * (σ * k) ^ j) * (k * σ) :=
          Nat.mul_le_mul ih (Nat.mul_le_mul_right _ (by omega))
      _ = T * (σ * k) ^ (j + 1) := by ring

theorem geom_aux (y : ℕ → ℕ) (T : ℕ) (hy : ∀ j, 1 ≤ j → y j * 2 ^ j ≤ T) (N : ℕ) :
    (∑ j ∈ Finset.Ioc 0 N, y j) * 2 ^ N + T ≤ T * 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    have h1 := hy (N + 1) (by omega)
    have e1 : ((∑ j ∈ Finset.Ioc 0 N, y j) + y (N + 1)) * 2 ^ (N + 1)
        = 2 * ((∑ j ∈ Finset.Ioc 0 N, y j) * 2 ^ N) + y (N + 1) * 2 ^ (N + 1) := by ring
    have e2 : T * 2 ^ (N + 1) = 2 * (T * 2 ^ N) := by ring
    omega

theorem geom_sum_le (x : ℕ → ℕ) (T : ℕ) (J : Finset ℕ)
    (hx : ∀ j ∈ J, 1 ≤ j ∧ x j * 2 ^ j ≤ T) : ∑ j ∈ J, x j ≤ T := by
  set y : ℕ → ℕ := fun j => if j ∈ J then x j else 0 with hy
  have h1 : ∑ j ∈ J, x j = ∑ j ∈ J, y j :=
    Finset.sum_congr rfl (fun j hj => by simp [hy, hj])
  have h2 : ∑ j ∈ J, y j ≤ ∑ j ∈ Finset.Ioc 0 (J.sup id), y j := by
    apply Finset.sum_le_sum_of_subset
    intro j hj
    rw [Finset.mem_Ioc]
    exact ⟨(hx j hj).1, Finset.le_sup (f := id) hj⟩
  have h3 := geom_aux y T (fun j hj => by
    by_cases hjJ : j ∈ J
    · simpa [hy, hjJ] using (hx j hjJ).2
    · simp [hy, hjJ]) (J.sup id)
  have h4 : (∑ j ∈ Finset.Ioc 0 (J.sup id), y j) * 2 ^ (J.sup id) ≤ T * 2 ^ (J.sup id) := by
    omega
  have := Nat.le_of_mul_le_mul_right h4 (by positivity)
  omega

/-- The valid codes of length `j`: indices below `u`. -/
noncomputable def Codes (α : Type) [Fintype α] (u j : ℕ) : Finset (List (Code α)) :=
  (Finset.univ : Finset (Fin j → Fin u × α × Bool)).image
    (fun v => List.ofFn (fun i => (((v i).1 : ℕ), (v i).2.1, (v i).2.2)))

theorem card_Codes_le [Fintype α] (u j : ℕ) :
    (Codes α u j).card ≤ (u * (Fintype.card α * 2)) ^ j := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

theorem mem_Codes [Fintype α] (u : ℕ) (c : List (Code α)) (hc : ∀ e ∈ c, e.1 < u) :
    c ∈ Codes α u c.length := by
  refine Finset.mem_image.2 ⟨fun i => (⟨(c.get i).1, hc _ (List.get_mem c i)⟩, (c.get i).2.1,
    (c.get i).2.2), Finset.mem_univ _, ?_⟩
  exact List.ofFn_get c

/-- **Lemma 11 (switching whole letters), counting form.**  Let `F` be a disjunction of
equality terms of width at most `u` (on distinct positions) over `L = |ι|` positions and an
alphabet of `σ = |α|` letters, let `A ≥ 2`, `k · 8 σ² u A ≤ L` and `s ≥ 1`.  Among the
restrictions with exactly `k` live positions, those under which the canonical letter tree of `F`
has depth at least `s` are at most a fraction `A ^ (-s)`. -/
theorem switching_lemma [Fintype ι] [Fintype α] [Nonempty α] (F : DNF ι α) (u A k s : ℕ)
    (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup ∧ t.length ≤ u) (hA : 2 ≤ A)
    (hk : k * (8 * Fintype.card α ^ 2 * u * A) ≤ Fintype.card ι) (hs : 1 ≤ s) :
    ((Restr ι α k).filter (fun ρ => s ≤ (CT F ρ).depth)).card * A ^ s
      ≤ (Restr ι α k).card := by
  set L := Fintype.card ι with hL
  set σ := Fintype.card α with hσ
  set T := (Restr ι α k).card with hT
  have hσpos : 1 ≤ σ := Fintype.card_pos
  set J := (Finset.Icc s (s + (u - 1))).filter (fun j => j ≤ k) with hJ
  -- the encoding
  have hsub : (Restr ι α k).filter (fun ρ => s ≤ (CT F ρ).depth)
      ⊆ J.biUnion (fun j => ((Restr ι α (k - j)) ×ˢ (Codes α u j)).image
          (fun x => Dec F x.1 x.2)) := by
    intro ρ hρ
    obtain ⟨hρk, hρs⟩ := Finset.mem_filter.1 hρ
    have hρk := mem_Restr.1 hρk
    obtain ⟨ρ', c, h1, h2, h3, -, -, h6, -, h8⟩ := exists_code u F hF ρ s hρs
    refine Finset.mem_biUnion.2 ⟨c.length, ?_, Finset.mem_image.2 ⟨(ρ', c), ?_, h1⟩⟩
    · rw [hJ, Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [Finset.mem_product]
      exact ⟨mem_Restr.2 (show liveCount ρ' = k - c.length by omega), mem_Codes u c h8⟩
  have hcard : ((Restr ι α k).filter (fun ρ => s ≤ (CT F ρ).depth)).card
      ≤ ∑ j ∈ J, (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum (fun j _ => Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (card_Codes_le u j)
  -- each summand is small
  have hterm : ∀ j ∈ J, 1 ≤ j ∧
      ((Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * A ^ s) * 2 ^ j ≤ T := by
    intro j hj
    rw [hJ, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hj2⟩, hjk⟩ := hj
    have hk1 : 1 ≤ k := by omega
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos u with hu0 | hu
    · rw [hu0, zero_mul, zero_pow (by omega : j ≠ 0)]; simp
    set z := σ ^ 2 * u * A * k with hz
    have hkz : k ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
    have hk' : 8 * z ≤ L := by
      have : k * (8 * σ ^ 2 * u * A) = 8 * z := by rw [hz]; ring
      omega
    have hkL : k ≤ L := by omega
    set q := 2 * u * σ ^ 2 * k with hq
    have hqpos : 0 < q := by positivity
    have hq2 : 2 * A * q ≤ L - k := by
      have : 2 * A * q = 4 * z := by rw [hq, hz]; ring
      omega
    have hratio := Restr_ratio (ι := ι) (α := α) k j hjk hkL
    have hmain : ((Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * (2 * A) ^ j) * q ^ j
        ≤ T * q ^ j := by
      calc ((Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * (2 * A) ^ j) * q ^ j
          = (Restr ι α (k - j)).card * (2 * A * q) ^ j * (u * (σ * 2)) ^ j := by
            rw [mul_pow (2 * A) q]; ring
        _ ≤ (Restr ι α (k - j)).card * (L - k) ^ j * (u * (σ * 2)) ^ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 j))
        _ ≤ T * (σ * k) ^ j * (u * (σ * 2)) ^ j := Nat.mul_le_mul_right _ hratio
        _ = T * q ^ j := by rw [hq, mul_assoc, ← mul_pow]; congr 2; ring
    have h2 := Nat.le_of_mul_le_mul_right hmain (by positivity)
    refine le_trans ?_ h2
    have hAs : A ^ s ≤ A ^ j := Nat.pow_le_pow_right (by omega) hj1
    calc (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * A ^ s * 2 ^ j
        ≤ (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * A ^ j * 2 ^ j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAs)
      _ = (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * (2 * A) ^ j := by
          rw [mul_pow 2 A]; ring
  have hsum := geom_sum_le (fun j => (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * A ^ s) T J
    hterm
  calc ((Restr ι α k).filter (fun ρ => s ≤ (CT F ρ).depth)).card * A ^ s
      ≤ (∑ j ∈ J, (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j) * A ^ s :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ j ∈ J, (Restr ι α (k - j)).card * (u * (σ * 2)) ^ j * A ^ s := Finset.sum_mul _ _ _
    _ ≤ T := hsum

/-- **Lemma 11**, as stated in the paper: the restrictions with `k` live positions under which
the restricted `F` is not computed by any letter tree of depth less than `s` are at most a
fraction `A ^ (-s)` of all restrictions with `k` live positions. -/
theorem switching_lemma' [Fintype ι] [Fintype α] [Nonempty α] (F : DNF ι α) (u A k s : ℕ)
    (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup ∧ t.length ≤ u) (hA : 2 ≤ A)
    (hk : k * (8 * Fintype.card α ^ 2 * u * A) ≤ Fintype.card ι) (hs : 1 ≤ s) :
    ((Restr ι α k).filter (fun ρ => ¬ ∃ T : LTree ι α, T.depth < s ∧
        ∀ w, (T.eval w = true ↔ DNF.holds F (fill ρ w)))).card * A ^ s
      ≤ (Restr ι α k).card := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (switching_lemma F u A k s hF hA hk hs)
  intro ρ hρ
  rw [Finset.mem_filter] at hρ ⊢
  refine ⟨hρ.1, ?_⟩
  by_contra hlt
  exact hρ.2 ⟨CT F ρ, by omega, fun w => CT_eval F ρ w⟩

end Switching
end DepthThree
