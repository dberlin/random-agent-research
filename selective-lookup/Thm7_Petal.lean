module

public import Thm7_Sunflower

/-!
# Theorem 7: the sampled set of expensive gates

Paper, "Sunflowers at depth four": "Independently sample each expensive gate with
probability `p`. A row's petals are disjoint, so the number fully sampled
dominates a binomial ... Hence a deterministic choice has both `o(B)` sampled
gates and `o(B)` failures. This is averaging, not independence between rows."

The sample is a uniformly random function `f : α → β` and the sampled set is
`{x | f x = b₀}` (probability `p = 1 / |β|`). We prove
* `card_and_indep`: predicates of the values on `A` and off `A` are independent;
* `card_avoid_le`: pairwise disjoint petals of size at most `l` all fail to be
  sampled with probability at most `(1 - p^l)^n`;
* `card_fail_le`: a row with `N` disjoint petals has fewer than `u₀` sampled
  petals with probability at most `N^u₀ (1 - p^l)^(N + 1 - u₀)`;
* `exists_sample`: averaging, a single sample has at most twice the expected
  size and at most twice the expected number of failing rows.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

namespace Thm7

open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Predicates depending on the values on `A` and off `A` are independent under
the uniform law on functions. -/
theorem card_and_indep (A : Finset α) (Ψ Φ : (α → β) → Prop)
    (hΨ : ∀ f f' : α → β, (∀ x ∈ A, f x = f' x) → Ψ f → Ψ f')
    (hΦ : ∀ f f' : α → β, (∀ x ∉ A, f x = f' x) → Φ f → Φ f') :
    (univ.filter fun f => Ψ f ∧ Φ f).card * Fintype.card (α → β) =
      (univ.filter Ψ).card * (univ.filter Φ).card := by
  rw [← Finset.card_univ (α := α → β), ← card_product, ← card_product]
  have hinv : ∀ g h : α → β, A.piecewise (A.piecewise g h) (A.piecewise h g) = g := by
    intro g h; funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hinv2 : ∀ g h : α → β, A.piecewise (A.piecewise h g) (A.piecewise g h) = h := by
    intro g h; funext x
    by_cases hx : x ∈ A <;> simp [hx]
  refine Finset.card_nbij' (fun p => (A.piecewise p.1 p.2, A.piecewise p.2 p.1))
    (fun p => (A.piecewise p.1 p.2, A.piecewise p.2 p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at hp ⊢
    refine ⟨hΨ _ _ (fun x hx => by simp [hx]) hp.1, hΦ _ _ (fun x hx => by simp [hx]) hp.2⟩
  · intro p hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at hp ⊢
    refine ⟨hΨ _ _ (fun x hx => by simp [hx]) hp.1, hΦ _ _ (fun x hx => by simp [hx]) hp.2⟩
  · intro p _
    simp only [hinv]
  · intro p _
    simp only [hinv]

/-- The number of functions taking the value `b₀` on all of `A`. -/
theorem card_const_on (A : Finset α) (b₀ : β) :
    (univ.filter fun f : α → β => ∀ x ∈ A, f x = b₀).card =
      Fintype.card β ^ (Fintype.card α - A.card) := by
  have h : (univ.filter fun f : α → β => ∀ x ∈ A, f x = b₀) =
      Fintype.piFinset (fun x => if x ∈ A then ({b₀} : Finset β) else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf x
      by_cases hx : x ∈ A <;> simp [hx, hf]
    · intro hf x hx
      have := hf x
      simpa [hx] using this
  rw [h, Fintype.card_piFinset]
  rw [show (∏ x : α, ((if x ∈ A then ({b₀} : Finset β) else univ)).card) =
      ∏ x : α, (if x ∈ A then 1 else Fintype.card β) from
    prod_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
  congr 1
  congr 1
  ext x; simp

/-- Pairwise disjoint petals of size at most `l`: the probability that none is
fully sampled is at most `(1 - p^l)^n`. -/
theorem card_avoid_le {ι : Type*} (b₀ : β) (P : ι → Finset α) (l : ℕ) :
    ∀ D : Finset ι, PairDisj P D → (∀ j ∈ D, (P j).card ≤ l) →
      ((univ.filter fun f : α → β => ∀ j ∈ D, ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) ≤
        (Fintype.card β : ℝ) ^ Fintype.card α *
          (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ D.card := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert j D hj ih =>
    intro hpd hl
    have hQ : (0 : ℝ) < Fintype.card β := by
      have : Nonempty β := ⟨b₀⟩
      exact_mod_cast Fintype.card_pos
    have hdis : ∀ j' ∈ D, Disjoint (P j) (P j') := fun j' hj' =>
      hpd j (mem_insert_self j D) j' (mem_insert_of_mem hj') (by rintro rfl; exact hj hj')
    have hih := ih (hpd.mono (subset_insert j D)) (fun j' hj' => hl j' (mem_insert_of_mem hj'))
    have hind := card_and_indep (β := β) (P j) (fun f => ¬ ∀ x ∈ P j, f x = b₀)
      (fun f => ∀ j' ∈ D, ¬ ∀ x ∈ P j', f x = b₀)
      (fun f f' hff' hf h => hf fun x hx => (hff' x hx).trans (h x hx))
      (fun f f' hff' hf j' hj' h => hf j' hj' fun x hx => by
        have hxn : x ∉ P j := fun hxj => (Finset.disjoint_left.1 (hdis j' hj')) hxj hx
        exact (hff' x hxn).trans (h x hx))
    have hset : (univ.filter fun f : α → β => ∀ j'' ∈ insert j D, ¬ ∀ x ∈ P j'', f x = b₀) =
        univ.filter fun f => (¬ ∀ x ∈ P j, f x = b₀) ∧ ∀ j' ∈ D, ¬ ∀ x ∈ P j', f x = b₀ := by
      ext f; simp
    rw [hset]
    -- the first factor
    have hΨ : ((univ.filter fun f : α → β => ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) ≤
        (Fintype.card β : ℝ) ^ Fintype.card α * (1 - (1 / (Fintype.card β : ℝ)) ^ l) := by
      have hc := card_const_on (β := β) (P j) b₀
      have hsum := card_filter_add_card_filter_not
        (s := (univ : Finset (α → β))) (fun f : α → β => ∀ x ∈ P j, f x = b₀)
      rw [card_univ, Fintype.card_fun] at hsum
      have hPA : (P j).card ≤ Fintype.card α := card_le_univ _
      have hle : (P j).card ≤ l := hl j (mem_insert_self j D)
      have hsplit : (Fintype.card β : ℝ) ^ (Fintype.card α - (P j).card) *
          (Fintype.card β : ℝ) ^ (P j).card = (Fintype.card β : ℝ) ^ Fintype.card α := by
        rw [← pow_add, Nat.sub_add_cancel hPA]
      have hQ1 : (1 : ℝ) ≤ Fintype.card β := by
        have : Nonempty β := ⟨b₀⟩
        exact_mod_cast Fintype.card_pos
      have hpow : (1 / (Fintype.card β : ℝ)) ^ l ≤ (1 / (Fintype.card β : ℝ)) ^ (P j).card :=
        pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hQ1 hQ.le) hle
      have e1 : ((univ.filter fun f : α → β => ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) =
          (Fintype.card β : ℝ) ^ Fintype.card α -
            (Fintype.card β : ℝ) ^ (Fintype.card α - (P j).card) := by
        have : ((univ.filter fun f : α → β => ∀ x ∈ P j, f x = b₀).card : ℝ) +
            ((univ.filter fun f : α → β => ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) =
              (Fintype.card β : ℝ) ^ Fintype.card α := by exact_mod_cast hsum
        rw [hc] at this
        push_cast at this
        linarith
      rw [e1]
      have e2 : (Fintype.card β : ℝ) ^ (Fintype.card α - (P j).card) =
          (Fintype.card β : ℝ) ^ Fintype.card α * (1 / (Fintype.card β : ℝ)) ^ (P j).card := by
        rw [← hsplit, one_div_pow, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
      rw [e2]
      have hN : (0 : ℝ) ≤ (Fintype.card β : ℝ) ^ Fintype.card α := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow hN]
    have hN : (0 : ℝ) < (Fintype.card β : ℝ) ^ Fintype.card α := by positivity
    have hcast : ((univ.filter fun f : α → β =>
        (¬ ∀ x ∈ P j, f x = b₀) ∧ ∀ j' ∈ D, ¬ ∀ x ∈ P j', f x = b₀).card : ℝ) *
          (Fintype.card β : ℝ) ^ Fintype.card α =
        ((univ.filter fun f : α → β => ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) *
          ((univ.filter fun f : α → β => ∀ j' ∈ D, ¬ ∀ x ∈ P j', f x = b₀).card : ℝ) := by
      have := congrArg (Nat.cast : ℕ → ℝ) hind
      push_cast [Fintype.card_fun] at this
      convert this using 3 <;> (congr 1; ext; simp)
    rw [card_insert_of_notMem hj, pow_succ]
    have hq : 0 ≤ 1 - (1 / (Fintype.card β : ℝ)) ^ l := by
      have hQ1 : (1 : ℝ) ≤ Fintype.card β := by
        have : Nonempty β := ⟨b₀⟩
        exact_mod_cast Fintype.card_pos
      have : (1 / (Fintype.card β : ℝ)) ^ l ≤ 1 :=
        pow_le_one₀ (by positivity) (div_le_one_of_le₀ hQ1 hQ.le)
      linarith
    rw [← mul_le_mul_iff_of_pos_right hN, hcast]
    calc ((univ.filter fun f : α → β => ¬ ∀ x ∈ P j, f x = b₀).card : ℝ) *
          ((univ.filter fun f : α → β => ∀ j' ∈ D, ¬ ∀ x ∈ P j', f x = b₀).card : ℝ)
        ≤ ((Fintype.card β : ℝ) ^ Fintype.card α * (1 - (1 / (Fintype.card β : ℝ)) ^ l)) *
          ((Fintype.card β : ℝ) ^ Fintype.card α *
            (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ D.card) :=
          mul_le_mul hΨ hih (Nat.cast_nonneg _) (mul_nonneg hN.le hq)
      _ = (Fintype.card β : ℝ) ^ Fintype.card α *
            ((1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ D.card *
              (1 - (1 / (Fintype.card β : ℝ)) ^ l)) *
          (Fintype.card β : ℝ) ^ Fintype.card α := by ring

/-- The sampled petals of a row. -/
noncomputable def goodPetals {ι : Type*} (b₀ : β) (P : ι → Finset α) (I : Finset ι) (f : α → β) : Finset ι :=
  I.filter fun j => ∀ x ∈ P j, f x = b₀

omit [Fintype β] in
theorem mem_goodPetals {ι : Type*} {b₀ : β} {P : ι → Finset α} {I : Finset ι} {f : α → β}
    {j : ι} : j ∈ goodPetals b₀ P I f ↔ j ∈ I ∧ ∀ x ∈ P j, f x = b₀ := by
  unfold goodPetals
  exact Finset.mem_filter

omit [Fintype β] in
theorem goodPetals_subset {ι : Type*} (b₀ : β) (P : ι → Finset α) (I : Finset ι) (f : α → β) :
    goodPetals b₀ P I f ⊆ I := fun _ h => (mem_goodPetals.1 h).1

/-- A row with `N` pairwise disjoint petals of size at most `l` has fewer than
`u₀` sampled petals with probability at most `N^u₀ (1 - p^l)^(N + 1 - u₀)`. -/
theorem card_fail_le {ι : Type*} (b₀ : β) (P : ι → Finset α) (l u₀ : ℕ) (I : Finset ι)
    (hpd : PairDisj P I) (hl : ∀ j ∈ I, (P j).card ≤ l) (hu : 1 ≤ u₀) (huI : u₀ ≤ I.card) :
    ((univ.filter fun f : α → β => (goodPetals b₀ P I f).card < u₀).card : ℝ) ≤
      (Fintype.card β : ℝ) ^ Fintype.card α *
        ((I.card : ℝ) ^ u₀ * (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ (I.card + 1 - u₀)) := by
  set m := I.card + 1 - u₀ with hm
  have hsub : (univ.filter fun f : α → β => (goodPetals b₀ P I f).card < u₀) ⊆
      (I.powersetCard m).biUnion fun J =>
        univ.filter fun f : α → β => ∀ j ∈ J, ¬ ∀ x ∈ P j, f x = b₀ := by
    intro f hf
    rw [mem_filter] at hf
    have hcard : m ≤ (I \ goodPetals b₀ P I f).card := by
      unfold goodPetals at hf ⊢
      rw [card_sdiff_of_subset (filter_subset _ _)]
      omega
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hcard
    rw [mem_biUnion]
    refine ⟨J, mem_powersetCard.2 ⟨hJ.trans sdiff_subset, hJc⟩, ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun j hjJ hall => ?_⟩
    have := (mem_sdiff.1 (hJ hjJ))
    exact this.2 (mem_filter.2 ⟨this.1, hall⟩)
  have h1 := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
  refine h1.trans ?_
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  calc ∑ J ∈ I.powersetCard m,
        ((univ.filter fun f : α → β => ∀ j ∈ J, ¬ ∀ x ∈ P j, f x = b₀).card : ℝ)
      ≤ ∑ _J ∈ I.powersetCard m, (Fintype.card β : ℝ) ^ Fintype.card α *
          (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ m := by
        refine sum_le_sum fun J hJ => ?_
        have hJ' := mem_powersetCard.1 hJ
        have := card_avoid_le b₀ P l J (hpd.mono hJ'.1) (fun j hj => hl j (hJ'.1 hj))
        rwa [hJ'.2] at this
    _ = ((I.card.choose m : ℕ) : ℝ) * ((Fintype.card β : ℝ) ^ Fintype.card α *
          (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ m) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (I.card : ℝ) ^ u₀ * ((Fintype.card β : ℝ) ^ Fintype.card α *
          (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ m) := by
        refine mul_le_mul_of_nonneg_right ?_ ?_
        · have hsym : I.card.choose m = I.card.choose (u₀ - 1) := by
            rw [show m = I.card - (u₀ - 1) by omega]
            exact Nat.choose_symm (by omega)
          rw [hsym]
          have h2 : I.card.choose (u₀ - 1) ≤ I.card ^ (u₀ - 1) := Nat.choose_le_pow _ _
          have h3 : I.card ^ (u₀ - 1) ≤ I.card ^ u₀ := by
            rcases Nat.eq_zero_or_pos I.card with h0 | h0
            · omega
            · exact Nat.pow_le_pow_right h0 (by omega)
          exact_mod_cast h2.trans h3
        · have hQ1 : (1 : ℝ) ≤ Fintype.card β := by
            have : Nonempty β := ⟨b₀⟩
            exact_mod_cast Fintype.card_pos
          have : (1 / (Fintype.card β : ℝ)) ^ l ≤ 1 :=
            pow_le_one₀ (by positivity) (div_le_one_of_le₀ hQ1 (by linarith))
          have : 0 ≤ 1 - (1 / (Fintype.card β : ℝ)) ^ l := by linarith
          positivity
    _ = (Fintype.card β : ℝ) ^ Fintype.card α *
          ((I.card : ℝ) ^ u₀ * (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ m) := by ring

/-- The expected size of the sample. -/
theorem sum_card_sample (b₀ : β) :
    ∑ f : α → β, ((univ.filter fun x => f x = b₀).card : ℝ) =
      (Fintype.card β : ℝ) ^ Fintype.card α * (Fintype.card α / Fintype.card β) := by
  have hQ : (0 : ℝ) < Fintype.card β := by
    have : Nonempty β := ⟨b₀⟩
    exact_mod_cast Fintype.card_pos
  have h : ∀ f : α → β, ((univ.filter fun x => f x = b₀).card : ℝ) =
      ∑ x : α, if f x = b₀ then (1 : ℝ) else 0 := by
    intro f; rw [sum_boole]
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ x : α, (∑ f : α → β, if f x = b₀ then (1 : ℝ) else 0) =
      (Fintype.card β : ℝ) ^ (Fintype.card α - 1) := by
    intro x
    rw [sum_boole]
    have := card_const_on (β := β) {x} b₀
    simp only [mem_singleton, forall_eq, card_singleton] at this
    rw [this]; push_cast; ring
  simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  have hα : Nonempty α ∨ IsEmpty α := (isEmpty_or_nonempty α).symm
  rcases hα with hα | hα
  · have h1 : 1 ≤ Fintype.card α := Fintype.card_pos
    have : (Fintype.card β : ℝ) ^ Fintype.card α =
        (Fintype.card β : ℝ) ^ (Fintype.card α - 1) * Fintype.card β := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [this]
    field_simp
  · simp [Fintype.card_eq_zero]

/-- Averaging: two nonnegative quantities with expectations at most `a` and `F`
are simultaneously at most `2a` and `2F` at some point. -/
theorem exists_both_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X Y : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω) {a F : ℝ} (ha : 0 ≤ a) (hF : 0 ≤ F)
    (hsX : ∑ ω, X ω ≤ Fintype.card Ω * a) (hsY : ∑ ω, Y ω ≤ Fintype.card Ω * F) :
    ∃ ω, X ω ≤ 2 * a ∧ Y ω ≤ 2 * F := by
  have zero_of : ∀ Z : Ω → ℝ, (∀ ω, 0 ≤ Z ω) → ∑ ω, Z ω ≤ Fintype.card Ω * 0 → ∀ ω, Z ω = 0 := by
    intro Z hZ hs ω
    exact (sum_eq_zero_iff_of_nonneg (fun ω _ => hZ ω)).1
      (le_antisymm (by simpa using hs) (sum_nonneg fun ω _ => hZ ω)) ω (mem_univ _)
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hX0 := zero_of X hX hsX
    obtain ⟨ω, -, hω⟩ := exists_le_of_sum_le (s := (univ : Finset Ω)) univ_nonempty
      (f := Y) (g := fun _ => F) (by simpa [mul_comm] using hsY)
    exact ⟨ω, by simp [hX0], by linarith⟩
  rcases hF.eq_or_lt with hF0 | hF0
  · subst hF0
    have hY0 := zero_of Y hY hsY
    obtain ⟨ω, -, hω⟩ := exists_le_of_sum_le (s := (univ : Finset Ω)) univ_nonempty
      (f := X) (g := fun _ => a) (by simpa [mul_comm] using hsX)
    exact ⟨ω, by linarith, by simp [hY0]⟩
  have hs : ∑ ω, (X ω / a + Y ω / F) ≤ ∑ _ω : Ω, (2 : ℝ) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
    have h1 : (∑ ω, X ω) / a ≤ Fintype.card Ω := by rwa [div_le_iff₀ ha0]
    have h2 : (∑ ω, Y ω) / F ≤ Fintype.card Ω := by rwa [div_le_iff₀ hF0]
    linarith
  obtain ⟨ω, -, hω⟩ := exists_le_of_sum_le univ_nonempty hs
  have h1 : 0 ≤ X ω / a := div_nonneg (hX ω) ha0.le
  have h2 : 0 ≤ Y ω / F := div_nonneg (hY ω) hF0.le
  refine ⟨ω, ?_, ?_⟩
  · have : X ω / a ≤ 2 := by linarith
    rw [div_le_iff₀ ha0] at this; linarith
  · have : Y ω / F ≤ 2 := by linarith
    rw [div_le_iff₀ hF0] at this; linarith

/-- **The deterministic sample.** For rows `R`, each with pairwise disjoint
petals `P ρ j` (`j ∈ I ρ`) of size at most `l` and at least `u₀ ≥ 1` petals,
there is a sample `S = {x | f x = b₀}` of size at most `2 |α| / |β|` such that at
most `2 |R| F` rows have fewer than `u₀` sampled petals, where `F` bounds the
failure probability `N^u₀ (1 - |β|^-l)^(N + 1 - u₀)` of every row. -/
theorem exists_sample {ι κ : Type*} (b₀ : β) (R : Finset κ) (I : κ → Finset ι)
    (P : κ → ι → Finset α) (l u₀ : ℕ) (hu : 1 ≤ u₀)
    (hpd : ∀ ρ ∈ R, PairDisj (P ρ) (I ρ)) (hl : ∀ ρ ∈ R, ∀ j ∈ I ρ, (P ρ j).card ≤ l)
    (huI : ∀ ρ ∈ R, u₀ ≤ (I ρ).card) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ ρ ∈ R, ((I ρ).card : ℝ) ^ u₀ *
      (1 - (1 / (Fintype.card β : ℝ)) ^ l) ^ ((I ρ).card + 1 - u₀) ≤ F) :
    ∃ f : α → β, ((univ.filter fun x => f x = b₀).card : ℝ) ≤
        2 * (Fintype.card α / Fintype.card β) ∧
      ((R.filter fun ρ => (goodPetals b₀ (P ρ) (I ρ) f).card < u₀).card : ℝ) ≤
        2 * (R.card * F) := by
  have : Nonempty β := ⟨b₀⟩
  have hcard : (Fintype.card (α → β) : ℝ) = (Fintype.card β : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun]; push_cast; rfl
  refine exists_both_le (a := Fintype.card α / Fintype.card β) (F := R.card * F)
    (fun f => ((univ.filter fun x => f x = b₀).card : ℝ))
    (fun f => ((R.filter fun ρ => (goodPetals b₀ (P ρ) (I ρ) f).card < u₀).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) hF0) ?_ ?_
  · rw [hcard, sum_card_sample]
  · rw [hcard]
    have h1 : ∀ f : α → β,
        ((R.filter fun ρ => (goodPetals b₀ (P ρ) (I ρ) f).card < u₀).card : ℝ) =
          ∑ ρ ∈ R, if (goodPetals b₀ (P ρ) (I ρ) f).card < u₀ then (1 : ℝ) else 0 := by
      intro f; rw [sum_boole]
    simp only [h1]
    rw [sum_comm]
    calc ∑ ρ ∈ R, ∑ f : α → β, (if (goodPetals b₀ (P ρ) (I ρ) f).card < u₀ then (1 : ℝ) else 0)
        ≤ ∑ _ρ ∈ R, (Fintype.card β : ℝ) ^ Fintype.card α * F := by
          refine sum_le_sum fun ρ hρ => ?_
          rw [sum_boole]
          refine (card_fail_le b₀ (P ρ) l u₀ (I ρ) (hpd ρ hρ) (hl ρ hρ) hu (huI ρ hρ)).trans ?_
          exact mul_le_mul_of_nonneg_left (hF ρ hρ) (by positivity)
      _ = (Fintype.card β : ℝ) ^ Fintype.card α * (R.card * F) := by
          rw [sum_const, nsmul_eq_mul]; ring

end Thm7

end SelectiveLookup
