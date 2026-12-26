module

public import AdjacentReversal.Base

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! ## Section 3: Switching Construction, Family `𝒴`, and Lower Tail -/

/-! ### 3.1 Derangement fraction `≥ 1/3` -/

/-- The finset of derangements (fixed-point-free permutations) of `Fin R`. -/
def derangements (R : ℕ) : Finset (Equiv.Perm (Fin R)) :=
  univ.filter fun π => ∀ i, π i ≠ i

/-- Permutations of `Fin R` fixing every element of `s` biject with `Equiv.Perm (Fin (R - s.card))`. -/
private theorem card_perm_fix_subset {R : ℕ} (s : Finset (Fin R)) :
    #{π : Equiv.Perm (Fin R) | ∀ i ∈ s, π i = i} = (R - s.card).factorial := by
  let S := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ s, π i = i
  change S.card = (R - s.card).factorial
  let e : ↥S ≃ Equiv.Perm {i : Fin R // i ∉ s} :=
    { toFun := fun ⟨π, hπ⟩ =>
        { toFun := fun ⟨i, hi⟩ => ⟨π i, fun hmem => hi (by
            have hfix := (mem_filter.mp hπ).2 (π i) hmem
            exact π.injective hfix ▸ hmem)⟩
          invFun := fun ⟨i, hi⟩ => ⟨π.symm i, fun hmem => hi (by
            have hfix := (mem_filter.mp hπ).2 (π.symm i) hmem
            rw [Equiv.apply_symm_apply] at hfix
            exact hfix ▸ hmem)⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (π.apply_symm_apply i) }
      invFun := fun τ =>
        ⟨{ toFun := fun i => if h : i ∈ s then i else (τ ⟨i, h⟩).val
           invFun := fun i => if h : i ∈ s then i else (τ.symm ⟨i, h⟩).val
           left_inv := fun i => by
             by_cases h : i ∈ s
             · simp [h]
             · have h2 : (τ ⟨i, h⟩).val ∉ s := (τ ⟨i, h⟩).property
               simp [h, h2]
           right_inv := fun i => by
             by_cases h : i ∈ s
             · simp [h]
             · have h2 : (τ.symm ⟨i, h⟩).val ∉ s := (τ.symm ⟨i, h⟩).property
               simp [h, h2] },
          mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext i
        by_cases h : i ∈ s
        · simp [h, (mem_filter.mp hπ).2 i h]
        · simp [h]
      right_inv := fun τ => by
        ext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Inclusion-exclusion (3rd-order Bonferroni): at least `1/3` of all permutations of `Fin R`
    are derangements for `R ≥ 2`. -/
theorem derangement_card_ge {R : ℕ} (hR : 2 ≤ R) :
    R.factorial ≤ 3 * (derangements R).card := by
  by_cases hR2 : R = 2
  · subst hR2
    have hmem : Equiv.swap (0 : Fin 2) 1 ∈ derangements 2 := by
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      fin_cases i <;> decide
    have hpos : 1 ≤ (derangements 2).card := card_pos.mpr ⟨_, hmem⟩
    norm_num; omega
  have hR3 : 3 ≤ R := by omega
  let fixSet (π : Equiv.Perm (Fin R)) : Finset (Fin R) := univ.filter fun i => π i = i
  -- Pointwise 3rd-order Bonferroni inequality on `m = (fixSet π).card`:
  have bonf : ∀ m : ℕ,
      (6 : ℤ) - 6 * m + 3 * (2 * (m.choose 2 : ℤ)) - (6 * (m.choose 3 : ℤ)) ≤
        if m = 0 then 6 else 0 := by
    intro m
    rcases m with _ | _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h2 : 2 * (m + 4).choose 2 = (m + 4) * (m + 3) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 4)).two_dvd
      have h3 : 6 * (m + 4).choose 3 = (m + 4) * (m + 3) * (m + 2) := by
        have := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at this
        have h1 : m + 4 - 2 = m + 2 := by omega
        have h2' : m + 4 - 1 = m + 3 := by omega
        have h0 : m + 4 - 0 = m + 4 := by omega
        rw [h1, h2', h0] at this
        linarith
      have h2z : (2 * ((m + 4).choose 2 : ℤ)) = (m + 4 : ℤ) * (m + 3) := by exact_mod_cast h2
      have h3z : (6 * ((m + 4).choose 3 : ℤ)) = (m + 4 : ℤ) * (m + 3) * (m + 2) := by
        exact_mod_cast h3
      rw [h2z, h3z]
      push_cast
      nlinarith
  have hsum := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin R)))) fun π _ =>
    bonf (fixSet π).card
  -- Evaluate each of the 5 sums.
  have s0 : ∑ _π : Equiv.Perm (Fin R), (6 : ℤ) = 6 * (R.factorial : ℤ) := by
    simp [Fintype.card_perm, Fintype.card_fin, mul_comm]
  have s1 : ∑ π : Equiv.Perm (Fin R), ((fixSet π).card : ℤ) = (R.factorial : ℤ) := by
    have hnat : ∑ π : Equiv.Perm (Fin R), (fixSet π).card = R.factorial := by
      simp only [fixSet, card_filter]
      rw [sum_comm]
      have hinner : ∀ i : Fin R, (∑ π : Equiv.Perm (Fin R), if π i = i then 1 else 0) =
          (R - 1).factorial := fun i => by
        have h := card_perm_fix_subset ({i} : Finset (Fin R))
        simp only [card_singleton, mem_singleton, forall_eq] at h
        rw [← card_filter]; exact h
      simp only [hinner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_factorial_pred (by omega : R ≠ 0)
    exact_mod_cast hnat
  have s_choose : ∀ k : ℕ, k ≤ R →
      ∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose k : ℕ) =
        R.choose k * (R - k).factorial := by
    intro k hk
    have h1 : ∀ π : Equiv.Perm (Fin R), (fixSet π).card.choose k =
        ∑ s ∈ (univ : Finset (Fin R)).powersetCard k, if s ⊆ fixSet π then 1 else 0 := by
      intro π
      rw [← card_powersetCard, ← card_filter]
      congr 1; ext s
      simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨hc, hsub⟩, fun ⟨hc, hsub⟩ => ⟨hsub, hc⟩⟩
    simp_rw [h1]
    rw [sum_comm]
    have hinner : ∀ s ∈ (univ : Finset (Fin R)).powersetCard k,
        (∑ π : Equiv.Perm (Fin R), if s ⊆ fixSet π then 1 else 0) = (R - k).factorial := by
      intro s hs
      have hsc : s.card = k := (mem_powersetCard.mp hs).2
      rw [← hsc, ← card_perm_fix_subset s, ← card_filter]
      congr 1; ext π
      simp [fixSet, subset_iff]
    rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have s2 : 2 * (∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose 2 : ℤ)) = (R.factorial : ℤ) := by
    have h := s_choose 2 (by omega)
    have hnat : 2 * (R.choose 2 * (R - 2).factorial) = R.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ R by omega)
      simp only [Nat.factorial] at this
      linarith
    exact_mod_cast (by rw [h]; exact hnat)
  have s3 : 6 * (∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose 3 : ℤ)) = (R.factorial : ℤ) := by
    have h := s_choose 3 hR3
    have hnat : 6 * (R.choose 3 * (R - 3).factorial) = R.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hR3
      simp only [Nat.factorial] at this
      linarith
    exact_mod_cast (by rw [h]; exact hnat)
  have srhs : ∑ π : Equiv.Perm (Fin R), (if (fixSet π).card = 0 then (6 : ℤ) else 0) =
      6 * ((derangements R).card : ℤ) := by
    have hnat : ∑ π : Equiv.Perm (Fin R), (if (fixSet π).card = 0 then 6 else 0) =
        6 * (derangements R).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
      congr 1; ext π
      simp only [derangements, fixSet, mem_filter, mem_univ, true_and, card_eq_zero,
        filter_eq_empty_iff]
      exact ⟨fun h i => h trivial, fun h i _ => h i⟩
    exact_mod_cast hnat
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [s0, s1, s2, s3, srhs] at hsum
  omega

/-! ### 3.2 Cycle Independent Set Count and Avoiding Bijection Count -/

/-- Independent set on the cyclic `4*R`-graph `Fin (4*R)`. -/
def CycleIndep (R : ℕ) (I : Finset (Fin (4 * R))) : Prop :=
  ∀ i : Fin (4 * R), ¬ (i ∈ I ∧ ⟨(i.val + 1) % (4 * R), Nat.mod_lt _ (Fin.pos i)⟩ ∈ I)

/-- Helper: independent sets of size `m` on the path `0..N-1` inject into `powersetCard m (range (N + 1 - m))`. -/
private theorem path_indep_card_le (N m : ℕ) :
    #{I : Finset (Fin N) | I.card = m ∧ ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val} ≤
      (N + 1 - m).choose m := by
  by_cases hm : N + 1 < m
  · have hempty : (univ.filter fun I : Finset (Fin N) => I.card = m ∧
        ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val) = ∅ := by
      ext I; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hc, _⟩
      have := card_le_univ I; rw [Fintype.card_fin] at this; omega
    change (univ.filter fun I : Finset (Fin N) => I.card = m ∧
        ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val).card ≤ _
    rw [hempty, card_empty]; exact Nat.zero_le _
  let compress (I : Finset (Fin N)) : Finset ℕ :=
    I.image fun x => x.val - (I.filter fun y => y.val < x.val).card
  rw [← card_range (N + 1 - m), ← card_powersetCard]
  refine card_le_card_of_injOn compress ?_ ?_
  · intro I hI
    obtain ⟨hcard, hgap⟩ := (mem_filter.mp hI).2
    have hlt_lt : ∀ x ∈ I, ∀ y ∈ I, x.val < y.val →
        x.val - (I.filter fun z => z.val < x.val).card <
        y.val - (I.filter fun z => z.val < y.val).card := by
      intro x hx y hy hxy
      have hne : x.val + 1 ≠ y.val := hgap x y hx hy
      have hsub : insert x (I.filter fun z => z.val < x.val) ⊆ I.filter fun z => z.val < y.val := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨hx, hxy⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hz').1, (mem_filter.mp hz').2.trans hxy⟩
      have hnot : x ∉ I.filter fun z => z.val < x.val := by simp
      have hcard_lt : (I.filter fun z => z.val < x.val).card + 1 ≤
          (I.filter fun z => z.val < y.val).card := by
        rw [← card_insert_of_notMem hnot]; exact card_le_card hsub
      -- Wait: we also need `y.val - rank(y) > x.val - rank(x)`, i.e., `rank(y) - rank(x) < y.val - x.val`.
      -- Every element `z ∈ I` with `x.val ≤ z.val < y.val` has `z.val ∈ [x.val, y.val - 1]` and
      -- `x.val + 1` is NOT in `I` (and `x.val + 1 < y.val` since `x.val + 1 ≠ y.val`),
      -- so there are at most `(y.val - x.val) - 1` elements of `I` in `[x.val, y.val)`!
      have hdiff : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).card <
          y.val - x.val := by
        have hsub2 : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).image
            Fin.val ⊆ (Ico x.val y.val).erase (x.val + 1) := by
          intro v hv
          rcases mem_image.mp hv with ⟨z, hz, rfl⟩
          rw [mem_sdiff, mem_filter, mem_filter] at hz
          refine mem_erase.mpr ⟨fun heq => hgap x z hx hz.1.1 heq.symm, mem_Ico.mpr ⟨?_, hz.1.2⟩⟩
          by_contra hlt'; exact hz.2 ⟨hz.1.1, by omega⟩
        have hcard2 := card_le_card hsub2
        rw [card_image_of_injective _ Fin.val_injective,
          card_erase_of_mem (mem_Ico.mpr ⟨by omega, by omega⟩), Nat.card_Ico] at hcard2
        omega
      have hsub3 : I.filter (fun z => z.val < x.val) ⊆ I.filter (fun z => z.val < y.val) :=
        fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩
      have hsdiff := card_sdiff_of_subset hsub3
      have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
        have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
          intro v hv; rcases mem_image.mp hv with ⟨z, hz, rfl⟩
          exact mem_range.mpr (mem_filter.mp hz).2
        have := card_le_card hsub4
        rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
      omega
    have hinj : Set.InjOn (fun x : Fin N => x.val - (I.filter fun y => y.val < x.val).card) I := by
      intro x hx y hy heq
      rcases lt_trichotomy x.val y.val with h | h | h
      · exact ((hlt_lt x hx y hy h).ne heq).elim
      · exact Fin.ext h
      · exact ((hlt_lt y hy x hx h).ne heq.symm).elim
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      rcases mem_image.mp hv with ⟨x, hx, rfl⟩
      refine mem_range.mpr ?_
      -- Elements of `I` with `z.val ≥ x.val` are in `[x.val, N-1]` and none can be adjacent,
      -- Wait: even simpler: `(I.filter (z.val > x.val)).card ≤ (N - 1 - x.val)` and actually
      -- `x.val - #{z ∈ I | z < x} + #{z ∈ I | z ≥ x} ≤ N`:
      -- Wait: `#{z ∈ I | z > x}` elements lie in `[x+2, N-1]` (since `x+1 ∉ I`!)...
      -- Let's prove `x.val + #{z ∈ I | z > x} ≤ N - 1` when `#{z ∈ I | z > x} ≥ 1`,
      -- OR directly: `I.card = #{z < x} + 1 + #{z > x}`, and `#{z > x} ≤ N - 1 - x.val`?
      -- Wait: if `x = N - 1`, `#{z > x} = 0`, so `x - #{z < x} = N - 1 - (m - 1) = N - m < N + 1 - m`!
      -- And if `#{z > x} > 0`, let `y` be the max of `I`: by `hlt_lt`, `compress x < compress y ≤ N - m`!
      by_cases hmax : ∀ y ∈ I, y.val ≤ x.val
      · have heq_f : I.filter (fun z => z.val < x.val) = I.erase x := by
          ext z; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hz, hlt⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hz⟩
          · rintro ⟨hne, hz⟩; have := hmax z hz
            exact ⟨hz, lt_of_le_of_ne this fun h => hne (Fin.ext h)⟩
        rw [heq_f, card_erase_of_mem hx, hcard]
        have hxlt : x.val < N := x.isLt
        have hmpos : 1 ≤ m := by rw [← hcard]; exact card_pos.mpr ⟨x, hx⟩
        have hle_x : (I.erase x).card ≤ x.val := by
          rw [← heq_f]
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        rw [card_erase_of_mem hx, hcard] at hle_x
        omega
      · push Not at hmax
        obtain ⟨y₀, hy₀, hxy₀⟩ := hmax
        obtain ⟨y, hyI, hymax⟩ := exists_max_image I Fin.val ⟨y₀, hy₀⟩
        have hxy : x.val < y.val := lt_of_lt_of_le hxy₀ (hymax y₀ hy₀)
        have hlt_xy := hlt_lt x hx y hyI hxy
        have heq_f : I.filter (fun z => z.val < y.val) = I.erase y := by
          ext z; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hz, hlt⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hz⟩
          · rintro ⟨hne, hz⟩; have := hymax z hz
            exact ⟨hz, lt_of_le_of_ne this fun h => hne (Fin.ext h)⟩
        rw [heq_f, card_erase_of_mem hyI, hcard] at hlt_xy
        have hylt : y.val < N := y.isLt
        have hmpos : 1 ≤ m := by rw [← hcard]; exact card_pos.mpr ⟨x, hx⟩
        omega
    · rw [card_image_of_injOn hinj, hcard]
  · -- Injectivity of `compress`: given `compress I`, `x ∈ I` has `x.val = c + rank(c)` where `rank` is the same!
    intro I₁ hI₁ I₂ hI₂ heq
    have recover : ∀ (I : Finset (Fin N)),
        (∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val) →
        I.image Fin.val = (compress I).image fun c => c + ((compress I).filter (· < c)).card := by
      intro I hgap
      have hlt_lt : ∀ x ∈ I, ∀ y ∈ I, x.val < y.val →
          x.val - (I.filter fun z => z.val < x.val).card <
          y.val - (I.filter fun z => z.val < y.val).card := by
        intro x hx y hy hxy
        have hdiff : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).card <
            y.val - x.val := by
          have hsub2 : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).image
              Fin.val ⊆ (Ico x.val y.val).erase (x.val + 1) := by
            intro v hv
            rcases mem_image.mp hv with ⟨z, hz, rfl⟩
            rw [mem_sdiff, mem_filter, mem_filter] at hz
            refine mem_erase.mpr ⟨fun h => hgap x z hx hz.1.1 h.symm, mem_Ico.mpr ⟨?_, hz.1.2⟩⟩
            by_contra hlt'; exact hz.2 ⟨hz.1.1, by omega⟩
          have hcard2 := card_le_card hsub2
          have hne : x.val + 1 ≠ y.val := hgap x y hx hy
          rw [card_image_of_injective _ Fin.val_injective,
            card_erase_of_mem (mem_Ico.mpr ⟨by omega, by omega⟩), Nat.card_Ico] at hcard2
          omega
        have hsub3 : I.filter (fun z => z.val < x.val) ⊆ I.filter (fun z => z.val < y.val) :=
          fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩
        have hsdiff := card_sdiff_of_subset hsub3
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro v hv; rcases mem_image.mp hv with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
      ext v
      simp only [mem_image, compress]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.val - (I.filter fun z => z.val < x.val).card, ⟨x, hx, rfl⟩, ?_⟩
        have hrank : ((I.image fun z => z.val - (I.filter fun w => w.val < z.val).card).filter
            (· < x.val - (I.filter fun z => z.val < x.val).card)).card =
            (I.filter fun z => z.val < x.val).card := by
          refine (card_bij (fun z _ => z.val - (I.filter fun w => w.val < z.val).card) ?_ ?_ ?_).symm
          · intro z hz
            obtain ⟨hzI, hzx⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_image_of_mem _ hzI, hlt_lt z hzI x hx hzx⟩
          · intro z₁ hz₁ z₂ hz₂ h
            rcases lt_trichotomy z₁.val z₂.val with hlt | heq' | hlt
            · exact ((hlt_lt z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 hlt).ne h).elim
            · exact Fin.ext heq'
            · exact ((hlt_lt z₂ (mem_filter.mp hz₂).1 z₁ (mem_filter.mp hz₁).1 hlt).ne h.symm).elim
          · intro c hc
            obtain ⟨hcimg, hclt⟩ := mem_filter.mp hc
            obtain ⟨z, hzI, rfl⟩ := mem_image.mp hcimg
            refine ⟨z, mem_filter.mpr ⟨hzI, ?_⟩, rfl⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
            · rw [Fin.ext hEq] at hclt; exact lt_irrefl _ hclt
            · exact (lt_asymm hclt (hlt_lt x hx z hzI hgt)).elim
        rw [hrank]
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
      · rintro ⟨c, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have hrank : ((I.image fun z => z.val - (I.filter fun w => w.val < z.val).card).filter
            (· < x.val - (I.filter fun z => z.val < x.val).card)).card =
            (I.filter fun z => z.val < x.val).card := by
          refine (card_bij (fun z _ => z.val - (I.filter fun w => w.val < z.val).card) ?_ ?_ ?_).symm
          · intro z hz
            obtain ⟨hzI, hzx⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_image_of_mem _ hzI, hlt_lt z hzI x hx hzx⟩
          · intro z₁ hz₁ z₂ hz₂ h
            rcases lt_trichotomy z₁.val z₂.val with hlt | heq' | hlt
            · exact ((hlt_lt z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 hlt).ne h).elim
            · exact Fin.ext heq'
            · exact ((hlt_lt z₂ (mem_filter.mp hz₂).1 z₁ (mem_filter.mp hz₁).1 hlt).ne h.symm).elim
          · intro c hc
            obtain ⟨hcimg, hclt⟩ := mem_filter.mp hc
            obtain ⟨z, hzI, rfl⟩ := mem_image.mp hcimg
            refine ⟨z, mem_filter.mpr ⟨hzI, ?_⟩, rfl⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
            · rw [Fin.ext hEq] at hclt; exact lt_irrefl _ hclt
            · exact (lt_asymm hclt (hlt_lt x hx z hzI hgt)).elim
        rw [hrank]
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
    have h1 := recover I₁ (mem_filter.mp hI₁).2.2
    have h2 := recover I₂ (mem_filter.mp hI₂).2.2
    rw [heq] at h1
    have himg : I₁.image Fin.val = I₂.image Fin.val := h1.trans h2.symm
    ext x
    have hx := Finset.ext_iff.mp himg x.val
    simp only [mem_image] at hx
    constructor
    · intro h; obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩; exact (Fin.ext hyx) ▸ hy
    · intro h; obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩; exact (Fin.ext hyx) ▸ hy

/-- At most `2 * (2*R + l).choose (2*l)` independent sets of size `2*R - l` on the `4*R`-cycle. -/
theorem cycleIndep_card_le {R l : ℕ} (hR : 1 ≤ R) (hl : l ≤ 2 * R) :
    #{I : Finset (Fin (4 * R)) | CycleIndep R I ∧ I.card = 2 * R - l} ≤
      2 * (2 * R + l).choose (2 * l) := by
  let S := univ.filter fun I : Finset (Fin (4 * R)) => CycleIndep R I ∧ I.card = 2 * R - l
  have hzero : (0 : ℕ) < 4 * R := by omega
  let z0 : Fin (4 * R) := ⟨0, hzero⟩
  let S0 := S.filter fun I => z0 ∉ I
  let S1 := S.filter fun I => z0 ∈ I
  have hsplit : S.card = S0.card + S1.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext I; simp only [S0, S1, mem_union, mem_filter]; tauto
    · exact disjoint_left.mpr fun I h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  -- Bound `S0.card ≤ (2*R + l).choose (2*l)` via `path_indep_card_le (4*R - 1) (2*R - l)`.
  have hS0 : S0.card ≤ (2 * R + l).choose (2 * l) := by
    let shift (I : Finset (Fin (4 * R))) : Finset (Fin (4 * R - 1)) :=
      I.biUnion fun x => if h : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
    have hle : S0.card ≤ #{J : Finset (Fin (4 * R - 1)) | J.card = 2 * R - l ∧
        ∀ i j : Fin (4 * R - 1), i ∈ J → j ∈ J → i.val + 1 ≠ j.val} := by
      refine card_le_card_of_injOn shift ?_ ?_
      · intro I hI
        obtain ⟨hIS, h0⟩ := mem_filter.mp hI
        obtain ⟨hcyc, hcard⟩ := (mem_filter.mp hIS).2
        have hpos : ∀ x ∈ I, 0 < x.val := fun x hx =>
          Nat.pos_of_ne_zero fun h => h0 ((show z0 = x from Fin.ext h.symm) ▸ hx)
        have hmem_shift : ∀ y : Fin (4 * R - 1), y ∈ shift I ↔
            (⟨y.val + 1, by omega⟩ : Fin (4 * R)) ∈ I := by
          intro y; simp only [shift, mem_biUnion]
          constructor
          · rintro ⟨x, hxI, hxy⟩
            have hxp := hpos x hxI
            rw [dite_eq_left hxp, mem_singleton] at hxy
            have hv := congrArg Fin.val hxy
            simp only at hv
            have : (⟨y.val + 1, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only; omega)
            rwa [this]
          · intro hyI
            refine ⟨⟨y.val + 1, by omega⟩, hyI, ?_⟩
            rw [dite_eq_left (by omega : 0 < y.val + 1), mem_singleton]
            ext; simp
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rw [← hcard]
          refine card_bij (fun y _ => (⟨y.val + 1, by omega⟩ : Fin (4 * R))) ?_ ?_ ?_
          · intro y hy; exact (hmem_shift y).mp hy
          · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          · intro x hx
            have hxp := hpos x hx
            refine ⟨⟨x.val - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            rw [hmem_shift]; convert hx using 1; ext; dsimp only; omega
        · intro i j hi hj hadj
          have hi' := (hmem_shift i).mp hi
          have hj' := (hmem_shift j).mp hj
          refine hcyc ⟨i.val + 1, by omega⟩ ⟨hi', ?_⟩
          have hmod : (i.val + 1 + 1) % (4 * R) = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          convert hj' using 1; exact Fin.ext hmod
      · intro I₁ hI₁ I₂ hI₂ heq
        have h0₁ := (mem_filter.mp hI₁).2
        have h0₂ := (mem_filter.mp hI₂).2
        ext x
        by_cases hx0 : x.val = 0
        · have hx : x = z0 := Fin.ext hx0; rw [hx]; simp [h0₁, h0₂]
        · have hxp : 0 < x.val := Nat.pos_of_ne_zero hx0
          let y : Fin (4 * R - 1) := ⟨x.val - 1, by omega⟩
          have hmem : ∀ I, z0 ∉ I → (y ∈ shift I ↔ x ∈ I) := fun I h0 => by
            simp only [shift, mem_biUnion]
            constructor
            · rintro ⟨w, hwI, hwy⟩
              have hwp : 0 < w.val := Nat.pos_of_ne_zero fun h =>
                h0 ((show z0 = w from Fin.ext h.symm) ▸ hwI)
              rw [dite_eq_left hwp, mem_singleton] at hwy
              have hv := congrArg Fin.val hwy; simp [y] at hv
              have : x = w := Fin.ext (by omega)
              rwa [this]
            · intro hxI
              refine ⟨x, hxI, ?_⟩
              rw [dite_eq_left hxp, mem_singleton]
          rw [← hmem I₁ h0₁, ← hmem I₂ h0₂, heq]
    have hp := hle.trans (path_indep_card_le (4 * R - 1) (2 * R - l))
    have hsub : 4 * R - 1 + 1 - (2 * R - l) = 2 * R + l := by omega
    rw [hsub, ← Nat.choose_symm (by omega : 2 * R - l ≤ 2 * R + l),
      show 2 * R + l - (2 * R - l) = 2 * l by omega] at hp
    exact hp
  -- Bound `S1.card ≤ (2*R + l).choose (2*l)` via `path_indep_card_le (4*R - 3) (2*R - l - 1)`.
  have hS1 : S1.card ≤ (2 * R + l).choose (2 * l) := by
    by_cases hm0 : 2 * R - l = 0
    · have hempty : S1 = ∅ := by
        ext I; simp only [S1, S, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨_, hc⟩, h0⟩
        have := card_pos.mpr ⟨z0, h0⟩; omega
      rw [hempty, card_empty]; exact Nat.zero_le _
    let shift2 (I : Finset (Fin (4 * R))) : Finset (Fin (4 * R - 3)) :=
      I.biUnion fun x => if h : 2 ≤ x.val ∧ x.val < 4 * R - 1 then {⟨x.val - 2, by omega⟩} else ∅
    have hle : S1.card ≤ #{J : Finset (Fin (4 * R - 3)) | J.card = 2 * R - l - 1 ∧
        ∀ i j : Fin (4 * R - 3), i ∈ J → j ∈ J → i.val + 1 ≠ j.val} := by
      refine card_le_card_of_injOn shift2 ?_ ?_
      · intro I hI
        obtain ⟨hIS, h0⟩ := mem_filter.mp hI
        obtain ⟨hcyc, hcard⟩ := (mem_filter.mp hIS).2
        have hnot1 : (⟨1, by omega⟩ : Fin (4 * R)) ∉ I := fun h1 =>
          hcyc z0 ⟨h0, by convert h1 using 1; ext; simp [z0, Nat.mod_eq_of_lt (by omega : 1 < 4 * R)]⟩
        have hnotlast : (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) ∉ I := fun hlast =>
          hcyc ⟨4 * R - 1, by omega⟩ ⟨hlast, by
            convert h0 using 1; ext; simp [z0, show 4 * R - 1 + 1 = 4 * R by omega]⟩
        have hrange : ∀ x ∈ I.erase z0, 2 ≤ x.val ∧ x.val < 4 * R - 1 := by
          intro x hx
          obtain ⟨hne, hxI⟩ := mem_erase.mp hx
          have hx0 : x.val ≠ 0 := fun h => hne (Fin.ext h)
          have hx1 : x.val ≠ 1 := fun h =>
            hnot1 ((show (⟨1, by omega⟩ : Fin (4 * R)) = x from Fin.ext h.symm) ▸ hxI)
          have hxl : x.val ≠ 4 * R - 1 := fun h =>
            hnotlast ((show (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) = x from Fin.ext h.symm) ▸ hxI)
          omega
        have hmem_shift : ∀ y : Fin (4 * R - 3), y ∈ shift2 I ↔
            (⟨y.val + 2, by omega⟩ : Fin (4 * R)) ∈ I := by
          intro y; simp only [shift2, mem_biUnion]
          constructor
          · rintro ⟨x, hxI, hxy⟩
            by_cases hr : 2 ≤ x.val ∧ x.val < 4 * R - 1
            · rw [dite_eq_left hr, mem_singleton] at hxy
              have hv := congrArg Fin.val hxy; simp at hv
              have : (⟨y.val + 2, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only; omega)
              rwa [this]
            · rw [dite_eq_right hr] at hxy; exact (notMem_empty _ hxy).elim
          · intro hyI
            refine ⟨⟨y.val + 2, by omega⟩, hyI, ?_⟩
            rw [dite_eq_left (by omega : 2 ≤ y.val + 2 ∧ y.val + 2 < 4 * R - 1), mem_singleton]
            ext; simp
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · have her : (I.erase z0).card = 2 * R - l - 1 := by rw [card_erase_of_mem h0, hcard]
          rw [← her]
          refine card_bij (fun y _ => (⟨y.val + 2, by omega⟩ : Fin (4 * R))) ?_ ?_ ?_
          · intro y hy
            exact mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [z0] at this,
              (hmem_shift y).mp hy⟩
          · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          · intro x hx
            have hr := hrange x hx
            refine ⟨⟨x.val - 2, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            rw [hmem_shift]; convert (mem_erase.mp hx).2 using 1; ext; dsimp only; omega
        · intro i j hi hj hadj
          have hi' := (hmem_shift i).mp hi
          have hj' := (hmem_shift j).mp hj
          refine hcyc ⟨i.val + 2, by omega⟩ ⟨hi', ?_⟩
          have hmod : (i.val + 2 + 1) % (4 * R) = j.val + 2 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          convert hj' using 1; exact Fin.ext hmod
      · intro I₁ hI₁ I₂ hI₂ heq
        have h0₁ := (mem_filter.mp hI₁).2
        have h0₂ := (mem_filter.mp hI₂).2
        have hcyc₁ := (mem_filter.mp (mem_filter.mp hI₁).1).2.1
        have hcyc₂ := (mem_filter.mp (mem_filter.mp hI₂).1).2.1
        have hnot1 : ∀ I, CycleIndep R I → z0 ∈ I → (⟨1, by omega⟩ : Fin (4 * R)) ∉ I :=
          fun I hc h0 h1 => hc z0 ⟨h0, by
            convert h1 using 1; ext; simp [z0, Nat.mod_eq_of_lt (by omega : 1 < 4 * R)]⟩
        have hnotl : ∀ I, CycleIndep R I → z0 ∈ I → (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) ∉ I :=
          fun I hc h0 hl' => hc ⟨4 * R - 1, by omega⟩ ⟨hl', by
            convert h0 using 1; ext; simp [z0, show 4 * R - 1 + 1 = 4 * R by omega]⟩
        ext x
        by_cases hx0 : x.val = 0
        · rw [show x = z0 from Fin.ext hx0]; simp [h0₁, h0₂]
        · by_cases hx1 : x.val = 1
          · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1]
            simp [hnot1 I₁ hcyc₁ h0₁, hnot1 I₂ hcyc₂ h0₂]
          · by_cases hxl : x.val = 4 * R - 1
            · rw [show x = ⟨4 * R - 1, by omega⟩ from Fin.ext hxl]
              simp [hnotl I₁ hcyc₁ h0₁, hnotl I₂ hcyc₂ h0₂]
            · let y : Fin (4 * R - 3) := ⟨x.val - 2, by omega⟩
              have hmem : ∀ I, (y ∈ shift2 I ↔ x ∈ I) := fun I => by
                simp only [shift2, mem_biUnion]
                constructor
                · rintro ⟨w, hwI, hwy⟩
                  by_cases hr : 2 ≤ w.val ∧ w.val < 4 * R - 1
                  · rw [dite_eq_left hr, mem_singleton] at hwy
                    have hv := congrArg Fin.val hwy; simp [y] at hv
                    have : x = w := Fin.ext (by omega)
                    rwa [this]
                  · rw [dite_eq_right hr] at hwy; exact (notMem_empty _ hwy).elim
                · intro hxI
                  refine ⟨x, hxI, ?_⟩
                  rw [dite_eq_left (by omega : 2 ≤ x.val ∧ x.val < 4 * R - 1), mem_singleton]
              rw [← hmem I₁, ← hmem I₂, heq]
    have hp := hle.trans (path_indep_card_le (4 * R - 3) (2 * R - l - 1))
    have hsub : 4 * R - 3 + 1 - (2 * R - l - 1) = 2 * R + l - 1 := by omega
    rw [hsub, ← Nat.choose_symm (by omega : 2 * R - l - 1 ≤ 2 * R + l - 1),
      show 2 * R + l - 1 - (2 * R - l - 1) = 2 * l by omega] at hp
    exact hp.trans (Nat.choose_le_choose (2 * l) (by omega))
  change S.card ≤ 2 * (2 * R + l).choose (2 * l)
  omega

/-- Number of permutations `π : Equiv.Perm (Fin R)` mapping `A` disjointly from `C`. -/
theorem avoidBijection_card {R : ℕ} (A C : Finset (Fin R)) :
    #{π : Equiv.Perm (Fin R) | ∀ i ∈ A, π i ∉ C} =
      (R - C.card).descFactorial A.card * (R - A.card).factorial := by
  -- Induction on `A` using `Finset.induction_on`? Better: fibre over `f : ↥A ↪ ↥(univ \ C)`.
  let Good := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ A, π i ∉ C
  let Emb := (↥A ↪ ↥(univ \ C))
  let restrict (π : ↥Good) : Emb :=
    ⟨fun x => ⟨π.val x.val, mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp π.property).2 x.val x.property⟩⟩,
     fun x y h => Subtype.ext (π.val.injective (congrArg Subtype.val h))⟩
  have hfibre : ∀ f : Emb, #{π : ↥Good | restrict π = f} = (R - A.card).factorial := by
    intro f
    let img : Finset (Fin R) := univ.image fun x : ↥A => (f x).val
    have himg_card : img.card = A.card := by
      rw [card_image_of_injective _ (fun x y h => f.injective (Subtype.ext h)),
        card_univ, Fintype.card_coe]
    let e : {π : ↥Good // restrict π = f} ≃ ({i : Fin R // i ∉ A} ≃ {j : Fin R // j ∉ img}) :=
      { toFun := fun ⟨⟨π, hπ⟩, hf⟩ =>
          { toFun := fun ⟨i, hi⟩ => ⟨π i, fun hmem => by
              rcases mem_image.mp hmem with ⟨x, _, hx⟩
              have hfx : π x.val = (f x).val := by
                have := congrFun (congrArg DFunLike.coe hf) x
                exact congrArg Subtype.val this
              exact hi ((π.injective (hx.symm.trans hfx.symm)) ▸ x.property)⟩
            invFun := fun ⟨j, hj⟩ => ⟨π.symm j, fun hmem => hj (by
              have hfx : π (π.symm j) = (f ⟨π.symm j, hmem⟩).val := by
                have := congrFun (congrArg DFunLike.coe hf) ⟨π.symm j, hmem⟩
                exact congrArg Subtype.val this
              rw [Equiv.apply_symm_apply] at hfx
              exact mem_image.mpr ⟨⟨π.symm j, hmem⟩, mem_univ _, hfx.symm⟩)⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (π.apply_symm_apply j) }
        invFun := fun τ =>
          let fwd (i : Fin R) : Fin R := if h : i ∈ A then (f ⟨i, h⟩).val else (τ ⟨i, h⟩).val
          have hfinj : Function.Injective fwd := by
            intro i₁ i₂ heq
            by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
            · simp only [fwd, dite_eq_left h1, dite_eq_left h2] at heq
              exact congrArg Subtype.val (f.injective (Subtype.ext heq))
            · simp only [fwd, dite_eq_left h1, dite_eq_right h2] at heq
              exact ((τ ⟨i₂, h2⟩).property (heq ▸ mem_image.mpr ⟨⟨i₁, h1⟩, mem_univ _, rfl⟩)).elim
            · simp only [fwd, dite_eq_right h1, dite_eq_left h2] at heq
              exact ((τ ⟨i₁, h1⟩).property (heq.symm ▸ mem_image.mpr ⟨⟨i₂, h2⟩, mem_univ _, rfl⟩)).elim
            · simp only [fwd, dite_eq_right h1, dite_eq_right h2] at heq
              exact congrArg Subtype.val (τ.injective (Subtype.ext heq))
          let π : Equiv.Perm (Fin R) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfinj)
          ⟨⟨π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
              change fwd i ∉ C
              simp only [fwd, dite_eq_left hi]
              exact (mem_sdiff.mp (f ⟨i, hi⟩).property).2⟩⟩,
           by
             ext x
             simp only [restrict, Function.Embedding.coeFn_mk, π, Equiv.ofBijective_apply,
               fwd, dite_eq_left x.property]⟩
        left_inv := fun ⟨⟨π, hπ⟩, hf⟩ => by
          apply Subtype.ext; apply Subtype.ext; ext i
          simp only [Equiv.ofBijective_apply]
          by_cases h : i ∈ A
          · simp only [dite_eq_left h]
            have := congrFun (congrArg DFunLike.coe hf) ⟨i, h⟩
            exact congrArg Fin.val (congrArg Subtype.val this).symm
          · simp [h]
        right_inv := fun τ => by
          ext ⟨i, hi⟩
          simp only [Equiv.coe_fn_mk, Equiv.ofBijective_apply, dite_eq_right hi] }
    have hcard_eq : Fintype.card {i : Fin R // i ∉ A} = Fintype.card {j : Fin R // j ∉ img} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, himg_card]
    have hcard_l : Fintype.card {i : Fin R // i ∉ A} = R - A.card := by
      simp [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_e := Fintype.card_congr e
    rw [Fintype.card_subtype] at hcard_e
    rw [hcard_e, Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), hcard_l]
  have htotal : Good.card = ∑ f : Emb, #{π : ↥Good | restrict π = f} := by
    rw [← Fintype.card_coe, ← card_univ]
    rw [card_eq_sum_card_fiberwise (f := restrict) (t := univ) (fun _ _ => mem_univ _)]
  rw [htotal, sum_congr rfl fun f _ => hfibre f, sum_const, card_univ, smul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]

/-! ### 3.3 Elementary Stirling Bounds and the Entropy Gap at `δ = 4/25` -/

/-- Elementary Stirling lower bound: `(n / e)^n ≤ n!` for all `n : ℕ`. -/
theorem stirling_lower (n : ℕ) : (n : ℝ) ^ n / Real.exp n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
      rw [div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hstep : ((n + 1 : ℝ) / n) ^ n ≤ Real.exp 1 := by
      have h1 : (n + 1 : ℝ) / n = 1 + 1 / n := by field_simp
      rw [h1]
      calc (1 + 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
            gcongr; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        _ = Real.exp (n * (1 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp (n + 1 : ℕ) ≤
        ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ n / Real.exp n) := by
      push_cast
      rw [pow_succ, Real.exp_add, div_le_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have hmul : (n + 1 : ℝ) ^ n = (n : ℝ) ^ n * ((n + 1 : ℝ) / n) ^ n := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hnpos.ne')]
      calc (n + 1 : ℝ) ^ n * (n + 1)
          = (n + 1) * (n : ℝ) ^ n * ((n + 1 : ℝ) / n) ^ n := by rw [hmul]; ring
        _ ≤ (n + 1) * (n : ℝ) ^ n * Real.exp 1 := by
            gcongr
        _ = (n + 1) * ((n : ℝ) ^ n / Real.exp n) * (Real.exp n * Real.exp 1) := by
            field_simp [Real.exp_ne_zero]
    calc ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp (n + 1 : ℕ)
        ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ n / Real.exp n) := hpow
      _ ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by gcongr
      _ = ((n + 1).factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]

/-- Elementary Stirling upper bound: `n! ≤ e * (n + 1) * (n / e)^n` for all `n : ℕ`. -/
theorem stirling_upper (n : ℕ) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n + 1 : ℝ) * ((n : ℝ) ^ n / Real.exp n) := by
  -- Stronger form for `n ≥ 1`: `n! ≤ e * n * (n^n / exp n)`.
  suffices hpos : ∀ m : ℕ, 1 ≤ m →
      (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) ^ m / Real.exp m) by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, pow_zero, Real.exp_zero,
        div_one, mul_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    · refine (hpos n (Nat.pos_of_ne_zero hn)).trans ?_
      have hnn : (0 : ℝ) ≤ Real.exp 1 * ((n : ℝ) ^ n / Real.exp n) := by positivity
      nlinarith
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero 1)]
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hstep : Real.exp 1 ≤ ((m + 1 : ℝ) / m) ^ (m + 1) := by
      have h1 : (m : ℝ) / (m + 1) ≤ Real.exp (-(1 / (m + 1 : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (m + 1 : ℝ)))
        have heq : -(1 / (m + 1 : ℝ)) + 1 = (m : ℝ) / (m + 1) := by field_simp; ring
        linarith
      have h2 : Real.exp (1 / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) / m := by
        rw [Real.exp_neg] at h1
        have hpos1 : (0 : ℝ) < (m : ℝ) / (m + 1) := by positivity
        have := inv_anti₀ hpos1 h1
        rwa [inv_inv, inv_div] at this
      calc Real.exp 1 = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ))) := by
            congr 1; push_cast; field_simp
        _ = (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) := Real.exp_nat_mul _ _
        _ ≤ ((m + 1 : ℝ) / m) ^ (m + 1) := by gcongr
    calc ((m + 1).factorial : ℝ)
        = (m + 1 : ℝ) * (m.factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      _ ≤ (m + 1 : ℝ) * (Real.exp 1 * m * ((m : ℝ) ^ m / Real.exp m)) := by gcongr
      _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (m + 1) / Real.exp (m + 1 : ℕ)) := by
          push_cast
          rw [Real.exp_add]
          have hpow : ((m + 1 : ℝ) / m) ^ (m + 1) = (m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ (m + 1) :=
            div_pow _ _ _
          rw [hpow] at hstep
          have hm1 : (m : ℝ) ^ (m + 1) = (m : ℝ) ^ m * m := pow_succ _ _
          have hexp : Real.exp 1 * ((m : ℝ) ^ m * m) ≤ (m + 1 : ℝ) ^ (m + 1) := by
            rw [← hm1, ← le_div_iff₀ (pow_pos hmpos _)]; exact hstep
          have hdiv : (m + 1 : ℝ) * (Real.exp 1 * m * ((m : ℝ) ^ m / Real.exp m)) =
              Real.exp 1 * (m + 1) * (Real.exp 1 * ((m : ℝ) ^ m * m)) / (Real.exp m * Real.exp 1) := by
            field_simp [Real.exp_ne_zero]
          rw [hdiv, mul_div_assoc]
          gcongr

/-- `x * log x` extended by `0` at `x ≤ 0`. -/
def xlogx (x : ℝ) : ℝ := if x ≤ 0 then 0 else x * Real.log x

/-- `g(u) = (1 + u) * log ((1 + u) / 2) - u * log u`. -/
def gEnt (u : ℝ) : ℝ := (1 + u) * Real.log ((1 + u) / 2) - xlogx u

/-- `H(z) = ((1 + z) * log (1 + z) + (1 - z) * log (1 - z)) / 2`. -/
def HEnt (z : ℝ) : ℝ := (xlogx (1 + z) + xlogx (1 - z)) / 2

/-- `W(z) = (2 + z) * log (2 + z) - 2*z * log (2*z) - (2 - z) * log (2 - z)`. -/
def WEnt (z : ℝ) : ℝ := (2 + z) * Real.log (2 + z) - xlogx (2 * z) - (2 - z) * Real.log (2 - z)

set_option exponentiation.threshold 1000 in
/-- Exact numerical entropy gap at `δ = 4/25`: `W(4/25) + 2*g(2/25) + H(4/25) ≤ -1/200`. -/
theorem entropy_gap_4_25 :
    WEnt (4 / 25) + 2 * gEnt (2 / 25) + HEnt (4 / 25) ≤ -(1 / 200 : ℝ) := by
  have h50 : 50 * (WEnt (4 / 25) + 2 * gEnt (2 / 25) + HEnt (4 / 25)) =
      Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    conv_lhs => unfold WEnt gEnt HEnt xlogx; norm_num
    have l54 : Real.log (54 / 25 : ℝ) = Real.log 2 + 3 * Real.log 3 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (54 : ℝ) = 2 * 3 ^ 3 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
    have l8 : Real.log (8 / 25 : ℝ) = 3 * Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; ring
    have l46 : Real.log (46 / 25 : ℝ) = Real.log 2 + Real.log 23 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (46 : ℝ) = 2 * 23 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have l27 : Real.log (27 / 50 : ℝ) = 3 * Real.log 3 - Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
    have l2 : Real.log (2 / 25 : ℝ) = Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; ring
    have l29 : Real.log (29 / 25 : ℝ) = Real.log 29 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; ring
    have l21 : Real.log (21 / 25 : ℝ) = Real.log 3 + Real.log 7 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (21 : ℝ) = 3 * 7 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    rw [l54, l8, l46, l27, l2, l29, l21]
    push_cast
    ring
  have hrat : ((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : 4 * (3 ^ 669 * 7 ^ 21 * 29 ^ 29) ≤ 3 * (2 ^ 148 * 5 ^ 300 * 23 ^ 92) := by
      norm_num
    have hreal : (4 : ℝ) * (3 ^ 669 * 7 ^ 21 * 29 ^ 29) ≤ 3 * (2 ^ 148 * 5 ^ 300 * 23 ^ 92) := by
      exact_mod_cast hnat
    linarith
  have hlog : Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92)) ≤
      -(1 / 4 : ℝ) := by
    calc Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92))
        ≤ Real.log (3 / 4 : ℝ) := Real.log_le_log (by positivity) hrat
      _ ≤ (3 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = -(1 / 4 : ℝ) := by norm_num
  linarith

/-! ### 3.4 Monotonicity and Concavity of `gEnt`, `HEnt`, `WEnt` -/

private theorem continuousOn_xlogx : ContinuousOn xlogx (Set.Ici 0) := by
  have hc : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  refine hc.continuousOn.congr fun x hx => ?_
  simp only [Set.mem_Ici] at hx
  unfold xlogx
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm h hx
    simp [hx0]
  · rfl

private theorem hasDerivAt_xlogx {x : ℝ} (hx : 0 < x) :
    HasDerivAt xlogx (Real.log x + 1) x := by
  have heq : xlogx =ᶠ[nhds x] fun y => y * Real.log y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [xlogx, not_le.mpr hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  refine h.congr_deriv ?_
  have hxne : x ≠ 0 := hx.ne'
  field_simp

private theorem hasDerivAt_gEnt {x : ℝ} (hx : 0 < x) :
    HasDerivAt gEnt (Real.log ((1 + x) / 2) - Real.log x) x := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun u : ℝ => (1 + u) / 2) (1 / 2) x := h1.div_const 2
  have h3 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2))
      (1 * Real.log ((1 + x) / 2) + (1 + x) * (1 / 2 / ((1 + x) / 2))) x :=
    h1.mul (h2.log (by linarith : (1 + x) / 2 ≠ 0))
  have h4 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2))
      (Real.log ((1 + x) / 2) + 1) x := by
    refine h3.congr_deriv ?_
    have hne : (1 + x) ≠ 0 := by linarith
    field_simp
  have h5 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2) - xlogx u)
      ((Real.log ((1 + x) / 2) + 1) - (Real.log x + 1)) x :=
    h4.sub (hasDerivAt_xlogx hx)
  exact h5.congr_deriv (by ring)

private theorem continuousOn_gEnt : ContinuousOn gEnt (Set.Ici 0) := by
  refine ContinuousOn.sub ?_ continuousOn_xlogx
  exact (continuousOn_const.add continuousOn_id).mul
    (Real.continuousOn_log.comp ((continuousOn_const.add continuousOn_id).div_const 2)
      fun x hx => by
        simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
        linarith)

private theorem gEnt_mono : MonotoneOn gEnt (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (f' := fun x => Real.log ((1 + x) / 2) - Real.log x)
    (continuousOn_gEnt.mono fun x hx => hx.1) ?_ ?_
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    exact (hasDerivAt_gEnt hx.1).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hge : x ≤ (1 + x) / 2 := by linarith
    linarith [Real.log_le_log hx.1 hge]

private theorem gEnt_add_le {u u' : ℝ} (hu0 : 0 ≤ u) (hu'0 : 0 ≤ u') (_hsum : u + u' ≤ 1) :
    gEnt u + gEnt u' ≤ 2 * gEnt ((u + u') / 2) := by
  let m : ℝ := (u + u') / 2
  let d : ℝ := |u - u'| / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hd0 : 0 ≤ d := by positivity
  have hdm : d ≤ m := by
    dsimp only [d, m]
    rcases le_or_gt u u' with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hpair : gEnt u + gEnt u' = gEnt (m - d) + gEnt (m + d) := by
    dsimp only [d, m]
    rcases le_or_gt u u' with h | h
    · rw [abs_of_nonpos (by linarith)]
      have h1 : (u + u') / 2 - -(u - u') / 2 = u := by ring
      have h2 : (u + u') / 2 + -(u - u') / 2 = u' := by ring
      rw [h1, h2]
    · rw [abs_of_pos (by linarith)]
      have h1 : (u + u') / 2 - (u - u') / 2 = u' := by ring
      have h2 : (u + u') / 2 + (u - u') / 2 = u := by ring
      rw [h1, h2, add_comm]
  rw [hpair]
  rcases eq_or_lt_of_le hm0 with hm0' | hmpos
  · have hd0' : d = 0 := by linarith
    rw [hd0', sub_zero, add_zero, two_mul]
  let φ : ℝ → ℝ := fun t => gEnt (m - t) + gEnt (m + t)
  let φ' : ℝ → ℝ := fun t =>
    -(Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) +
    (Real.log ((1 + (m + t)) / 2) - Real.log (m + t))
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) m) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) m) (f' := φ') ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => gEnt (m - t)) (Set.Icc (0 : ℝ) m) :=
        continuousOn_gEnt.comp (continuousOn_const.sub continuousOn_id) fun x hx => by
          simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
      have hc2 : ContinuousOn (fun t : ℝ => gEnt (m + t)) (Set.Icc (0 : ℝ) m) :=
        continuousOn_gEnt.comp (continuousOn_const.add continuousOn_id) fun x hx => by
          simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
      exact hc1.add hc2
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hd1 : HasDerivAt (fun s : ℝ => gEnt (m - s))
          ((Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) * (-1)) t :=
        (hasDerivAt_gEnt (by linarith : 0 < m - t)).comp t ((hasDerivAt_id t).const_sub m)
      have hd2 : HasDerivAt (fun s : ℝ => gEnt (m + s))
          ((Real.log ((1 + (m + t)) / 2) - Real.log (m + t)) * 1) t :=
        (hasDerivAt_gEnt (by linarith : 0 < m + t)).comp t ((hasDerivAt_id t).const_add m)
      exact ((hd1.add hd2).congr_deriv (by dsimp only [φ']; ring)).hasDerivWithinAt
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hmt : 0 < m - t := by linarith
      have hpt : 0 < m + t := by linarith
      have hlog1 : Real.log ((1 + (m + t)) / (2 * (m + t))) ≤
          Real.log ((1 + (m - t)) / (2 * (m - t))) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [Real.log_div (by linarith) (by positivity),
          Real.log_div (by linarith) (by positivity),
          Real.log_mul (by norm_num) hpt.ne',
          Real.log_mul (by norm_num) hmt.ne'] at hlog1
      change -(Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) +
        (Real.log ((1 + (m + t)) / 2) - Real.log (m + t)) ≤ 0
      rw [Real.log_div (by linarith) (by norm_num),
          Real.log_div (by linarith) (by norm_num)]
      linarith
  have hle := hanti ⟨le_rfl, hm0⟩ ⟨hd0, hdm⟩ hd0
  simpa [φ, two_mul] using hle

private theorem hasDerivAt_HEnt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt HEnt ((Real.log (1 + z) - Real.log (1 - z)) / 2) z := by
  have hd1 : HasDerivAt (fun x : ℝ => xlogx (1 + x)) ((Real.log (1 + z) + 1) * 1) z :=
    (hasDerivAt_xlogx (by linarith : 0 < 1 + z)).comp z ((hasDerivAt_id z).const_add 1)
  have hd2 : HasDerivAt (fun x : ℝ => xlogx (1 - x)) ((Real.log (1 - z) + 1) * (-1)) z :=
    (hasDerivAt_xlogx (by linarith : 0 < 1 - z)).comp z ((hasDerivAt_id z).const_sub 1)
  have h : HasDerivAt (fun x : ℝ => (xlogx (1 + x) + xlogx (1 - x)) / 2)
      (((Real.log (1 + z) + 1) * 1 + (Real.log (1 - z) + 1) * (-1)) / 2) z :=
    (hd1.add hd2).div_const 2
  exact h.congr_deriv (by ring)

private theorem continuousOn_HEnt : ContinuousOn HEnt (Set.Icc 0 1) := by
  refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2
  · exact continuousOn_xlogx.comp (continuousOn_const.add continuousOn_id)
      fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
  · exact continuousOn_xlogx.comp (continuousOn_const.sub continuousOn_id)
      fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith

private theorem HEnt_mono : MonotoneOn HEnt (Set.Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (f' := fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2) continuousOn_HEnt ?_ ?_
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    exact (hasDerivAt_HEnt hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have := Real.log_le_log (by linarith : 0 < 1 - x) (by linarith : 1 - x ≤ 1 + x)
    linarith

private theorem HEnt_scale_le {u v : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 + u) * HEnt (v / (1 + u)) ≤ HEnt v := by
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · simp [HEnt, xlogx]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp
  let ψ : ℝ → ℝ := fun t => t * HEnt (v / t)
  let ψ' : ℝ → ℝ := fun t => Real.log ((1 + v / t) * (1 - v / t)) / 2
  have hanti : AntitoneOn ψ (Set.Icc (1 : ℝ) (1 + u)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 : ℝ) (1 + u)) (f' := ψ') ?_ ?_ ?_
    · refine continuousOn_id.mul (continuousOn_HEnt.comp (continuousOn_const.div continuousOn_id
        fun t ht => by simp only [Set.mem_Icc] at ht ⊢; linarith) fun t ht => ?_)
      simp only [Set.mem_Icc] at ht ⊢
      have ht0 : 0 < t := by linarith
      exact ⟨by positivity, (div_le_one ht0).mpr (by linarith)⟩
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have ht0 : 0 < t := by linarith
      have hvt0 : 0 < v / t := div_pos hvpos ht0
      have hvt1 : v / t < 1 := (div_lt_one ht0).mpr (by linarith)
      have hd_div : HasDerivAt (fun s : ℝ => v / s) (-(v / t ^ 2)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).inv ht0.ne').const_mul v
      have hd : HasDerivAt ψ
          (1 * HEnt (v / t) + t * ((Real.log (1 + v / t) - Real.log (1 - v / t)) / 2 * -(v / t ^ 2))) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_HEnt hvt0 hvt1).comp t hd_div)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp only [ψ']
      set z := v / t
      have htz : t * (v / t ^ 2) = z := by simp only [z]; field_simp
      rw [Real.log_mul (by linarith) (by linarith)]
      unfold HEnt xlogx
      rw [ite_eq_right (by linarith : ¬ 1 + z ≤ 0), ite_eq_right (by linarith : ¬ 1 - z ≤ 0)]
      have h1 : t * ((Real.log (1 + z) - Real.log (1 - z)) / 2 * -(v / t ^ 2)) =
          -(t * (v / t ^ 2)) * ((Real.log (1 + z) - Real.log (1 - z)) / 2) := by ring
      rw [h1, htz]; ring
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have ht0 : 0 < t := by linarith
      have hvt0 : 0 < v / t := div_pos hvpos ht0
      have hvt1 : v / t < 1 := (div_lt_one ht0).mpr (by linarith)
      have hle1 : (1 + v / t) * (1 - v / t) ≤ 1 := by nlinarith
      have hlog0 : Real.log ((1 + v / t) * (1 - v / t)) ≤ 0 :=
        (Real.log_le_log (by nlinarith) hle1).trans (by simp)
      change Real.log ((1 + v / t) * (1 - v / t)) / 2 ≤ 0
      linarith
  have hle := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (1 : ℝ) ≤ 1 + u)
  simpa [ψ] using hle

private theorem HEnt_superadd {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') (hsum : v + v' ≤ 1) :
    HEnt v + HEnt v' ≤ HEnt (v + v') := by
  rcases eq_or_lt_of_le hv' with rfl | hv'pos
  · simp [HEnt, xlogx]
  let χ : ℝ → ℝ := fun t => HEnt (v + t) - HEnt v - HEnt t
  let χ' : ℝ → ℝ := fun t =>
    (Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 -
    (Real.log (1 + t) - Real.log (1 - t)) / 2
  have hmono : MonotoneOn χ (Set.Icc (0 : ℝ) v') := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) v') (f' := χ') ?_ ?_ ?_
    · exact ((continuousOn_HEnt.comp (continuousOn_const.add continuousOn_id) fun t ht => by
          simp only [Set.mem_Icc, Pi.add_apply, id_eq] at ht ⊢; exact ⟨by linarith, by linarith⟩).sub
        continuousOn_const).sub
        (continuousOn_HEnt.mono fun t ht => by
          simp only [Set.mem_Icc] at ht ⊢; exact ⟨ht.1, by linarith⟩)
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hd1 : HasDerivAt (fun s : ℝ => HEnt (v + s))
          ((Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 * 1) t :=
        (hasDerivAt_HEnt (by linarith : 0 < v + t) (by linarith : v + t < 1)).comp t
          ((hasDerivAt_id t).const_add v)
      have hd2 := hasDerivAt_HEnt ht.1 (by linarith : t < 1)
      exact (((hd1.sub_const (HEnt v)).sub hd2).congr_deriv (by dsimp only [χ']; ring)).hasDerivWithinAt
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have h1 : Real.log (1 + t) ≤ Real.log (1 + (v + t)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log (1 - (v + t)) ≤ Real.log (1 - t) :=
        Real.log_le_log (by linarith) (by linarith)
      change (Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 -
        (Real.log (1 + t) - Real.log (1 - t)) / 2 ≥ 0
      linarith
  have hle := hmono ⟨le_rfl, hv'⟩ ⟨hv', le_rfl⟩ hv'
  simp only [χ, add_zero, sub_self, show HEnt 0 = 0 by simp [HEnt, xlogx]] at hle
  linarith

private theorem WEnt_mono : MonotoneOn WEnt (Set.Icc (0 : ℝ) (4 / 25)) := by
  let W' : ℝ → ℝ := fun x => Real.log (2 + x) + Real.log (2 - x) - 2 * Real.log (2 * x)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (4 / 25)) (f' := W') ?_ ?_ ?_
  · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact (continuousOn_const.add continuousOn_id).mul
        (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun x hx => by
            simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
            linarith)
    · exact continuousOn_xlogx.comp (continuousOn_const.mul continuousOn_id)
        fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
    · exact (continuousOn_const.sub continuousOn_id).mul
        (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun x hx => by
            simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
            linarith)
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hd1 : HasDerivAt (fun z : ℝ => (2 + z) * Real.log (2 + z)) (Real.log (2 + x) + 1) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 + z) 1 x := by simpa using (hasDerivAt_id x).const_add 2
      have h2 := h1.mul (h1.log (by linarith))
      refine h2.congr_deriv ?_
      have hne : (2 + x) ≠ 0 := by linarith
      field_simp
    have hd2 : HasDerivAt (fun z : ℝ => xlogx (2 * z)) (2 * (Real.log (2 * x) + 1)) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun z : ℝ => xlogx (2 * z)) ((Real.log (2 * x) + 1) * 2) x :=
        (hasDerivAt_xlogx (by linarith : 0 < 2 * x)).comp x h1
      exact h2.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun z : ℝ => (2 - z) * Real.log (2 - z)) (-(Real.log (2 - x) + 1)) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 - z) (-1) x := by simpa using (hasDerivAt_id x).const_sub 2
      have h2 := h1.mul (h1.log (by linarith))
      refine h2.congr_deriv ?_
      have hne : (2 - x) ≠ 0 := by linarith
      field_simp; ring
    exact (((hd1.sub hd2).sub hd3).congr_deriv (by dsimp only [W']; ring)).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have h2x : 0 < 2 * x := by linarith
    have hlog : Real.log ((2 * x) * (2 * x)) ≤ Real.log ((2 + x) * (2 - x)) := by
      apply Real.log_le_log (mul_pos h2x h2x)
      nlinarith
    rw [Real.log_mul h2x.ne' h2x.ne',
        Real.log_mul (by linarith : (2 + x) ≠ 0) (by linarith : (2 - x) ≠ 0)] at hlog
    change 0 ≤ Real.log (2 + x) + Real.log (2 - x) - 2 * Real.log (2 * x)
    linarith

/-! ### 3.5 Switching Histories, Final Bad-History Bound, and Multiplicity -/

private theorem exp_xlogx_nat (n : ℕ) : Real.exp (xlogx (n : ℝ)) = ((n : ℝ) ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [xlogx]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [xlogx, ite_eq_right (not_le.mpr hpos)]
    rw [mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]

private theorem xlogx_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    xlogx (a * b) = a * xlogx b + (a * b) * Real.log a := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [xlogx]
  · have hab : 0 < a * b := mul_pos ha hbpos
    simp only [xlogx, ite_eq_right (not_le.mpr hbpos), ite_eq_right (not_le.mpr hab)]
    rw [Real.log_mul ha.ne' hbpos.ne']
    ring

private theorem stirling_choose_le {R l : ℕ} (hR : 1 ≤ R) (hl : l ≤ R) :
    (((2 * R + l).choose (2 * l) : ℕ) : ℝ) ≤
      Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt ((l : ℝ) / R)) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have h2l : 2 * l ≤ 2 * R + l := by omega
  have hsub : 2 * R + l - 2 * l = 2 * R - l := by omega
  have hch_eq : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) *
      (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ)) =
      ((2 * R + l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial h2l
    rw [hsub, mul_assoc] at h
    exact_mod_cast h
  have hden_pos : (0 : ℝ) < ((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ) := by
    positivity
  have hupper := stirling_upper (2 * R + l)
  have hlow1 := stirling_lower (2 * l)
  have hlow2 := stirling_lower (2 * R - l)
  have hexp_eq : Real.exp (2 * R + l : ℕ) = Real.exp (2 * l : ℕ) * Real.exp (2 * R - l : ℕ) := by
    rw [← Real.exp_add]; congr 1; exact_mod_cast (by omega : 2 * R + l = 2 * l + (2 * R - l))
  have hpow_pos1 : (0 : ℝ) < ((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ) := by
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · positivity
  have hpow_pos2 : (0 : ℝ) < ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ) := by
    have : 0 < 2 * R - l := by omega
    positivity
  have hdiv : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) ≤
      Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
        (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) /
          (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l))) := by
    have h1 : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) =
        ((2 * R + l).factorial : ℝ) / (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']; exact hch_eq
    rw [h1]
    have hlow_mul : (((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ)) *
        (((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ)) ≤
        ((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ) :=
      mul_le_mul hlow1 hlow2 hpow_pos2.le (by positivity)
    calc ((2 * R + l).factorial : ℝ) / (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ))
        ≤ (Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
            (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) / Real.exp (2 * R + l : ℕ))) /
          ((((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ)) *
            (((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ))) :=
          div_le_div₀ (by positivity) hupper (mul_pos hpow_pos1 hpow_pos2) hlow_mul
      _ = Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
            (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) /
              (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l))) := by
          rw [hexp_eq]
          have he1 := Real.exp_ne_zero (2 * l : ℕ)
          have he2 := Real.exp_ne_zero (2 * R - l : ℕ)
          field_simp
  have hW : (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l)) /
      (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l)) =
      Real.exp ((R : ℝ) * WEnt ((l : ℝ) / R)) := by
    rw [← exp_xlogx_nat (2 * R + l), ← exp_xlogx_nat (2 * l), ← exp_xlogx_nat (2 * R - l),
      ← Real.exp_add, ← Real.exp_sub]
    congr 1
    have h2Rp : ((2 * R + l : ℕ) : ℝ) = (R : ℝ) * (2 + (l : ℝ) / R) := by
      push_cast; field_simp
    have h2l' : ((2 * l : ℕ) : ℝ) = (R : ℝ) * (2 * ((l : ℝ) / R)) := by
      push_cast; field_simp
    have h2Rm : ((2 * R - l : ℕ) : ℝ) = (R : ℝ) * (2 - (l : ℝ) / R) := by
      rw [Nat.cast_sub (by omega : l ≤ 2 * R)]; push_cast; field_simp
    rw [h2Rp, h2l', h2Rm,
      xlogx_mul hRpos (by positivity),
      xlogx_mul hRpos (by positivity),
      xlogx_mul hRpos (by
        have : (l : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (Nat.cast_le.mpr hl)
        linarith)]
    have h2p : 0 < 2 + (l : ℝ) / R := by positivity
    have h2m : 0 < 2 - (l : ℝ) / R := by
      have : (l : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (Nat.cast_le.mpr hl)
      linarith
    unfold WEnt
    rw [show xlogx (2 + (l : ℝ) / R) = (2 + (l : ℝ) / R) * Real.log (2 + (l : ℝ) / R) by
          simp [xlogx, not_le.mpr h2p],
        show xlogx (2 - (l : ℝ) / R) = (2 - (l : ℝ) / R) * Real.log (2 - (l : ℝ) / R) by
          simp [xlogx, not_le.mpr h2m]]
    ring
  rw [hW] at hdiv
  refine hdiv.trans ?_
  have hle : ((2 * R + l : ℕ) + 1 : ℝ) ≤ 3 * R + 1 := by
    have : (l : ℝ) ≤ R := Nat.cast_le.mpr hl
    push_cast; linarith
  gcongr

private theorem stirling_avoid_le {R a c : ℕ} (hR : 1 ≤ R) (hac : a + c ≤ R) :
    ((((R - c).descFactorial a * (R - a).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) ≤
      (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
        Real.exp ((R : ℝ) * (gEnt (1 - ((a : ℝ) + c) / R) +
          (1 + (1 - ((a : ℝ) + c) / R)) *
            HEnt ((|(a : ℝ) - c| / R) / (1 + (1 - ((a : ℝ) + c) / R))))) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hdesc : (R - c).descFactorial a * (R - a - c).factorial = (R - c).factorial := by
    have hgen : ∀ n k : ℕ, k ≤ n → n.descFactorial k * (n - k).factorial = n.factorial := by
      intro n k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
        calc n.descFactorial (k + 1) * (n - (k + 1)).factorial
            = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by
              rw [Nat.descFactorial_succ]; ring
          _ = n.descFactorial k * (n - k).factorial := by rw [hstep]
          _ = n.factorial := ih (by omega)
    simpa [Nat.sub_sub, add_comm] using hgen (R - c) a (by omega)
  have hratio : (((R - c).descFactorial a * (R - a).factorial : ℕ) : ℝ) / (R.factorial : ℝ) =
      (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
        ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ)) := by
    have h1 : (((R - c).descFactorial a : ℕ) : ℝ) * ((R - a - c).factorial : ℝ) =
        ((R - c).factorial : ℝ) := by exact_mod_cast hdesc
    have hfac1 : (R.factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((R - a - c).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff hfac1 (mul_ne_zero hfac1 hfac2)]
    calc (((R - c).descFactorial a : ℕ) : ℝ) * ((R - a).factorial : ℝ) *
            ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ))
        = ((((R - c).descFactorial a : ℕ) : ℝ) * ((R - a - c).factorial : ℝ)) *
            ((R - a).factorial : ℝ) * (R.factorial : ℝ) := by ring
      _ = ((R - c).factorial : ℝ) * ((R - a).factorial : ℝ) * (R.factorial : ℝ) := by rw [h1]
      _ = ((R - a).factorial : ℝ) * ((R - c).factorial : ℝ) * (R.factorial : ℝ) := by ring
  rw [hratio]
  have hu1 := stirling_upper (R - a)
  have hu2 := stirling_upper (R - c)
  have hl1 := stirling_lower R
  have hl2 := stirling_lower (R - a - c)
  have hp1 : (0 : ℝ) < ((R : ℝ) ^ R / Real.exp R) := by positivity
  have hp2 : (0 : ℝ) < (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ)) := by
    rcases eq_or_ne (R - a - c) 0 with h0 | h0
    · rw [h0]; simp
    · positivity
  have hexp_eq : Real.exp (R - a : ℕ) * Real.exp (R - c : ℕ) =
      Real.exp R * Real.exp (R - a - c : ℕ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    exact_mod_cast (by omega : (R - a) + (R - c) = R + (R - a - c))
  have hle1 : ((R - a : ℕ) + 1 : ℝ) ≤ R + 1 := by
    have : (R - a : ℕ) ≤ R := Nat.sub_le _ _; exact_mod_cast Nat.add_le_add_right this 1
  have hle2 : ((R - c : ℕ) + 1 : ℝ) ≤ R + 1 := by
    have : (R - c : ℕ) ≤ R := Nat.sub_le _ _; exact_mod_cast Nat.add_le_add_right this 1
  have hbound : (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
      ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ)) ≤
      (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
        ((((R - a : ℕ) : ℝ) ^ (R - a) * ((R - c : ℕ) : ℝ) ^ (R - c)) /
          (((R : ℝ) ^ R) * ((R - a - c : ℕ) : ℝ) ^ (R - a - c))) := by
    have hnum : ((R - a).factorial : ℝ) * ((R - c).factorial : ℝ) ≤
        (Real.exp 1 * (R + 1 : ℝ) * (((R - a : ℕ) : ℝ) ^ (R - a) / Real.exp (R - a : ℕ))) *
        (Real.exp 1 * (R + 1 : ℝ) * (((R - c : ℕ) : ℝ) ^ (R - c) / Real.exp (R - c : ℕ))) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact hu1.trans (by gcongr)
      · exact hu2.trans (by gcongr)
    have hden : ((R : ℝ) ^ R / Real.exp R) *
        (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ)) ≤
        (R.factorial : ℝ) * ((R - a - c).factorial : ℝ) :=
      mul_le_mul hl1 hl2 hp2.le (by positivity)
    calc (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
            ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ))
        ≤ ((Real.exp 1 * (R + 1 : ℝ) * (((R - a : ℕ) : ℝ) ^ (R - a) / Real.exp (R - a : ℕ))) *
            (Real.exp 1 * (R + 1 : ℝ) * (((R - c : ℕ) : ℝ) ^ (R - c) / Real.exp (R - c : ℕ)))) /
          (((R : ℝ) ^ R / Real.exp R) *
            (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ))) :=
          div_le_div₀ (by positivity) hnum (mul_pos hp1 hp2) hden
      _ = (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
            ((((R - a : ℕ) : ℝ) ^ (R - a) * ((R - c : ℕ) : ℝ) ^ (R - c)) /
              (((R : ℝ) ^ R) * ((R - a - c : ℕ) : ℝ) ^ (R - a - c))) := by
          have h1 : Real.exp (R - a : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h2 : Real.exp (R - c : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h3 : Real.exp (R : ℝ) ≠ 0 := Real.exp_ne_zero _
          have h4 : Real.exp (R - a - c : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h5 : Real.exp (R - a : ℕ) * Real.exp (R - c : ℕ) =
              Real.exp (R : ℝ) * Real.exp (R - a - c : ℕ) := hexp_eq
          field_simp
          exact h5.symm
  refine hbound.trans_eq ?_
  congr 1
  rw [← exp_xlogx_nat (R - a), ← exp_xlogx_nat (R - c), ← exp_xlogx_nat R,
    ← exp_xlogx_nat (R - a - c), ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  set u : ℝ := 1 - ((a : ℝ) + c) / R
  set v : ℝ := |(a : ℝ) - c| / R
  set z : ℝ := v / (1 + u)
  have hu0 : 0 ≤ u := by
    simp only [u]
    have : ((a : ℝ) + c) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hac)
    linarith
  have h1u : 0 < 1 + u := by linarith
  have h1u2 : 0 < (1 + u) / 2 := by linarith
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    simp only [z, v, u]
    rw [div_le_one (by linarith : 0 < 1 + (1 - ((a : ℝ) + c) / R))]
    have habs : |(a : ℝ) - c| ≤ (a : ℝ) + c := by
      rcases le_or_gt (a : ℝ) c with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hleR : ((a : ℝ) + c) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hac)
    have hdiv : |(a : ℝ) - c| / R ≤ ((a : ℝ) + c) / R := div_le_div_of_nonneg_right habs hRpos.le
    linarith
  have hRa : ((R - a : ℕ) : ℝ) = (R : ℝ) * (1 - (a : ℝ) / R) := by
    rw [Nat.cast_sub (by omega : a ≤ R)]; field_simp
  have hRc : ((R - c : ℕ) : ℝ) = (R : ℝ) * (1 - (c : ℝ) / R) := by
    rw [Nat.cast_sub (by omega : c ≤ R)]; field_simp
  have hRac : ((R - a - c : ℕ) : ℝ) = (R : ℝ) * u := by
    rw [Nat.cast_sub (by omega : c ≤ R - a), Nat.cast_sub (by omega : a ≤ R)]
    simp only [u]; field_simp; ring
  have hpair_xlogx :
      xlogx (1 - (a : ℝ) / R) + xlogx (1 - (c : ℝ) / R) =
      xlogx ((1 + u) / 2 * (1 + z)) + xlogx ((1 + u) / 2 * (1 - z)) := by
    have h1u_ne : (1 + u) ≠ 0 := h1u.ne'
    have h1 : (1 + u) / 2 * (1 + z) = (2 - ((a : ℝ) + c) / R + |(a : ℝ) - c| / R) / 2 := by
      have hz_mul : (1 + u) * z = v := mul_div_cancel₀ v h1u_ne
      calc (1 + u) / 2 * (1 + z) = ((1 + u) + (1 + u) * z) / 2 := by ring
        _ = ((1 + u) + v) / 2 := by rw [hz_mul]
        _ = (2 - ((a : ℝ) + c) / R + |(a : ℝ) - c| / R) / 2 := by simp only [u, v]; ring
    have h2 : (1 + u) / 2 * (1 - z) = (2 - ((a : ℝ) + c) / R - |(a : ℝ) - c| / R) / 2 := by
      have hz_mul : (1 + u) * z = v := mul_div_cancel₀ v h1u_ne
      calc (1 + u) / 2 * (1 - z) = ((1 + u) - (1 + u) * z) / 2 := by ring
        _ = ((1 + u) - v) / 2 := by rw [hz_mul]
        _ = (2 - ((a : ℝ) + c) / R - |(a : ℝ) - c| / R) / 2 := by simp only [u, v]; ring
    rw [h1, h2]
    rcases le_or_gt (a : ℝ) c with h | h
    · rw [abs_of_nonpos (by linarith)]
      have e1 : (2 - ((a : ℝ) + c) / R + -((a : ℝ) - c) / R) / 2 = 1 - (a : ℝ) / R := by ring
      have e2 : (2 - ((a : ℝ) + c) / R - -((a : ℝ) - c) / R) / 2 = 1 - (c : ℝ) / R := by ring
      rw [e1, e2]
    · rw [abs_of_pos (by linarith)]
      have e1 : (2 - ((a : ℝ) + c) / R + ((a : ℝ) - c) / R) / 2 = 1 - (c : ℝ) / R := by ring
      have e2 : (2 - ((a : ℝ) + c) / R - ((a : ℝ) - c) / R) / 2 = 1 - (a : ℝ) / R := by ring
      rw [e1, e2, add_comm]
  rw [hRa, hRc, hRac,
    xlogx_mul hRpos (by
      have : (a : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast (by omega : a ≤ R))
      linarith),
    xlogx_mul hRpos (by
      have : (c : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast (by omega : c ≤ R))
      linarith),
    xlogx_mul hRpos hu0,
    show xlogx (R : ℝ) = (R : ℝ) * Real.log R by simp [xlogx, not_le.mpr hRpos]]
  have hcomb : xlogx ((1 + u) / 2 * (1 + z)) + xlogx ((1 + u) / 2 * (1 - z)) =
      (1 + u) * HEnt z + (1 + u) * Real.log ((1 + u) / 2) := by
    rw [xlogx_mul h1u2 (by linarith), xlogx_mul h1u2 (by linarith)]
    unfold HEnt; ring
  have hsum_coef : (1 - (a : ℝ) / R) + (1 - (c : ℝ) / R) - (1 + u) = 0 := by
    simp only [u]; ring
  unfold gEnt
  have hkey : (R : ℝ) * xlogx (1 - (a : ℝ) / R) + (R : ℝ) * xlogx (1 - (c : ℝ) / R) =
      (R : ℝ) * ((1 + u) * HEnt z + (1 + u) * Real.log ((1 + u) / 2)) := by
    rw [← mul_add, hpair_xlogx, hcomb]
  linear_combination hkey + ((R : ℝ) * Real.log R) * hsum_coef

/-- Switching history on `R` blocks: four permutations of `Fin R`. -/
abbrev SwitchHist (R : ℕ) :=
  Equiv.Perm (Fin R) × Equiv.Perm (Fin R) × Equiv.Perm (Fin R) × Equiv.Perm (Fin R)

/-- The matching on `Fin (4 * R)` at step `j ∈ {0, ..., R}` of switching history `h`:
slots `< j` are switched to AC / BD; slots `≥ j` remain AB / CD. -/
def switchMatch {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) : Fin (4 * R) :=
  let (πA, πB, πC, πD) := h
  let blk : Fin R := ⟨x.val / 4, by omega⟩
  match x.val % 4 with
  | 0 =>
    let k := πA.symm blk
    if k.val < j.val then ⟨4 * (πC k).val + 2, by omega⟩
    else ⟨4 * (πB k).val + 1, by omega⟩
  | 1 =>
    let k := πB.symm blk
    if k.val < j.val then ⟨4 * (πD k).val + 3, by omega⟩
    else ⟨4 * (πA k).val, by omega⟩
  | 2 =>
    let k := πC.symm blk
    if k.val < j.val then ⟨4 * (πA k).val, by omega⟩
    else ⟨4 * (πD k).val + 3, by omega⟩
  | _ =>
    let k := πD.symm blk
    if k.val < j.val then ⟨4 * (πB k).val + 1, by omega⟩
    else ⟨4 * (πC k).val + 2, by omega⟩

theorem switchMatch_0 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val, by omega⟩ =
      if (h.1.symm i).val < j.val then ⟨4 * (h.2.2.1 (h.1.symm i)).val + 2, by omega⟩
      else ⟨4 * (h.2.1 (h.1.symm i)).val + 1, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val) % 4 = 0 := by omega
  have hd : (⟨(4 * i.val) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

private theorem switchMatch_1 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 1, by omega⟩ =
      if (h.2.1.symm i).val < j.val then ⟨4 * (h.2.2.2 (h.2.1.symm i)).val + 3, by omega⟩
      else ⟨4 * (h.1 (h.2.1.symm i)).val, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 1) % 4 = 1 := by omega
  have hd : (⟨(4 * i.val + 1) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

theorem switchMatch_2 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 2, by omega⟩ =
      if (h.2.2.1.symm i).val < j.val then ⟨4 * (h.1 (h.2.2.1.symm i)).val, by omega⟩
      else ⟨4 * (h.2.2.2 (h.2.2.1.symm i)).val + 3, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 2) % 4 = 2 := by omega
  have hd : (⟨(4 * i.val + 2) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

private theorem switchMatch_3 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 3, by omega⟩ =
      if (h.2.2.2.symm i).val < j.val then ⟨4 * (h.2.1 (h.2.2.2.symm i)).val + 1, by omega⟩
      else ⟨4 * (h.2.2.1 (h.2.2.2.symm i)).val + 2, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 3) % 4 = 3 := by omega
  have hd : (⟨(4 * i.val + 3) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

theorem switchMatch_inv {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) :
    switchMatch h j (switchMatch h j x) = x := by
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]
    by_cases hk : (h.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]
    by_cases hk : (h.2.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_3, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_0, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]
    by_cases hk : (h.2.2.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_0, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_3, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]
    by_cases hk : (h.2.2.2.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem switchMatch_proper {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) :
    (switchMatch h j x).val % 4 ≠ x.val % 4 := by
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]; split_ifs <;> dsimp only <;> omega

theorem switchMatch_avoids_cycle {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1))
    (hAB : h.2.1 * h.1⁻¹ ∈ derangements R)
    (hCD : h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R)
    (x : Fin (4 * R)) :
    (switchMatch h j x).val ≠ (x.val + 1) % (4 * R) ∧
    x.val ≠ ((switchMatch h j x).val + 1) % (4 * R) := by
  have hAB' : ∀ k : Fin R, h.2.1 k ≠ h.1 k := fun k heq => by
    have hmem := (mem_filter.mp hAB).2 (h.1 k)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hmem
    exact hmem heq
  have hCD' : ∀ k : Fin R, h.2.2.2 k ≠ h.2.2.1 k := fun k heq => by
    have hmem := (mem_filter.mp hCD).2 (h.2.2.1 k)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hmem
    exact hmem heq
  have hsucc : ∀ y : Fin (4 * R), (y.val + 1) % (4 * R) = if y.val + 1 < 4 * R then y.val + 1 else 0 := by
    intro y
    by_cases hlt : y.val + 1 < 4 * R
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt, show y.val + 1 = 4 * R by omega, Nat.mod_self]
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]
    by_cases hk : (h.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.1 (h.1.symm i)).val + 2, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hAB' (h.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : (h.2.1 (h.1.symm i)).val ≠ i.val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.1 (h.1.symm i)).val + 1, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]
    by_cases hk : (h.2.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 1, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.2 (h.2.1.symm i)).val + 3, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hAB' (h.2.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : i.val ≠ (h.1 (h.2.1.symm i)).val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 1, by omega⟩
      have hs2 := hsucc ⟨4 * (h.1 (h.2.1.symm i)).val, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]
    by_cases hk : (h.2.2.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 2, by omega⟩
      have hs2 := hsucc ⟨4 * (h.1 (h.2.2.1.symm i)).val, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hCD' (h.2.2.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : (h.2.2.2 (h.2.2.1.symm i)).val ≠ i.val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 2, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.2 (h.2.2.1.symm i)).val + 3, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]
    by_cases hk : (h.2.2.2.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 3, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.1 (h.2.2.2.symm i)).val + 1, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hCD' (h.2.2.2.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : i.val ≠ (h.2.2.1 (h.2.2.2.symm i)).val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 3, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.1 (h.2.2.2.symm i)).val + 2, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega

/-- Final bad-history bound: for `R ≥ 30000` and `25 * l ≤ 4 * R`, strictly fewer than
`(R!)^4 / 18` switching histories have a cycle-independent set of size `2R - l` that is
also independent under the final AC/BD matching. -/
theorem switching_final_bad_le {R l : ℕ} (hR : 30000 ≤ R) (hl : 25 * l ≤ 4 * R) :
    18 * #{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
        CycleIndep R I ∧ I.card = 2 * R - l ∧
        ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} ≤ (R.factorial) ^ 4 := by
  let S : Finset (Finset (Fin (4 * R))) :=
    univ.filter fun I => CycleIndep R I ∧ I.card = 2 * R - l
  let BadI (I : Finset (Fin (4 * R))) : Finset (SwitchHist R) :=
    univ.filter fun h => ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
  have hsub : (univ.filter fun h : SwitchHist R => ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I) ⊆ S.biUnion BadI := by
    intro h hh
    rcases (mem_filter.mp hh).2 with ⟨I, hcyc, hcard, havoid⟩
    exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨mem_univ _, hcyc, hcard⟩,
      mem_filter.mpr ⟨mem_univ _, havoid⟩⟩
  have hcard_union : #{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} ≤ ∑ I ∈ S, (BadI I).card :=
    (card_le_card hsub).trans card_biUnion_le
  -- Bound each `(BadI I).card` for `I ∈ S`.
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := (l : ℝ) / R
  have hδ0 : 0 ≤ δ := by positivity
  have hδmax : δ ≤ 4 / 25 := by
    simp only [δ]; rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 25)]
    exact_mod_cast (by omega : l * 25 ≤ 4 * R)
  have hterm : ∀ I ∈ S, ((BadI I).card : ℝ) ≤
      ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
        Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)) := by
    intro I hI
    obtain ⟨hcyc, hIcard⟩ := (mem_filter.mp hI).2
    let A : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val, by omega⟩ : Fin (4 * R)) ∈ I
    let B : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 1, by omega⟩ : Fin (4 * R)) ∈ I
    let C : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 2, by omega⟩ : Fin (4 * R)) ∈ I
    let F : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 3, by omega⟩ : Fin (4 * R)) ∈ I
    have hBad_eq : (BadI I).card =
        (R.factorial * ((R - C.card).descFactorial A.card * (R - A.card).factorial)) *
        (R.factorial * ((R - F.card).descFactorial B.card * (R - B.card).factorial)) := by
      -- Map `(πA, πB, πC, πD) ↦ ((πA, πC * πA⁻¹), (πB, πD * πB⁻¹))`.
      let AC := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ A, π i ∉ C
      let BD := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ B, π i ∉ F
      have hAC : AC.card = (R - C.card).descFactorial A.card * (R - A.card).factorial :=
        avoidBijection_card A C
      have hBD : BD.card = (R - F.card).descFactorial B.card * (R - B.card).factorial :=
        avoidBijection_card B F
      rw [← hAC, ← hBD]
      have hbij : (BadI I).card =
          (((univ : Finset (Equiv.Perm (Fin R))) ×ˢ AC) ×ˢ
           ((univ : Finset (Equiv.Perm (Fin R))) ×ˢ BD)).card := by
        refine card_bij
          (fun h _ => ((h.1, h.2.2.1 * h.1⁻¹), (h.2.1, h.2.2.2 * h.2.1⁻¹))) ?_ ?_ ?_
        · rintro ⟨πA, πB, πC, πD⟩ hh
          have hav := (mem_filter.mp hh).2
          refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩,
            mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          · intro i hi hmem
            have h1 := hav ⟨4 * i.val, by omega⟩ (mem_filter.mp hi).2
            have h2 := (mem_filter.mp hmem).2
            simp only [switchMatch, show (4 * i.val) % 4 = 0 by omega,
              show (4 * i.val) / 4 = i.val by omega, Fin.eta,
              ite_eq_left (πA.symm i).isLt] at h1
            exact h1 h2
          · intro i hi hmem
            have h1 := hav ⟨4 * i.val + 1, by omega⟩ (mem_filter.mp hi).2
            have h2 := (mem_filter.mp hmem).2
            simp only [switchMatch, show (4 * i.val + 1) % 4 = 1 by omega,
              show (4 * i.val + 1) / 4 = i.val by omega, Fin.eta,
              ite_eq_left (πB.symm i).isLt] at h1
            exact h1 h2
        · rintro ⟨πA₁, πB₁, πC₁, πD₁⟩ _ ⟨πA₂, πB₂, πC₂, πD₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, hC⟩, ⟨rfl, hD⟩⟩
          have hC' : πC₁ = πC₂ := mul_right_cancel hC
          have hD' : πD₁ = πD₂ := mul_right_cancel hD
          rw [hC', hD']
        · rintro ⟨⟨πA, σAC⟩, ⟨πB, σBD⟩⟩ hmem
          have hσAC := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).1).2).2
          have hσBD := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).2).2).2
          refine ⟨(πA, πB, σAC * πA, σBD * πB), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · intro x hx
            have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
            dsimp only [switchMatch]
            rcases hmod with hm | hm | hm | hm <;> rw [hm]
            · rw [ite_eq_left (πA.symm _).isLt]
              have hi : (⟨x.val / 4, by omega⟩ : Fin R) ∈ A :=
                mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩
              have hnot := hσAC _ hi
              simp only [C, mem_filter, mem_univ, true_and] at hnot
              simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hnot
            · rw [ite_eq_left (πB.symm _).isLt]
              have hi : (⟨x.val / 4, by omega⟩ : Fin R) ∈ B :=
                mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩
              have hnot := hσBD _ hi
              simp only [F, mem_filter, mem_univ, true_and] at hnot
              simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hnot
            · rw [ite_eq_left ((σAC * πA).symm _).isLt]
              intro hmemA
              let i : Fin R := πA ((σAC * πA).symm ⟨x.val / 4, by omega⟩)
              have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _, hmemA⟩
              have hnot := hσAC i hiA
              have hσi : σAC i = ⟨x.val / 4, by omega⟩ := by
                change (σAC * πA) ((σAC * πA).symm ⟨x.val / 4, by omega⟩) = _
                exact Equiv.apply_symm_apply _ _
              rw [hσi] at hnot
              exact hnot (mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩)
            · rw [ite_eq_left ((σBD * πB).symm _).isLt]
              intro hmemB
              let i : Fin R := πB ((σBD * πB).symm ⟨x.val / 4, by omega⟩)
              have hiB : i ∈ B := mem_filter.mpr ⟨mem_univ _, hmemB⟩
              have hnot := hσBD i hiB
              have hσi : σBD i = ⟨x.val / 4, by omega⟩ := by
                change (σBD * πB) ((σBD * πB).symm ⟨x.val / 4, by omega⟩) = _
                exact Equiv.apply_symm_apply _ _
              rw [hσi] at hnot
              exact hnot (mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩)
          · simp [mul_assoc]
      rw [hbij, card_product, card_product, card_product, card_univ, Fintype.card_perm,
        Fintype.card_fin]
    by_cases hvalid : A.card + C.card ≤ R ∧ B.card + F.card ≤ R
    · rcases hvalid with ⟨hAC_le, hBF_le⟩
      have hsum_card : A.card + B.card + C.card + F.card = 2 * R - l := by
        rw [← hIcard]
        let f0 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val, by omega⟩
        let f1 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 1, by omega⟩
        let f2 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 2, by omega⟩
        let f3 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 3, by omega⟩
        have hI_eq : I = A.image f0 ∪ B.image f1 ∪ C.image f2 ∪ F.image f3 := by
          ext x
          simp only [mem_union, mem_image, A, B, C, F, mem_filter, mem_univ, true_and,
            f0, f1, f2, f3]
          constructor
          · intro hx
            have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
            rcases hm with hm | hm | hm | hm
            · left; left; left; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · left; left; right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · left; right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
          · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> exact hi
        have hd01 : Disjoint (A.image f0) (B.image f1) := disjoint_left.mpr fun x h1 h2 => by
          rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, h⟩
          have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hd012 : Disjoint (A.image f0 ∪ B.image f1) (C.image f2) :=
          disjoint_left.mpr fun x h1 h2 => by
            rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            rcases mem_union.mp h1 with h1 | h1 <;>
              (rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h;
                dsimp [f0, f1, f2] at this; omega)
        have hd0123 : Disjoint (A.image f0 ∪ B.image f1 ∪ C.image f2) (F.image f3) :=
          disjoint_left.mpr fun x h1 h2 => by
            rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1 <;>
                (rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h;
                  dsimp [f0, f1, f3] at this; omega)
            · rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h
              dsimp [f2, f3] at this; omega
        rw [hI_eq, card_union_of_disjoint hd0123, card_union_of_disjoint hd012,
          card_union_of_disjoint hd01,
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f0] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f2] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f3] at this; omega))]
      -- Adjacent colour disjointness on the cycle:
      have hAB_le : A.card + B.card ≤ R := by
        have hdisj : Disjoint A B := disjoint_left.mpr fun i hA hB =>
          hcyc ⟨4 * i.val, by omega⟩ ⟨(mem_filter.mp hA).2, by
            have := (mem_filter.mp hB).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc A.card + B.card = (A ∪ B).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hBC_le : B.card + C.card ≤ R := by
        have hdisj : Disjoint B C := disjoint_left.mpr fun i hB hC =>
          hcyc ⟨4 * i.val + 1, by omega⟩ ⟨(mem_filter.mp hB).2, by
            have := (mem_filter.mp hC).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc B.card + C.card = (B ∪ C).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hCF_le : C.card + F.card ≤ R := by
        have hdisj : Disjoint C F := disjoint_left.mpr fun i hC hF =>
          hcyc ⟨4 * i.val + 2, by omega⟩ ⟨(mem_filter.mp hC).2, by
            have := (mem_filter.mp hF).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc C.card + F.card = (C ∪ F).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hFA_le : F.card + A.card ≤ R := by
        let rot : Fin R → Fin R := fun i => ⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩
        have hrot_inj : Function.Injective rot := fun i j h => by
          have hv := congrArg Fin.val h; dsimp only [rot] at hv
          by_cases hi : i.val + 1 < R <;> by_cases hj : j.val + 1 < R
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = R by omega, Nat.mod_self] at hv; omega
          · rw [show i.val + 1 = R by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
          · exact Fin.ext (by omega)
        have hdisj : Disjoint (F.image rot) A := disjoint_left.mpr fun j hF' hA => by
          rcases mem_image.mp hF' with ⟨i, hiF, rfl⟩
          refine hcyc ⟨4 * i.val + 3, by omega⟩ ⟨(mem_filter.mp hiF).2, ?_⟩
          have := (mem_filter.mp hA).2
          convert this using 1
          apply Fin.ext
          dsimp only [rot]
          by_cases hi : i.val + 1 < R
          · rw [Nat.mod_eq_of_lt (by omega : 4 * i.val + 3 + 1 < 4 * R),
              Nat.mod_eq_of_lt hi]; omega
          · rw [show i.val + 1 = R by omega, show 4 * i.val + 3 + 1 = 4 * R by omega,
              Nat.mod_self, Nat.mod_self]
        calc F.card + A.card = (F.image rot).card + A.card := by
              rw [card_image_of_injective _ hrot_inj]
          _ = (F.image rot ∪ A).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      set u : ℝ := 1 - ((A.card : ℝ) + C.card) / R
      set v : ℝ := |(A.card : ℝ) - C.card| / R
      set u' : ℝ := 1 - ((B.card : ℝ) + F.card) / R
      set v' : ℝ := |(B.card : ℝ) - F.card| / R
      have hu0 : 0 ≤ u := by
        simp only [u]; have : ((A.card : ℝ) + C.card) / R ≤ 1 :=
          (div_le_one hRpos).mpr (by exact_mod_cast hAC_le); linarith
      have hu'0 : 0 ≤ u' := by
        simp only [u']; have : ((B.card : ℝ) + F.card) / R ≤ 1 :=
          (div_le_one hRpos).mpr (by exact_mod_cast hBF_le); linarith
      have hv0 : 0 ≤ v := by positivity
      have hv'0 : 0 ≤ v' := by positivity
      have huu' : u + u' = δ := by
        simp only [u, u', δ]
        have hsumR : (A.card : ℝ) + B.card + C.card + F.card = 2 * R - l := by
          have := congrArg (Nat.cast (R := ℝ)) hsum_card
          rw [Nat.cast_sub (by omega : l ≤ 2 * R)] at this
          push_cast at this; linarith
        field_simp; linarith
      have hvv' : v + v' ≤ δ := by
        have h1 : |(A.card : ℝ) - C.card| + |(B.card : ℝ) - F.card| ≤ (l : ℝ) := by
          have hAB' : (A.card : ℝ) + B.card ≤ R := by exact_mod_cast hAB_le
          have hBC' : (B.card : ℝ) + C.card ≤ R := by exact_mod_cast hBC_le
          have hCF' : (C.card : ℝ) + F.card ≤ R := by exact_mod_cast hCF_le
          have hFA' : (F.card : ℝ) + A.card ≤ R := by exact_mod_cast hFA_le
          have hsumR : (A.card : ℝ) + B.card + C.card + F.card = 2 * R - l := by
            have := congrArg (Nat.cast (R := ℝ)) hsum_card
            rw [Nat.cast_sub (by omega : l ≤ 2 * R)] at this
            push_cast at this; linarith
          rcases le_or_gt (A.card : ℝ) C.card with h1 | h1 <;>
            rcases le_or_gt (B.card : ℝ) F.card with h2 | h2
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        simp only [v, v', δ]
        rw [← add_div]
        exact div_le_div_of_nonneg_right h1 hRpos.le
      have hv1 : v ≤ 1 := by linarith
      have hv'1 : v' ≤ 1 := by linarith
      have hAC_bd := stirling_avoid_le hR1 hAC_le
      have hBF_bd := stirling_avoid_le hR1 hBF_le
      have hmul_fac : ((BadI I).card : ℝ) =
          ((R.factorial : ℝ) ^ 4) *
            ((((R - C.card).descFactorial A.card * (R - A.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) *
            ((((R - F.card).descFactorial B.card * (R - B.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) := by
        rw [hBad_eq]; push_cast
        have hRf : (R.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hmul_fac]
      have hent : (gEnt u + (1 + u) * HEnt (v / (1 + u))) +
          (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))) ≤ 2 * gEnt (δ / 2) + HEnt δ := by
        have hg := gEnt_add_le hu0 hu'0 (by linarith)
        rw [huu'] at hg
        have hH1 := HEnt_scale_le hu0 hv0 hv1
        have hH2 := HEnt_scale_le hu'0 hv'0 hv'1
        have hH3 := HEnt_superadd hv0 hv'0 (by linarith)
        have hH4 : HEnt (v + v') ≤ HEnt δ :=
          HEnt_mono ⟨by linarith, by linarith⟩ ⟨hδ0, by linarith⟩ hvv'
        linarith
      calc ((R.factorial : ℝ) ^ 4) *
              ((((R - C.card).descFactorial A.card * (R - A.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) *
              ((((R - F.card).descFactorial B.card * (R - B.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ))
          ≤ ((R.factorial : ℝ) ^ 4) *
              ((Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
                Real.exp ((R : ℝ) * (gEnt u + (1 + u) * HEnt (v / (1 + u))))) *
              ((Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
                Real.exp ((R : ℝ) * (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))))) := by
            gcongr
        _ = ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * ((gEnt u + (1 + u) * HEnt (v / (1 + u))) +
                (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))))) := by
            rw [mul_add (R : ℝ) (gEnt u + _), Real.exp_add]; ring
        _ ≤ ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)) := by
            gcongr
    · -- Invalid case: either `a + c > R` or `b + f > R`, so `BadI I` is empty.
      have hC_le : C.card ≤ R := by simpa using card_le_univ C
      have hF_le : F.card ≤ R := by simpa using card_le_univ F
      have hzero : (BadI I).card = 0 := by
        rw [hBad_eq]
        rw [not_and_or] at hvalid
        rcases hvalid with h | h
        · have h0 : (R - C.card).descFactorial A.card = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
        · have h0 : (R - F.card).descFactorial B.card = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
      rw [hzero, Nat.cast_zero]
      positivity
  -- Sum over `I ∈ S` and combine with `cycleIndep_card_le` and `stirling_choose_le`.
  have hsum_le : ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ) ≤
      (S.card : ℝ) * (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
        Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := by
    calc ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
            CycleIndep R I ∧ I.card = 2 * R - l ∧
            ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ)
        ≤ (∑ I ∈ S, (BadI I).card : ℕ) := by exact_mod_cast hcard_union
      _ = ∑ I ∈ S, ((BadI I).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _I ∈ S, (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
            Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := sum_le_sum hterm
      _ = (S.card : ℝ) * (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
            Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := by
          rw [sum_const, nsmul_eq_mul]
  have hS_le : (S.card : ℝ) ≤ 2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ)) := by
    have h1 : (S.card : ℝ) ≤ 2 * (((2 * R + l).choose (2 * l) : ℕ) : ℝ) := by
      exact_mod_cast cycleIndep_card_le (by omega) (by omega)
    exact h1.trans (by gcongr; exact stirling_choose_le hR1 (by omega))
  have hent_total : WEnt δ + (2 * gEnt (δ / 2) + HEnt δ) ≤ -(1 / 200 : ℝ) := by
    have hW := WEnt_mono ⟨hδ0, hδmax⟩ ⟨by norm_num, le_rfl⟩ hδmax
    have hg := gEnt_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith : δ / 2 ≤ 2 / 25)
    have hH := HEnt_mono ⟨hδ0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδmax
    linarith [entropy_gap_4_25]
  -- Numerical bound: `36 * (e * (3R + 1))^5 ≤ exp (R / 200)` for `R ≥ 30000`.
  have hpoly_exp : 36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 ≤ Real.exp ((R : ℝ) / 200) := by
    have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h16 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
      calc (5 / 2 : ℝ) ≤ (7 / 6 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp (1 / 6 : ℝ)) ^ 6 := by gcongr
        _ = Real.exp (6 * (1 / 6 : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by norm_num
    have hlog52 : Real.log (5 / 2 : ℝ) ≤ 1 := by
      calc Real.log (5 / 2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h52
        _ = 1 := Real.log_exp 1
    have hlog36 : Real.log 36 ≤ 4 := by
      calc Real.log (36 : ℝ) ≤ Real.log ((5 / 2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 4 * Real.log (5 / 2 : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 := by linarith
    have hlog90001 : Real.log 90001 ≤ 13 := by
      calc Real.log (90001 : ℝ) ≤ Real.log ((5 / 2 : ℝ) ^ 13) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 13 * Real.log (5 / 2 : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 13 := by linarith
    have hlogR : Real.log (3 * R + 1 : ℝ) ≤ 13 + (3 * R + 1 : ℝ) / 90001 - 1 := by
      have h1 : Real.log ((3 * R + 1 : ℝ) / 90001) ≤ (3 * R + 1 : ℝ) / 90001 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      linarith
    have hlog_lhs : Real.log (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5) ≤ (R : ℝ) / 200 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hR30k : (30000 : ℝ) ≤ R := by exact_mod_cast hR
      push_cast
      linarith
    calc 36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5
        = Real.exp (Real.log (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((R : ℝ) / 200) := Real.exp_le_exp.mpr hlog_lhs
  have hfinal_real : 18 * ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ) ≤ (R.factorial : ℝ) ^ 4 := by
    calc 18 * ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
            CycleIndep R I ∧ I.card = 2 * R - l ∧
            ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ)
        ≤ 18 * ((2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ))) *
            (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 18)
          refine h1.trans ?_
          gcongr
      _ ≤ ((R.factorial : ℝ) ^ 4) *
            (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 *
              Real.exp ((R : ℝ) * (WEnt δ + (2 * gEnt (δ / 2) + HEnt δ)))) := by
          have hR13 : Real.exp 1 * (R + 1 : ℝ) ≤ Real.exp 1 * (3 * R + 1 : ℝ) := by
            gcongr; linarith
          have hpow4 : (Real.exp 1 * (R + 1 : ℝ)) ^ 4 ≤ (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 4 := by
            gcongr
          rw [mul_add (R : ℝ) (WEnt δ), Real.exp_add]
          have hrew : 18 * (2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ)) *
              ((R.factorial : ℝ) ^ 4 * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
                Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) =
              (R.factorial : ℝ) ^ 4 * (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) *
                (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by ring
          rw [hrew]
          have hrew2 : (R.factorial : ℝ) ^ 4 *
              (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) =
              (R.factorial : ℝ) ^ 4 * (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) *
                (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 4 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by ring
          rw [hrew2]
          gcongr
      _ ≤ ((R.factorial : ℝ) ^ 4) *
            (Real.exp ((R : ℝ) / 200) * Real.exp ((R : ℝ) * (-(1 / 200 : ℝ)))) := by
          gcongr
      _ = (R.factorial : ℝ) ^ 4 := by
          rw [← Real.exp_add, show (R : ℝ) / 200 + (R : ℝ) * (-(1 / 200 : ℝ)) = 0 by ring,
            Real.exp_zero, mul_one]
  exact_mod_cast hfinal_real

/-- Multiplicity bound: for any matching `M : Fin (4 * R) → Fin (4 * R)` and any `j : Fin (R + 1)`,
at most `(R!)^2` switching histories satisfy `switchMatch h j = M`. -/
theorem switchMatch_mult_le {R : ℕ} (M : Fin (4 * R) → Fin (4 * R)) (j : Fin (R + 1)) :
    #{h : SwitchHist R | switchMatch h j = M} ≤ (R.factorial) ^ 2 := by
  let F := univ.filter fun h : SwitchHist R => switchMatch h j = M
  -- Every `h = (πA, πB, πC, πD) ∈ F` is uniquely determined by `(πA, πB)`? Wait:
  -- For `k < j`, `πC k` is determined by `M` and `πA k`, and `πD k` is determined by `M` and `πB k`.
  -- For `k ≥ j`, `πB k` is determined by `M` and `πA k`, and `πD k` is determined by `M` and `πC k`.
  -- Better: map `h ↦ (πA, σ)` where `σ : Equiv.Perm (Fin R)` is:
  -- `σ k = πB k` for `k < j` and `σ k = πC k` for `k ≥ j`? Wait: `πB` on `< j` and `πC` on `≥ j`
  -- might overlap in `Fin R`! Instead, map `h ↦ (πA, τ)` where `τ : Fin j → Fin R` is `πB` on `< j`
  -- and `υ : Fin (R - j) → Fin R` is `πC` on `≥ j` — no, even simpler!
  -- Define `σ_A : Equiv.Perm (Fin R) := πA`, and define `σ_2 : Fin R → Fin R` by:
  -- on `k < j`: `σ_2 k = πB k` (lands in `S_BD`, which has size `j`!),
  -- on `k ≥ j`: `σ_2 k = πC k` (Wait: `S_BD` and `S_CD` might not be disjoint in `Fin R`,
  -- they are subsets of different colour copies!).
  -- So fix ANY bijection `e : ↥S_CD ≃ ↥(univ \ S_BD)` (since both have card `R - j` if `F` is nonempty!),
  -- and set `σ_2 k = if k < j then πB k else e (πC k)`! Then `σ_2` IS a permutation of `Fin R`,
  -- and `(πA, σ_2)` uniquely determines `(πA, πB, πC, πD)`!
  rcases F.eq_empty_or_nonempty with hempty | ⟨h0, hh0⟩
  · simp [F, hempty]
  have hM0 : switchMatch h0 j = M := (mem_filter.mp hh0).2
  -- Define `S_BD` (B-indices matched to D by M) and `S_CD` (C-indices matched to D by M).
  let S_BD : Finset (Fin R) :=
    univ.filter fun i => (M ⟨4 * i.val + 1, by omega⟩).val % 4 = 3
  let S_CD : Finset (Fin R) :=
    univ.filter fun i => (M ⟨4 * i.val + 2, by omega⟩).val % 4 = 3
  have hS_BD : ∀ h ∈ F, ∀ k : Fin R, (h.2.1 k ∈ S_BD ↔ k.val < j.val) := by
    intro h hh k
    have hM := (mem_filter.mp hh).2
    have hval := congrFun hM ⟨4 * (h.2.1 k).val + 1, by omega⟩
    simp only [switchMatch, show (4 * (h.2.1 k).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 k).val + 1) / 4 = (h.2.1 k).val by omega, Fin.eta,
      Equiv.symm_apply_apply] at hval
    simp only [S_BD, mem_filter, mem_univ, true_and, ← hval]
    by_cases hk : k.val < j.val
    · rw [ite_eq_left hk]; exact iff_of_true (by dsimp only; omega) hk
    · rw [ite_eq_right hk]; exact iff_of_false (by dsimp only; omega) hk
  have hS_CD : ∀ h ∈ F, ∀ k : Fin R, (h.2.2.1 k ∈ S_CD ↔ ¬ k.val < j.val) := by
    intro h hh k
    have hM := (mem_filter.mp hh).2
    have hval := congrFun hM ⟨4 * (h.2.2.1 k).val + 2, by omega⟩
    simp only [switchMatch, show (4 * (h.2.2.1 k).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 k).val + 2) / 4 = (h.2.2.1 k).val by omega, Fin.eta,
      Equiv.symm_apply_apply] at hval
    simp only [S_CD, mem_filter, mem_univ, true_and, ← hval]
    by_cases hk : k.val < j.val
    · rw [ite_eq_left hk]; simp only [hk, not_true_eq_false, iff_false]; omega
    · rw [ite_eq_right hk]; simp only [hk, not_false_eq_true, iff_true]; omega
  have hcard_BD : S_BD.card = #{k : Fin R | k.val < j.val} := by
    refine card_bij (fun i _ => h0.2.1.symm i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, (hS_BD h0 hh0 _).mp ?_⟩
      rwa [Equiv.apply_symm_apply]
    · intro _ _ _ _ h; exact h0.2.1.symm.injective h
    · intro k hk
      exact ⟨h0.2.1 k, (hS_BD h0 hh0 k).mpr (mem_filter.mp hk).2, Equiv.symm_apply_apply _ _⟩
  have hcard_CD : S_CD.card = #{k : Fin R | ¬ k.val < j.val} := by
    refine card_bij (fun i _ => h0.2.2.1.symm i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, (hS_CD h0 hh0 _).mp ?_⟩
      rwa [Equiv.apply_symm_apply]
    · intro _ _ _ _ h; exact h0.2.2.1.symm.injective h
    · intro k hk
      exact ⟨h0.2.2.1 k, (hS_CD h0 hh0 k).mpr (mem_filter.mp hk).2, Equiv.symm_apply_apply _ _⟩
  have hcard_compl : S_CD.card = (univ \ S_BD).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_BD, hcard_CD]
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
      (p := fun k : Fin R => k.val < j.val)
    rw [card_univ, Fintype.card_fin] at htot
    omega
  let e : ↥S_CD ≃ ↥(univ \ S_BD) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_compl)
  -- Map `h ∈ F` injectively into `Perm (Fin R) × Perm (Fin R)`.
  let toPair (h : ↥F) : Equiv.Perm (Fin R) × Equiv.Perm (Fin R) :=
    let fwd (k : Fin R) : Fin R :=
      if hk : k.val < j.val then h.val.2.1 k
      else (e ⟨h.val.2.2.1 k, (hS_CD h.val h.property k).mpr hk⟩).val
    have hinj : Function.Injective fwd := by
      intro k₁ k₂ heq
      by_cases h1 : k₁.val < j.val <;> by_cases h2 : k₂.val < j.val
      · simp only [fwd, dite_eq_left h1, dite_eq_left h2] at heq
        exact h.val.2.1.injective heq
      · simp only [fwd, dite_eq_left h1, dite_eq_right h2] at heq
        have hmem1 : h.val.2.1 k₁ ∈ S_BD := (hS_BD h.val h.property k₁).mpr h1
        have hmem2 := (mem_sdiff.mp (e ⟨h.val.2.2.1 k₂, (hS_CD h.val h.property k₂).mpr h2⟩).property).2
        exact (hmem2 (heq ▸ hmem1)).elim
      · simp only [fwd, dite_eq_right h1, dite_eq_left h2] at heq
        have hmem2 : h.val.2.1 k₂ ∈ S_BD := (hS_BD h.val h.property k₂).mpr h2
        have hmem1 := (mem_sdiff.mp (e ⟨h.val.2.2.1 k₁, (hS_CD h.val h.property k₁).mpr h1⟩).property).2
        exact (hmem1 (heq.symm ▸ hmem2)).elim
      · simp only [fwd, dite_eq_right h1, dite_eq_right h2] at heq
        have he := e.injective (Subtype.ext heq)
        exact h.val.2.2.1.injective (congrArg Subtype.val he)
    (h.val.1, Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hinj))
  have htoPair_inj : Function.Injective toPair := by
    rintro ⟨⟨πA₁, πB₁, πC₁, πD₁⟩, h₁⟩ ⟨⟨πA₂, πB₂, πC₂, πD₂⟩, h₂⟩ heq
    have hM₁ : switchMatch (πA₁, πB₁, πC₁, πD₁) j = M := (mem_filter.mp h₁).2
    have hM₂ : switchMatch (πA₂, πB₂, πC₂, πD₂) j = M := (mem_filter.mp h₂).2
    have hA : πA₁ = πA₂ := congrArg Prod.fst heq
    have h2eq : (toPair ⟨(πA₁, πB₁, πC₁, πD₁), h₁⟩).2 = (toPair ⟨(πA₂, πB₂, πC₂, πD₂), h₂⟩).2 :=
      congrArg Prod.snd heq
    have hB : πB₁ = πB₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have := congrFun (congrArg DFunLike.coe h2eq) k
        simp only [toPair, Equiv.ofBijective_apply, dite_eq_left hk] at this
        exact congrArg Fin.val this
      · have e1 := congrFun hM₁ ⟨4 * (πA₁ k).val, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πA₂ k).val, by omega⟩
        simp only [switchMatch_0, Equiv.symm_apply_apply, ite_eq_right hk] at e1 e2
        rw [hA] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
    have hC : πC₁ = πC₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have e1 := congrFun hM₁ ⟨4 * (πA₁ k).val, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πA₂ k).val, by omega⟩
        simp only [switchMatch_0, Equiv.symm_apply_apply, ite_eq_left hk] at e1 e2
        rw [hA] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
      · have := congrFun (congrArg DFunLike.coe h2eq) k
        simp only [toPair, Equiv.ofBijective_apply, dite_eq_right hk] at this
        exact congrArg Fin.val (congrArg Subtype.val (e.injective (Subtype.ext this)))
    have hD : πD₁ = πD₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have e1 := congrFun hM₁ ⟨4 * (πB₁ k).val + 1, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πB₂ k).val + 1, by omega⟩
        simp only [switchMatch_1, Equiv.symm_apply_apply, ite_eq_left hk] at e1 e2
        rw [hB] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
      · have e1 := congrFun hM₁ ⟨4 * (πC₁ k).val + 2, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πC₂ k).val + 2, by omega⟩
        simp only [switchMatch_2, Equiv.symm_apply_apply, ite_eq_right hk] at e1 e2
        rw [hC] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
    apply Subtype.ext; dsimp only; rw [hA, hB, hC, hD]
  calc F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (Equiv.Perm (Fin R) × Equiv.Perm (Fin R)) :=
        Fintype.card_le_of_injective toPair htoPair_inj
    _ = (R.factorial) ^ 2 := by simp [Fintype.card_perm, Fintype.card_fin, sq]

/-- Single-step independence change: replacing `switchMatch h j` by `switchMatch h (j + 1)`
on a `4R`-vertex subset of any ambient graph changes any independent set's size by at most `1`. -/
theorem switchMatch_step_indep {V : Type} [DecidableEq V] {R : ℕ}
    (E0 : V → V → Prop) (emb : Fin (4 * R) ↪ V)
    (h : SwitchHist R) (j : Fin R) (I : Finset V)
    (hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v)
    (hIm : ∀ x : Fin (4 * R), emb x ∈ I → emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I.card ≤ I'.card + 1 ∧
      (∀ u ∈ I', ∀ v ∈ I', ¬ E0 u v) ∧
      (∀ x : Fin (4 * R), emb x ∈ I' → emb (switchMatch h ⟨j.val + 1, by omega⟩ x) ∉ I') := by
  let a : Fin (4 * R) := ⟨4 * (h.1 j).val, by omega⟩
  let b : Fin (4 * R) := ⟨4 * (h.2.1 j).val + 1, by omega⟩
  let c : Fin (4 * R) := ⟨4 * (h.2.2.1 j).val + 2, by omega⟩
  let d : Fin (4 * R) := ⟨4 * (h.2.2.2 j).val + 3, by omega⟩
  have hab_old : switchMatch h ⟨j.val, by omega⟩ a = b := by
    simp only [switchMatch, a, b, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_right (lt_irrefl j.val)]
  have hcd_old : switchMatch h ⟨j.val, by omega⟩ c = d := by
    simp only [switchMatch, c, d, show (4 * (h.2.2.1 j).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 j).val + 2) / 4 = (h.2.2.1 j).val by omega, Fin.eta,
      Equiv.symm_apply_apply, ite_eq_right (lt_irrefl j.val)]
  have hnot_ab : ¬ (emb a ∈ I ∧ emb b ∈ I) := fun ⟨ha, hb⟩ => hIm a ha (hab_old ▸ hb)
  have hnot_cd : ¬ (emb c ∈ I ∧ emb d ∈ I) := fun ⟨hc, hd⟩ => hIm c hc (hcd_old ▸ hd)
  -- Outside `{a, b, c, d}`, `switchMatch h j` and `switchMatch h (j + 1)` agree!
  have hagree : ∀ x : Fin (4 * R), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      switchMatch h ⟨j.val + 1, by omega⟩ x = switchMatch h ⟨j.val, by omega⟩ x := by
    intro x hxa hxb hxc hxd
    dsimp only [switchMatch]
    have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> rw [hm]
    · have hne : h.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxa (Fin.ext (by
        have := congrArg h.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [a] at *; omega))
      have hiff : (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxb (Fin.ext (by
        have := congrArg h.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [b] at *; omega))
      have hiff : (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxc (Fin.ext (by
        have := congrArg h.2.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [c] at *; omega))
      have hiff : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.2.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxd (Fin.ext (by
        have := congrArg h.2.2.2 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [d] at *; omega))
      have hiff : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
  have hac_new : switchMatch h ⟨j.val + 1, by omega⟩ a = c := by
    simp only [switchMatch, a, c, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hca_new : switchMatch h ⟨j.val + 1, by omega⟩ c = a := by
    rw [← hac_new, switchMatch_inv]
  have hbd_new : switchMatch h ⟨j.val + 1, by omega⟩ b = d := by
    simp only [switchMatch, b, d, show (4 * (h.2.1 j).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 j).val + 1) / 4 = (h.2.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hdb_new : switchMatch h ⟨j.val + 1, by omega⟩ d = b := by
    rw [← hbd_new, switchMatch_inv]
  by_cases hac : emb a ∈ I ∧ emb c ∈ I
  · refine ⟨I.erase (emb a), erase_subset _ _, by
        have := card_erase_add_one hac.1; omega,
      fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
    have hxI := mem_of_mem_erase hx
    have hxna : x ≠ a := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
    by_cases hxb : x = b
    · exact absurd ⟨hac.1, hxb ▸ hxI⟩ hnot_ab
    · by_cases hxc : x = c
      · rw [hxc, hca_new]; exact notMem_erase _ _
      · by_cases hxd : x = d
        · exact absurd ⟨hac.2, hxd ▸ hxI⟩ hnot_cd
        · rw [hagree x hxna hxb hxc hxd]
          exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
  · by_cases hbd : emb b ∈ I ∧ emb d ∈ I
    · refine ⟨I.erase (emb b), erase_subset _ _, by
          have := card_erase_add_one hbd.1; omega,
        fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
      have hxI := mem_of_mem_erase hx
      have hxnb : x ≠ b := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
      by_cases hxa : x = a
      · exact absurd ⟨hxa ▸ hxI, hbd.1⟩ hnot_ab
      · by_cases hxc : x = c
        · exact absurd ⟨hxc ▸ hxI, hbd.2⟩ hnot_cd
        · by_cases hxd : x = d
          · rw [hxd, hdb_new]; exact notMem_erase _ _
          · rw [hagree x hxa hxnb hxc hxd]
            exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
    · refine ⟨I, Subset.rfl, by omega, hI0, fun x hx => ?_⟩
      by_cases hxa : x = a
      · rw [hxa, hac_new]; exact fun hc => hac ⟨hxa ▸ hx, hc⟩
      · by_cases hxb : x = b
        · rw [hxb, hbd_new]; exact fun hd => hbd ⟨hxb ▸ hx, hd⟩
        · by_cases hxc : x = c
          · rw [hxc, hca_new]; exact fun ha => hac ⟨ha, hxc ▸ hx⟩
          · by_cases hxd : x = d
            · rw [hxd, hdb_new]; exact fun hb => hbd ⟨hb, hxd ▸ hx⟩
            · rw [hagree x hxa hxb hxc hxd]; exact hIm x hx

/-- Reverse step independence change (`j + 1` to `j`), by identical 4-vertex argument. -/
theorem switchMatch_step_indep_rev {V : Type} [DecidableEq V] {R : ℕ}
    (E0 : V → V → Prop) (emb : Fin (4 * R) ↪ V)
    (h : SwitchHist R) (j : Fin R) (I : Finset V)
    (hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v)
    (hIm : ∀ x : Fin (4 * R), emb x ∈ I → emb (switchMatch h ⟨j.val + 1, by omega⟩ x) ∉ I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I.card ≤ I'.card + 1 ∧
      (∀ u ∈ I', ∀ v ∈ I', ¬ E0 u v) ∧
      (∀ x : Fin (4 * R), emb x ∈ I' → emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I') := by
  let a : Fin (4 * R) := ⟨4 * (h.1 j).val, by omega⟩
  let b : Fin (4 * R) := ⟨4 * (h.2.1 j).val + 1, by omega⟩
  let c : Fin (4 * R) := ⟨4 * (h.2.2.1 j).val + 2, by omega⟩
  let d : Fin (4 * R) := ⟨4 * (h.2.2.2 j).val + 3, by omega⟩
  have hac_new : switchMatch h ⟨j.val + 1, by omega⟩ a = c := by
    simp only [switchMatch, a, c, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hbd_new : switchMatch h ⟨j.val + 1, by omega⟩ b = d := by
    simp only [switchMatch, b, d, show (4 * (h.2.1 j).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 j).val + 1) / 4 = (h.2.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hnot_ac : ¬ (emb a ∈ I ∧ emb c ∈ I) := fun ⟨ha, hc⟩ => hIm a ha (hac_new ▸ hc)
  have hnot_bd : ¬ (emb b ∈ I ∧ emb d ∈ I) := fun ⟨hb, hd⟩ => hIm b hb (hbd_new ▸ hd)
  have hagree : ∀ x : Fin (4 * R), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      switchMatch h ⟨j.val, by omega⟩ x = switchMatch h ⟨j.val + 1, by omega⟩ x := by
    intro x hxa hxb hxc hxd
    dsimp only [switchMatch]
    have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> rw [hm]
    · have hne : h.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxa (Fin.ext (by
        have := congrArg h.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [a] at *; omega))
      have hiff : (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxb (Fin.ext (by
        have := congrArg h.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [b] at *; omega))
      have hiff : (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxc (Fin.ext (by
        have := congrArg h.2.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [c] at *; omega))
      have hiff : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.2.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxd (Fin.ext (by
        have := congrArg h.2.2.2 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [d] at *; omega))
      have hiff : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
  have hab_old : switchMatch h ⟨j.val, by omega⟩ a = b := by
    simp only [switchMatch, a, b, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_right (lt_irrefl j.val)]
  have hba_old : switchMatch h ⟨j.val, by omega⟩ b = a := by rw [← hab_old, switchMatch_inv]
  have hcd_old : switchMatch h ⟨j.val, by omega⟩ c = d := by
    simp only [switchMatch, c, d, show (4 * (h.2.2.1 j).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 j).val + 2) / 4 = (h.2.2.1 j).val by omega, Fin.eta,
      Equiv.symm_apply_apply, ite_eq_right (lt_irrefl j.val)]
  have hdc_old : switchMatch h ⟨j.val, by omega⟩ d = c := by rw [← hcd_old, switchMatch_inv]
  by_cases hab : emb a ∈ I ∧ emb b ∈ I
  · refine ⟨I.erase (emb a), erase_subset _ _, by
        have := card_erase_add_one hab.1; omega,
      fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
    have hxI := mem_of_mem_erase hx
    have hxna : x ≠ a := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
    by_cases hxb : x = b
    · rw [hxb, hba_old]; exact notMem_erase _ _
    · by_cases hxc : x = c
      · exact absurd ⟨hab.1, hxc ▸ hxI⟩ hnot_ac
      · by_cases hxd : x = d
        · exact absurd ⟨hab.2, hxd ▸ hxI⟩ hnot_bd
        · rw [hagree x hxna hxb hxc hxd]
          exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
  · by_cases hcd : emb c ∈ I ∧ emb d ∈ I
    · refine ⟨I.erase (emb c), erase_subset _ _, by
          have := card_erase_add_one hcd.1; omega,
        fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
      have hxI := mem_of_mem_erase hx
      have hxnc : x ≠ c := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
      by_cases hxa : x = a
      · exact absurd ⟨hxa ▸ hxI, hcd.1⟩ hnot_ac
      · by_cases hxb : x = b
        · exact absurd ⟨hxb ▸ hxI, hcd.2⟩ hnot_bd
        · by_cases hxd : x = d
          · rw [hxd, hdc_old]; exact notMem_erase _ _
          · rw [hagree x hxa hxb hxnc hxd]
            exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
    · refine ⟨I, Subset.rfl, by omega, hI0, fun x hx => ?_⟩
      by_cases hxa : x = a
      · rw [hxa, hab_old]; exact fun hb => hab ⟨hxa ▸ hx, hb⟩
      · by_cases hxb : x = b
        · rw [hxb, hba_old]; exact fun ha => hab ⟨ha, hxb ▸ hx⟩
        · by_cases hxc : x = c
          · rw [hxc, hcd_old]; exact fun hd => hcd ⟨hxc ▸ hx, hd⟩
          · by_cases hxd : x = d
            · rw [hxd, hdc_old]; exact fun hc => hcd ⟨hc, hxd ▸ hx⟩
            · rw [hagree x hxa hxb hxc hxd]; exact hIm x hx

end
end Multi.AdjacentReversal
