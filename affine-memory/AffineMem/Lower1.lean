module

public import AffineMem.Defs

/-! # Lower bound of Theorem 1, part 1

Structure of the partition `parts s J`, the chain law is a law, and the cut inequality (1)
for actual chains. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## The partition into parts -/

section Parts

variable {s : ℕ} {J : Finset ℕ}

theorem mem_part_iff {i i' : Fin s} :
    i' ∈ part J i ↔
      ∀ j ∈ J, ¬ ((i : ℕ) < j ∧ j ≤ (i' : ℕ)) ∧ ¬ ((i' : ℕ) < j ∧ j ≤ (i : ℕ)) := by
  simp only [part, mem_filter, mem_univ, true_and]
  refine forall₂_congr fun j _ => ?_
  omega

theorem self_mem_part (i : Fin s) : i ∈ part J i := by
  rw [mem_part_iff]
  intro j _
  omega

theorem part_eq_of_mem {i i' : Fin s} (h : i' ∈ part J i) : part J i' = part J i := by
  ext x
  rw [mem_part_iff] at h
  rw [mem_part_iff, mem_part_iff]
  constructor <;> intro hx j hj <;> have h1 := h j hj <;> have h2 := hx j hj <;> omega

theorem part_nonempty (i : Fin s) : (part J i).Nonempty := ⟨i, self_mem_part i⟩

theorem mem_parts {B : Finset (Fin s)} : B ∈ parts s J ↔ ∃ i, part J i = B := by
  simp [parts]

theorem part_mem_parts (i : Fin s) : part J i ∈ parts s J := mem_parts.2 ⟨i, rfl⟩

/-- Each part is nonempty. -/
theorem nonempty_of_mem_parts {B : Finset (Fin s)} (hB : B ∈ parts s J) : B.Nonempty := by
  obtain ⟨i, rfl⟩ := mem_parts.1 hB
  exact part_nonempty i

theorem eq_part_of_mem_parts {B : Finset (Fin s)} (hB : B ∈ parts s J) {i : Fin s}
    (hi : i ∈ B) : B = part J i := by
  obtain ⟨i₀, rfl⟩ := mem_parts.1 hB
  exact (part_eq_of_mem hi).symm

/-- The parts are pairwise disjoint. -/
theorem parts_pairwiseDisjoint :
    (parts s J : Set (Finset (Fin s))).PairwiseDisjoint id := by
  intro B hB B' hB' hne
  simp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne ((eq_part_of_mem_parts hB hx).trans (eq_part_of_mem_parts hB' hx').symm)

theorem parts_disjoint {B B' : Finset (Fin s)} (hB : B ∈ parts s J) (hB' : B' ∈ parts s J)
    (hne : B ≠ B') : Disjoint B B' :=
  parts_pairwiseDisjoint hB hB' hne

/-- The parts cover all blocks. -/
theorem biUnion_parts : (parts s J).biUnion id = univ := by
  ext i
  simp only [mem_biUnion, id, mem_univ, iff_true]
  exact ⟨part J i, part_mem_parts i, self_mem_part i⟩

theorem part_empty (i : Fin s) : part (∅ : Finset ℕ) i = univ := by
  ext x
  simp [mem_part_iff]

theorem parts_empty (hs : 0 < s) : parts s ∅ = {univ} := by
  ext B
  rw [mem_parts, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    exact part_empty i
  · rintro rfl
    exact ⟨⟨0, hs⟩, part_empty _⟩

theorem parts_zero (J : Finset ℕ) : parts 0 J = ∅ := by
  ext B
  simp [mem_parts]

/-- The parts are intervals: a block between two blocks of a part is in the part. -/
theorem part_ordConnected {i a b x : Fin s} (ha : a ∈ part J i) (hb : b ∈ part J i)
    (hax : a ≤ x) (hxb : x ≤ b) : x ∈ part J i := by
  rw [mem_part_iff] at ha hb ⊢
  intro j hj
  have h1 := ha j hj
  have h2 := hb j hj
  have h3 : (a : ℕ) ≤ x := hax
  have h4 : (x : ℕ) ≤ b := hxb
  omega

/-- A partition cut at `J ⊆ {1,…,s-1}` has `|J|+1` parts. -/
theorem card_parts (hs : 0 < s) (hJ : J ∈ cutSets s) : (parts s J).card = J.card + 1 := by
  classical
  have hJ' : ∀ j ∈ J, 1 ≤ j ∧ j ≤ s - 1 := fun j hj => by
    have := (mem_powerset.1 hJ) hj
    simpa using this
  set starts : Finset (Fin s) := univ.filter fun i => (i : ℕ) = 0 ∨ (i : ℕ) ∈ J with hstarts
  have h1 : parts s J = starts.image (part J) := by
    apply Subset.antisymm
    · intro B hB
      obtain ⟨i, rfl⟩ := mem_parts.1 hB
      have hne : ((insert 0 J).filter fun n => n ≤ (i : ℕ)).Nonempty :=
        ⟨0, by simp⟩
      obtain ⟨n₀, hn₀⟩ : ∃ n, n = ((insert 0 J).filter fun n => n ≤ (i : ℕ)).max' hne :=
        ⟨_, rfl⟩
      have hmem := Finset.max'_mem _ hne
      rw [← hn₀, mem_filter, mem_insert] at hmem
      have hlt : n₀ < s := lt_of_le_of_lt hmem.2 i.2
      have hin : i ∈ part J (⟨n₀, hlt⟩ : Fin s) := by
        rw [mem_part_iff]
        intro j hj
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : n₀ < j := h1
          have : j ≤ n₀ := hn₀ ▸ Finset.le_max' _ j (by simp [hj, h2])
          omega
        · rintro ⟨h1, h2⟩
          have : n₀ ≤ i := hmem.2
          have h2' : j ≤ n₀ := h2
          omega
      rw [mem_image]
      refine ⟨⟨n₀, hlt⟩, ?_, (part_eq_of_mem hin).symm⟩
      rw [hstarts, mem_filter]
      exact ⟨mem_univ _, hmem.1⟩
    · intro B hB
      obtain ⟨i, _, rfl⟩ := mem_image.1 hB
      exact part_mem_parts i
  have h2 : Set.InjOn (part J) (starts : Set (Fin s)) := by
    have key : ∀ a b : Fin s, b ∈ starts → a < b → part J a ≠ part J b := by
      intro a b hb hab heq
      have hab' : (a : ℕ) < b := hab
      have hbJ : (b : ℕ) ∈ J := by
        rw [hstarts, mem_filter] at hb
        rcases hb.2 with h | h
        · omega
        · exact h
      have hm : a ∈ part J b := heq ▸ self_mem_part a
      rw [mem_part_iff] at hm
      have := (hm _ hbJ).2
      omega
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b hb h heq
    · exact key b a ha h heq.symm
  have h3 : starts.image Fin.val = insert 0 J := by
    ext n
    simp only [hstarts, mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · rintro (rfl | hn)
      · exact ⟨⟨0, hs⟩, Or.inl rfl, rfl⟩
      · have := hJ' n hn
        exact ⟨⟨n, by omega⟩, Or.inr hn, rfl⟩
  have h0 : 0 ∉ J := fun h => by
    have := hJ' 0 h
    omega
  rw [h1, card_image_of_injOn h2, ← card_image_of_injective _ Fin.val_injective, h3,
    card_insert_of_notMem h0]

end Parts

/-! ## Sums over dependent functions -/

section PiSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ j, Fintype (β j)]

theorem sum_sum_update (j : ι) (F : (∀ i, β i) → ℝ) :
    ∑ τ, ∑ t : β j, F (Function.update τ j t) = (Fintype.card (β j) : ℝ) * ∑ τ, F τ := by
  let e : (∀ i, β i) × β j → (∀ i, β i) × β j :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have he : Function.Involutive e := by
    rintro ⟨τ, t⟩
    simp [e]
  calc ∑ τ, ∑ t : β j, F (Function.update τ j t)
      = ∑ p : (∀ i, β i) × β j, F (e p).1 := by rw [Fintype.sum_prod_type]
    _ = ∑ p : (∀ i, β i) × β j, F p.1 := Equiv.sum_comp he.toPerm (fun p => F p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type, mul_sum]
      simp

/-- `f` depends only on the coordinates in `T`. -/
def DepOn (T : Set ι) (f : (∀ j, β j) → ℝ) : Prop :=
  ∀ τ τ', (∀ j ∈ T, τ j = τ' j) → f τ = f τ'

theorem sum_mul_of_depOn {T U : Set ι} (hTU : Disjoint T U) {f g : (∀ j, β j) → ℝ}
    (hf : DepOn T f) (hg : DepOn U g) :
    (Fintype.card (∀ j, β j) : ℝ) * ∑ σ, f σ * g σ = (∑ σ, f σ) * ∑ σ, g σ := by
  classical
  let mix : (∀ j, β j) → (∀ j, β j) → (∀ j, β j) :=
    fun τ τ' j => if j ∈ T then τ j else τ' j
  let e : (∀ j, β j) × (∀ j, β j) → (∀ j, β j) × (∀ j, β j) :=
    fun p => (mix p.1 p.2, mix p.2 p.1)
  have he : Function.Involutive e := by
    rintro ⟨τ, τ'⟩
    ext j <;> by_cases hj : j ∈ T <;> simp [e, mix, hj]
  have h1 : ∀ τ τ', f (mix τ τ') = f τ := fun τ τ' => hf _ _ fun j hj => by simp [mix, hj]
  have h2 : ∀ τ τ', g (mix τ τ') = g τ' := fun τ τ' => hg _ _ fun j hj => by
    have : j ∉ T := fun h => Set.disjoint_left.1 hTU h hj
    simp [mix, this]
  calc (Fintype.card (∀ j, β j) : ℝ) * ∑ σ, f σ * g σ
      = ∑ p : (∀ j, β j) × (∀ j, β j), f p.1 * g p.1 := by
        rw [Fintype.sum_prod_type, mul_sum]
        simp
    _ = ∑ p : (∀ j, β j) × (∀ j, β j), f (e p).1 * g (e p).1 :=
        (Equiv.sum_comp he.toPerm (fun p => f p.1 * g p.1)).symm
    _ = ∑ p : (∀ j, β j) × (∀ j, β j), f p.1 * g p.2 := by simp only [e, h1, h2]
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The average over all dependent functions (the uniform product measure). -/
noncomputable def pavg (F : (∀ j, β j) → ℝ) : ℝ :=
  (∑ τ, F τ) / (Fintype.card (∀ j, β j) : ℝ)

theorem pavg_nonneg {F : (∀ j, β j) → ℝ} (h : ∀ τ, 0 ≤ F τ) : 0 ≤ pavg F :=
  div_nonneg (sum_nonneg fun τ _ => h τ) (Nat.cast_nonneg _)

theorem pavg_mono {F G : (∀ j, β j) → ℝ} (h : ∀ τ, F τ ≤ G τ) : pavg F ≤ pavg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun τ _ => h τ) (Nat.cast_nonneg _)

theorem pavg_const_mul (c : ℝ) (F : (∀ j, β j) → ℝ) :
    pavg (fun τ => c * F τ) = c * pavg F := by
  unfold pavg
  rw [← mul_sum, mul_div_assoc]

theorem sum_pavg {Y : Type*} [Fintype Y] (F : Y → (∀ j, β j) → ℝ) :
    ∑ z, pavg (F z) = pavg (fun τ => ∑ z, F z τ) := by
  unfold pavg
  rw [← sum_div, sum_comm]

variable [∀ j, Nonempty (β j)]

theorem card_pi_ne_zero : (Fintype.card (∀ j, β j) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem pavg_const (c : ℝ) : pavg (fun _ : (∀ j, β j) => c) = c := by
  unfold pavg
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ card_pi_ne_zero]

theorem pavg_mul_of_depOn {T U : Set ι} (hTU : Disjoint T U) {f g : (∀ j, β j) → ℝ}
    (hf : DepOn T f) (hg : DepOn U g) :
    pavg (fun τ => f τ * g τ) = pavg f * pavg g := by
  unfold pavg
  have h := sum_mul_of_depOn hTU hf hg
  have hc := card_pi_ne_zero (β := β)
  rw [div_mul_div_comm, ← h]
  field_simp

theorem pavg_prod_of_depOn {γ : Type*} (S : Finset γ) (T : γ → Set ι)
    (hT : (S : Set γ).PairwiseDisjoint T) (f : γ → (∀ j, β j) → ℝ)
    (hf : ∀ b ∈ S, DepOn (T b) (f b)) :
    pavg (fun τ => ∏ b ∈ S, f b τ) = ∏ b ∈ S, pavg (f b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pavg_const]
  | insert b S hb ih =>
    have hT' : (S : Set γ).PairwiseDisjoint T :=
      hT.subset (by simp)
    have hf' : ∀ b' ∈ S, DepOn (T b') (f b') := fun b' hb' => hf b' (mem_insert_of_mem hb')
    have hdep : DepOn (⋃ b' ∈ S, T b') (fun τ => ∏ b' ∈ S, f b' τ) := by
      intro τ τ' h
      refine prod_congr rfl fun b' hb' => hf' b' hb' τ τ' fun j hj => h j ?_
      exact Set.mem_biUnion hb' hj
    have hdisj : Disjoint (T b) (⋃ b' ∈ S, T b') := by
      rw [Set.disjoint_iUnion₂_right]
      intro b' hb'
      exact hT (by simp) (by simp [hb']) (fun h => hb (h ▸ hb'))
    simp only [prod_insert hb]
    rw [pavg_mul_of_depOn hdisj (hf b (mem_insert_self _ _)) hdep, ih hT' hf']

theorem pavg_mul_coord (j : ι) {h g : (∀ j, β j) → ℝ}
    (hh : ∀ τ t, h (Function.update τ j t) = h τ)
    (hg : ∀ τ, ∑ t : β j, g (Function.update τ j t) = (Fintype.card (β j) : ℝ)) :
    pavg (fun τ => h τ * g τ) = pavg h := by
  unfold pavg
  congr 1
  have hc : (Fintype.card (β j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := sum_sum_update j (fun τ => h τ * g τ)
  simp only [hh, ← mul_sum, hg] at h1
  rw [← sum_mul, mul_comm] at h1
  exact (mul_left_cancel₀ hc h1).symm

end PiSums

/-! ## Push-forwards and the product expansion of relative entropy -/

section PushKL

variable {X : Type*} [Fintype X]

theorem sum_pushLaw_mul {Y : Type*} [Fintype Y] (f : X → Y) (R : X → ℝ) (g : Y → ℝ) :
    ∑ z, pushLaw f R z * g z = ∑ x, R x * g (f x) := by
  classical
  calc ∑ z, pushLaw f R z * g z
      = ∑ z, ∑ x with f x = z, R x * g (f x) := by
        refine sum_congr rfl fun z _ => ?_
        unfold pushLaw
        rw [sum_mul]
        refine sum_congr (by congr) fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = _ := Finset.sum_fiberwise _ _ _

theorem pushLaw_nonneg {Y : Type*} (f : X → Y) {R : X → ℝ} (hr : ∀ x, 0 ≤ R x) (z : Y) :
    0 ≤ pushLaw f R z :=
  sum_nonneg fun x _ => hr x

theorem sum_pushLaw {Y : Type*} [Fintype Y] (f : X → Y) (R : X → ℝ) :
    ∑ z, pushLaw f R z = ∑ x, R x := by
  simpa using sum_pushLaw_mul f R (fun _ => 1)

theorem pushLaw_isLaw {Y : Type*} [Fintype Y] (f : X → Y) {R : X → ℝ} (hR : IsLaw R) :
    IsLaw (pushLaw f R) :=
  ⟨pushLaw_nonneg f hR.nonneg, (sum_pushLaw f R).trans hR.sum_one⟩

theorem le_pushLaw {Y : Type*} (f : X → Y) {R : X → ℝ} (hr : ∀ x, 0 ≤ R x) (x : X) :
    R x ≤ pushLaw f R (f x) := by
  classical
  unfold pushLaw
  refine single_le_sum (f := R) (fun x _ => hr x) ?_
  rw [mem_filter]
  exact ⟨mem_univ _, rfl⟩

theorem exists_of_pushLaw_pos {Y : Type*} (f : X → Y) {R : X → ℝ} {z : Y}
    (h : 0 < pushLaw f R z) : ∃ x, f x = z ∧ R x ≠ 0 := by
  classical
  unfold pushLaw at h
  obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨x, (mem_filter.1 hx).2, hx'⟩

theorem margB_isLaw {s : ℕ} {Z : Fin s → Type} [∀ i, Fintype (Z i)] (B : Finset (Fin s))
    {R : (∀ i, Z i) → ℝ} (hR : IsLaw R) : IsLaw (margB B R) :=
  pushLaw_isLaw _ hR

/-- Gibbs' inequality against a sub-probability reference. -/
theorem finiteKL_nonneg_of_sum_le {R P : X → ℝ} (hr : ∀ x, 0 ≤ R x) (sr : ∑ x, R x = 1)
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x ≤ 1)
    (hs : ∀ x, 0 < R x → 0 < P x) : 0 ≤ finiteKL R P := by
  refine div_nonneg ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  calc
    (0 : ℝ) ≤ ∑ x, (R x - P x) := by rw [sum_sub_distrib, sr]; linarith
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      rcases (hr x).eq_or_lt with hz | hx
      · simpa [← hz] using hp x
      have hy := hs x hx
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
      rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one, Real.log_div hy.ne' hx.ne'] at h
      rw [Real.log_div hx.ne' hy.ne']
      linarith only [h]

theorem finiteKL_self (R : X → ℝ) : finiteKL R R = 0 := by
  unfold finiteKL
  rw [sum_eq_zero, zero_div]
  intro x _
  by_cases hx : R x = 0
  · simp [hx]
  · rw [div_self hx, Real.log_one, mul_zero]

variable {γ : Type*} {Y : γ → Type*} [∀ b, Fintype (Y b)]

/-- Product expansion of relative entropy against a product of functions of
arbitrary statistics `f b`. -/
theorem finiteKL_pushProduct (S : Finset γ) (f : ∀ b, X → Y b) {R : X → ℝ}
    (hr : ∀ x, 0 ≤ R x) (P : ∀ b, Y b → ℝ) (hp : ∀ b z, 0 ≤ P b z)
    (hs : ∀ x, 0 < R x → 0 < ∏ b ∈ S, P b (f b x)) :
    finiteKL R (fun x => ∏ b ∈ S, P b (f b x)) + entropyBits R =
      ∑ b ∈ S, (finiteKL (pushLaw (f b) R) (P b) + entropyBits (pushLaw (f b) R)) := by
  have hsupp : ∀ b ∈ S, ∀ z, 0 < pushLaw (f b) R z → 0 < P b z := by
    intro b hb z hz
    obtain ⟨x, rfl, hx⟩ := exists_of_pushLaw_pos (f b) hz
    exact (hp b (f b x)).lt_of_ne
      (prod_ne_zero_iff.mp (hs x ((hr x).lt_of_ne hx.symm)).ne' b hb).symm
  rw [finiteKL_add_entropy hr hs]
  have hm : ∀ b ∈ S, finiteKL (pushLaw (f b) R) (P b) + entropyBits (pushLaw (f b) R) =
      -(∑ x, R x * Real.log (P b (f b x))) / Real.log 2 := by
    intro b hb
    rw [finiteKL_add_entropy (pushLaw_nonneg (f b) hr) (hsupp b hb), sum_pushLaw_mul]
  rw [sum_congr rfl hm, ← sum_div, sum_neg_distrib, sum_comm]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rcases (hr x).eq_or_lt with hz | hx
  · simp [← hz]
  rw [Real.log_prod (prod_ne_zero_iff.mp (hs x hx).ne'), mul_sum]

/-- Inequality (1) for a reference dominated by a product of sub-probability laws of
statistics. -/
theorem cut_entropy_push (S : Finset γ) (f : ∀ b, X → Y b) {R Q : X → ℝ}
    (hr : ∀ x, 0 ≤ R x) (sr : ∑ x, R x = 1)
    (P : ∀ b, Y b → ℝ) (hp : ∀ b z, 0 ≤ P b z) (sp : ∀ b ∈ S, ∑ z, P b z ≤ 1)
    (hs : ∀ x, 0 < R x → 0 < Q x) {w : ℕ}
    (hd : ∀ x, Q x ≤ (2 : ℝ) ^ w * ∏ b ∈ S, P b (f b x)) :
    (∑ b ∈ S, entropyBits (pushLaw (f b) R)) - entropyBits R - w ≤ finiteKL R Q := by
  have hs' (x) (hx : 0 < R x) : 0 < ∏ b ∈ S, P b (f b x) :=
    pos_of_mul_pos_right ((hs x hx).trans_le (hd x)) (by positivity)
  have hsupp : ∀ b ∈ S, ∀ z, 0 < pushLaw (f b) R z → 0 < P b z := by
    intro b hb z hz
    obtain ⟨x, rfl, hx⟩ := exists_of_pushLaw_pos (f b) hz
    exact (hp b (f b x)).lt_of_ne
      (prod_ne_zero_iff.mp (hs' x ((hr x).lt_of_ne hx.symm)).ne' b hb).symm
  have hg : 0 ≤ ∑ b ∈ S, finiteKL (pushLaw (f b) R) (P b) :=
    sum_nonneg fun b hb => finiteKL_nonneg_of_sum_le (pushLaw_nonneg (f b) hr)
      ((sum_pushLaw (f b) R).trans sr) (hp b) (sp b hb) (hsupp b hb)
  have hprod := finiteKL_pushProduct S f hr P hp hs'
  rw [sum_add_distrib] at hprod
  have hdom := finiteKL_le_of_domination (P := fun x => ∏ b ∈ S, P b (f b x)) hr sr hs hd
  linarith only [hprod, hg, hdom]

end PushKL

/-! ## Chains -/

section ChainSec

variable {s : ℕ} {Z : Fin s → Type} [∀ i, Fintype (Z i)] {w : ℕ → ℕ}

theorem Chain.m_pos (c : Chain Z w) (j : Fin (s + 1)) : 0 < c.m j := by
  induction j using Fin.induction with
  | zero => rw [c.m_zero]; exact one_pos
  | succ i ih =>
    by_contra h
    have h0 : c.m i.succ = 0 := by omega
    have h1 := c.K_sum i ⟨0, ih⟩
    have : IsEmpty (Fin (c.m i.succ)) := by rw [h0]; infer_instance
    simp at h1

instance Chain.instNonemptyState (c : Chain Z w) (j : Fin (s + 1)) : Nonempty (Fin (c.m j)) :=
  ⟨⟨0, c.m_pos j⟩⟩

theorem Chain.m_ne_zero (c : Chain Z w) (j : Fin (s + 1)) : (c.m j : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (c.m_pos j).ne'

/-- The kernel rescaled by the size of the outgoing alphabet. -/
noncomputable def Chain.Kn (c : Chain Z w) (i : Fin s) (u : Fin (c.m i.castSucc)) (y : Z i)
    (t : Fin (c.m i.succ)) : ℝ :=
  (c.m i.succ : ℝ) * c.K i u y t

/-- The rescaled kernel, restarted with a uniform incoming state at the cuts in `J`. -/
noncomputable def Chain.Kr (c : Chain Z w) (J : Finset ℕ) (i : Fin s)
    (u : Fin (c.m i.castSucc)) (y : Z i) (t : Fin (c.m i.succ)) : ℝ :=
  if (i : ℕ) ∈ J then (∑ u', c.Kn i u' y t) / (c.m i.castSucc : ℝ) else c.Kn i u y t

theorem Chain.Kn_nonneg (c : Chain Z w) (i : Fin s) (u : Fin (c.m i.castSucc)) (y : Z i)
    (t : Fin (c.m i.succ)) : 0 ≤ c.Kn i u y t :=
  mul_nonneg (Nat.cast_nonneg _) (c.K_nonneg i u y t)

theorem Chain.Kr_nonneg (c : Chain Z w) (J : Finset ℕ) (i : Fin s)
    (u : Fin (c.m i.castSucc)) (y : Z i) (t : Fin (c.m i.succ)) : 0 ≤ c.Kr J i u y t := by
  unfold Chain.Kr
  split
  · exact div_nonneg (sum_nonneg fun u' _ => c.Kn_nonneg i u' y t) (Nat.cast_nonneg _)
  · exact c.Kn_nonneg i u y t

theorem Chain.Kr_indep (c : Chain Z w) {J : Finset ℕ} {i : Fin s} (hi : (i : ℕ) ∈ J)
    (u u' : Fin (c.m i.castSucc)) (y : Z i) (t : Fin (c.m i.succ)) :
    c.Kr J i u y t = c.Kr J i u' y t := by
  simp [Chain.Kr, hi]

theorem Chain.Kn_le (c : Chain Z w) (J : Finset ℕ) (i : Fin s)
    (u : Fin (c.m i.castSucc)) (y : Z i) (t : Fin (c.m i.succ)) :
    c.Kn i u y t ≤ (if (i : ℕ) ∈ J then (c.m i.castSucc : ℝ) else 1) * c.Kr J i u y t := by
  unfold Chain.Kr
  split
  · rw [mul_div_cancel₀ _ (c.m_ne_zero _)]
    exact single_le_sum (f := fun u' => c.Kn i u' y t) (fun u' _ => c.Kn_nonneg i u' y t)
      (mem_univ u)
  · rw [one_mul]

theorem Chain.Kn_sum (c : Chain Z w) (i : Fin s) (u : Fin (c.m i.castSucc)) :
    ∑ t, ∑ y, c.Kn i u y t = (c.m i.succ : ℝ) := by
  unfold Chain.Kn
  rw [sum_comm]
  simp only [← mul_sum]
  rw [c.K_sum, mul_one]

theorem Chain.Kr_sum (c : Chain Z w) (J : Finset ℕ) (i : Fin s) (u : Fin (c.m i.castSucc)) :
    ∑ t, ∑ y, c.Kr J i u y t = (c.m i.succ : ℝ) := by
  unfold Chain.Kr
  split
  · simp only [← sum_div]
    have : ∑ t, ∑ y, ∑ u', c.Kn i u' y t = ∑ u' : Fin (c.m i.castSucc), (c.m i.succ : ℝ) :=
      ((sum_congr rfl fun t _ => sum_comm).trans sum_comm).trans
        (sum_congr rfl fun u' _ => c.Kn_sum i u')
    rw [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (c.m_ne_zero _)]
  · exact c.Kn_sum i u

theorem Chain.card_paths (c : Chain Z w) :
    (Fintype.card (∀ j, Fin (c.m j)) : ℝ) = ∏ i : Fin s, (c.m i.succ : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod, Fin.prod_univ_succ]
  simp [c.m_zero]

theorem Chain.law_eq_pavg (c : Chain Z w) (y : ∀ i, Z i) :
    c.law y = pavg (fun τ : ∀ j, Fin (c.m j) =>
      ∏ i, c.Kn i (τ i.castSucc) (y i) (τ i.succ)) := by
  unfold pavg Chain.Kn Chain.law
  simp only [prod_mul_distrib]
  rw [← mul_sum, c.card_paths, mul_div_cancel_left₀]
  exact prod_ne_zero_iff.2 fun i _ => c.m_ne_zero _

/-- Summing out the states along any set of steps of row-stochastic (rescaled) matrices. -/
theorem Chain.pavg_path_one (c : Chain Z w) (B : Finset (Fin s))
    (G : ∀ i : Fin s, Fin (c.m i.castSucc) → Fin (c.m i.succ) → ℝ)
    (hG : ∀ i u, ∑ t, G i u t = (c.m i.succ : ℝ)) :
    pavg (fun τ : ∀ j, Fin (c.m j) => ∏ i ∈ B, G i (τ i.castSucc) (τ i.succ)) = 1 := by
  induction B using Finset.induction_on_max with
  | empty => simp [pavg_const]
  | insert a B hB ih =>
    have ha : a ∉ B := fun h => lt_irrefl _ (hB a h)
    simp only [prod_insert ha]
    rw [← ih]
    simp only [mul_comm (G a _ _)]
    refine pavg_mul_coord a.succ ?_ ?_
    · intro τ t
      refine prod_congr rfl fun i hi => ?_
      have hlt : (i : ℕ) < a := hB i hi
      have h1 : i.castSucc ≠ a.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have h2 : i.succ ≠ a.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    · intro τ
      have h1 : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ).ne
      simp only [Function.update_of_ne h1, Function.update_self]
      rw [hG, Fintype.card_fin]

/-- (a) The output law of a chain is a probability law. -/
theorem Chain.law_isLaw (c : Chain Z w) : IsLaw c.law := by
  constructor
  · intro y
    exact sum_nonneg fun τ _ => prod_nonneg fun i _ => c.K_nonneg _ _ _ _
  · simp only [c.law_eq_pavg]
    rw [sum_pavg]
    have h : ∀ τ : ∀ j, Fin (c.m j),
        ∑ y : ∀ i, Z i, ∏ i, c.Kn i (τ i.castSucc) (y i) (τ i.succ) =
          ∏ i ∈ (univ : Finset (Fin s)), ∑ y : Z i, c.Kn i (τ i.castSucc) y (τ i.succ) := by
      intro τ
      rw [Fintype.prod_sum]
    simp only [h]
    exact c.pavg_path_one univ (fun i u t => ∑ y, c.Kn i u y t) (fun i u => c.Kn_sum i u)

/-- The law of the part `B` of the chain restarted at the cuts `J`, as a function of the
blocks in `B`.  (For `B` a part of the partition this is the law of the sub-chain on `B`
started from a uniform state.) -/
noncomputable def Chain.partLaw (c : Chain Z w) (J : Finset ℕ) (B : Finset (Fin s))
    (z : ∀ i : B, Z i) : ℝ :=
  pavg (fun τ : ∀ j, Fin (c.m j) =>
    ∏ i : B, c.Kr J i (τ (i : Fin s).castSucc) (z i) (τ (i : Fin s).succ))

theorem Chain.partLaw_nonneg (c : Chain Z w) (J : Finset ℕ) (B : Finset (Fin s))
    (z : ∀ i : B, Z i) : 0 ≤ c.partLaw J B z :=
  pavg_nonneg fun _ => prod_nonneg fun _ _ => c.Kr_nonneg _ _ _ _ _

theorem Chain.partLaw_sum (c : Chain Z w) (J : Finset ℕ) (B : Finset (Fin s)) :
    ∑ z, c.partLaw J B z = 1 := by
  unfold Chain.partLaw
  rw [sum_pavg]
  have h : ∀ τ : ∀ j, Fin (c.m j),
      ∑ z : ∀ i : B, Z i, ∏ i : B, c.Kr J i (τ (i : Fin s).castSucc) (z i) (τ (i : Fin s).succ) =
        ∏ i ∈ B, ∑ y : Z i, c.Kr J i (τ i.castSucc) y (τ i.succ) := by
    intro τ
    rw [← Fintype.prod_sum
      (fun (i : B) (y : Z i) => c.Kr J i (τ (i : Fin s).castSucc) y (τ (i : Fin s).succ))]
    exact Finset.prod_coe_sort B
      (fun i => ∑ y : Z i, c.Kr J i (τ i.castSucc) y (τ i.succ))
  simp only [h]
  exact c.pavg_path_one B (fun i u t => ∑ y, c.Kr J i u y t) (fun i u => c.Kr_sum J i u)

theorem Chain.partLaw_restrict (c : Chain Z w) (J : Finset ℕ) (B : Finset (Fin s))
    (y : ∀ i, Z i) :
    c.partLaw J B (fun i => y i) = pavg (fun τ : ∀ j, Fin (c.m j) =>
      ∏ i ∈ B, c.Kr J i (τ i.castSucc) (y i) (τ i.succ)) := by
  unfold Chain.partLaw
  congr 1
  funext τ
  exact Finset.prod_coe_sort B (fun i => c.Kr J i (τ i.castSucc) (y i) (τ i.succ))

/-- The state coordinates the restarted part `B` depends on. -/
def stateDeps (J : Finset ℕ) (B : Finset (Fin s)) : Set (Fin (s + 1)) :=
  {j | ∃ i ∈ B, j = i.succ ∨ (j = i.castSucc ∧ (i : ℕ) ∉ J)}

theorem stateDeps_disjoint {J : Finset ℕ} {B B' : Finset (Fin s)} (hB : B ∈ parts s J)
    (hB' : B' ∈ parts s J) (hne : B ≠ B') : Disjoint (stateDeps J B) (stateDeps J B') := by
  rw [Set.disjoint_left]
  rintro j ⟨i, hi, h⟩ ⟨i', hi', h'⟩
  apply hne
  rw [eq_part_of_mem_parts hB hi, eq_part_of_mem_parts hB' hi']
  refine (part_eq_of_mem ?_).symm
  rw [mem_part_iff]
  intro j' hj'
  have e1 : (j : ℕ) = i + 1 ∨ ((j : ℕ) = i ∧ (i : ℕ) ∉ J) := by
    rcases h with h | ⟨h, hn⟩
    · left; simp [h]
    · right; exact ⟨by simp [h], hn⟩
  have e2 : (j : ℕ) = i' + 1 ∨ ((j : ℕ) = i' ∧ (i' : ℕ) ∉ J) := by
    rcases h' with h | ⟨h, hn⟩
    · left; simp [h]
    · right; exact ⟨by simp [h], hn⟩
  rcases e1 with e1 | ⟨e1, n1⟩ <;> rcases e2 with e2 | ⟨e2, n2⟩
  · omega
  · have : j' ≠ (i' : ℕ) := fun h => n2 (h ▸ hj')
    omega
  · have : j' ≠ (i : ℕ) := fun h => n1 (h ▸ hj')
    omega
  · omega

theorem Chain.depOn_part (c : Chain Z w) (J : Finset ℕ) (B : Finset (Fin s)) (y : ∀ i, Z i) :
    DepOn (stateDeps J B) (fun τ : ∀ j, Fin (c.m j) =>
      ∏ i ∈ B, c.Kr J i (τ i.castSucc) (y i) (τ i.succ)) := by
  intro τ τ' h
  refine prod_congr rfl fun i hi => ?_
  have h1 : τ i.succ = τ' i.succ := h _ ⟨i, hi, Or.inl rfl⟩
  rw [h1]
  by_cases hJ : (i : ℕ) ∈ J
  · exact c.Kr_indep hJ _ _ _ _
  · have h2 : τ i.castSucc = τ' i.castSucc := h _ ⟨i, hi, Or.inr ⟨rfl, hJ⟩⟩
    rw [h2]

theorem Chain.prod_m_le (c : Chain Z w) {J : Finset ℕ} (hJ : J ∈ cutSets s) :
    ∏ i : Fin s, (if (i : ℕ) ∈ J then (c.m i.castSucc : ℝ) else 1) ≤ (2 : ℝ) ^ wsum w J := by
  have hJ' : ∀ j ∈ J, 1 ≤ j ∧ j ≤ s - 1 := fun j hj => by
    have := (mem_powerset.1 hJ) hj
    simpa using this
  calc ∏ i : Fin s, (if (i : ℕ) ∈ J then (c.m i.castSucc : ℝ) else 1)
      ≤ ∏ i : Fin s, (if (i : ℕ) ∈ J then (2 : ℝ) ^ w i else 1) := by
        refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · split <;> positivity
        · split
          · rename_i h
            have := hJ' _ h
            have hm := c.m_le i.castSucc (by simp; omega) (by simp)
            have : (c.m i.castSucc : ℝ) ≤ ((2 ^ w i : ℕ) : ℝ) := by
              exact_mod_cast hm
            simpa using this
          · exact le_rfl
    _ = ∏ n ∈ range s, (if n ∈ J then (2 : ℝ) ^ w n else 1) :=
        Fin.prod_univ_eq_prod_range (fun n => if n ∈ J then (2 : ℝ) ^ w n else 1) s
    _ = ∏ n ∈ range s ∩ J, (2 : ℝ) ^ w n := prod_ite_mem _ _ _
    _ = (2 : ℝ) ^ wsum w J := by
        have : range s ∩ J = J := by
          rw [inter_eq_right]
          intro j hj
          have := hJ' j hj
          rw [mem_range]
          omega
        rw [this, prod_pow_eq_pow_sum, wsum]

/-- Domination of the chain law by the product over the parts of the restarted laws:
`Q(y) ≤ 2^{w(J)} ∏_B P_B(y_B)`. -/
theorem Chain.law_le_prod_partLaw (c : Chain Z w) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (y : ∀ i, Z i) :
    c.law y ≤ (2 : ℝ) ^ wsum w J * ∏ B ∈ parts s J, c.partLaw J B (fun i => y i) := by
  set M : ℝ := ∏ i : Fin s, (if (i : ℕ) ∈ J then (c.m i.castSucc : ℝ) else 1) with hM
  have hprod : pavg (fun τ : ∀ j, Fin (c.m j) =>
      ∏ i, c.Kr J i (τ i.castSucc) (y i) (τ i.succ)) =
      ∏ B ∈ parts s J, c.partLaw J B (fun i => y i) := by
    simp only [c.partLaw_restrict]
    rw [← pavg_prod_of_depOn (parts s J) (stateDeps J)
      (fun B hB B' hB' hne => stateDeps_disjoint hB hB' hne) _
      (fun B _ => c.depOn_part J B y)]
    congr 1
    funext τ
    have h := prod_biUnion (s := parts s J) (t := id)
      (f := fun i => c.Kr J i (τ i.castSucc) (y i) (τ i.succ)) parts_pairwiseDisjoint
    rw [biUnion_parts] at h
    exact h
  have hnn : 0 ≤ ∏ B ∈ parts s J, c.partLaw J B (fun i => y i) :=
    prod_nonneg fun B _ => c.partLaw_nonneg J B _
  calc c.law y
      = pavg (fun τ : ∀ j, Fin (c.m j) => ∏ i, c.Kn i (τ i.castSucc) (y i) (τ i.succ)) :=
        c.law_eq_pavg y
    _ ≤ pavg (fun τ : ∀ j, Fin (c.m j) =>
          M * ∏ i, c.Kr J i (τ i.castSucc) (y i) (τ i.succ)) := by
        refine pavg_mono fun τ => ?_
        rw [hM, ← prod_mul_distrib]
        exact prod_le_prod₀ (fun i _ => c.Kn_nonneg _ _ _ _) fun i _ => c.Kn_le J i _ _ _
    _ = M * ∏ B ∈ parts s J, c.partLaw J B (fun i => y i) := by
        rw [pavg_const_mul, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (c.prod_m_le hJ) hnn

/-- (b) The cut inequality, equation (1) of the paper, for chains. -/
theorem cut_inequality (c : Chain Z w) {R : (∀ i, Z i) → ℝ} (hR : IsLaw R)
    (hac : AbsCont R c.law) {J : Finset ℕ} (hJ : J ∈ cutSets s) :
    (∑ B ∈ parts s J, entropyBits (margB B R)) - entropyBits R - (wsum w J : ℝ) ≤
      finiteKL R c.law :=
  cut_entropy_push (parts s J) (fun (B : Finset (Fin s)) (y : ∀ i, Z i) (i : B) => y i)
    hR.nonneg hR.sum_one (fun B => c.partLaw J B) (fun B => c.partLaw_nonneg J B)
    (fun B _ => (c.partLaw_sum J B).le) hac (c.law_le_prod_partLaw hJ)

end ChainSec

end AffineMemory

end
