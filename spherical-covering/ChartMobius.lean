module

public import ChartInversion

@[expose] public section

namespace SphericalCovering.ChartGaussian.Inversion

open Equiv Finset
open scoped Classical

noncomputable section

variable {α β : Type}

/-- The orbits of `σ` are the fibers of `f`: every invariant predicate is constant
on each fiber, and `f` itself is invariant. -/
private def Cycles (σ : Perm α) (f : α → β) : Prop :=
  (∀ i, f (σ i) = f i) ∧ ∀ g : α → Prop, (∀ i, g (σ i) = g i) →
    ∀ i j, f i = f j → g i = g j

private theorem merge_iff {π τ : Setoid α} (h : π ≤ τ) (σ : Perm (Quotient π)) :
    merge π σ = τ ↔ Cycles σ (fun q => Quotient.mk τ q.out) := by
  constructor
  · intro e
    refine ⟨fun i => Quotient.sound ((merge_le_iff.mp e.le).2 i), ?_⟩
    intro g hg i j hij
    let R := Setoid.ker (fun a => g (Quotient.mk π a))
    have hR : merge π σ ≤ R := by
      refine merge_le_iff.mpr ⟨Setoid.le_def.mpr fun {_ _} h' => congrArg g (Quotient.sound h'), ?_⟩
      intro q
      simpa only [R, Setoid.ker_def, Quotient.out_eq] using hg q
    rw [e] at hR
    have he := Setoid.le_def.mp hR (Quotient.exact hij)
    simpa only [R, Setoid.ker_def, Quotient.out_eq] using he
  · rintro ⟨hσ, hc⟩
    refine le_antisymm (merge_le_iff.mpr ⟨h, fun q => Quotient.exact (hσ q)⟩) ?_
    let R := merge π σ
    obtain ⟨hπ, hr⟩ := merge_le_iff.mp (le_refl R)
    refine Setoid.le_def.mpr fun {i j} hij => ?_
    have he := hc (fun q => R i q.out) (fun q => propext
      ⟨fun ht => R.trans ht (hr q), fun ht => R.trans ht (R.symm (hr q))⟩)
      (Quotient.mk π i) (Quotient.mk π j) (Quotient.sound (τ.trans
        (Setoid.le_def.mp h (Quotient.mk_out i))
        (τ.trans hij (τ.symm (Setoid.le_def.mp h (Quotient.mk_out j))))))
    exact R.trans (he.mp (R.symm (Setoid.le_def.mp hπ (Quotient.mk_out i))))
      (Setoid.le_def.mp hπ (Quotient.mk_out j))

variable [DecidableEq α]

private def splitOff (f : α → β) (x a : α) : Option β := if a = x then none else some (f a)

private theorem split_eq {f : α → β} {x i j : α} :
    splitOff f x i = splitOff f x j ↔ f i = f j ∧ (i = x ↔ j = x) := by
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [splitOff, hi, hj]

omit [DecidableEq α] in
private theorem Cycles.moves {f : α → β} {σ : Perm α} (h : Cycles σ f) {x y : α}
    (hxy : x ≠ y) (he : f x = f y) : σ x ≠ x := by
  intro hx
  have hc := h.2 (fun i => i = x) (fun i => propext (show σ i = x ↔ i = x by
    rw [← hx, σ.injective.eq_iff, hx])) x y he
  exact hxy (hc.mp rfl).symm

/-- Cutting the arc `x ↦ y` splits `x` off as a fixed point. Conversely, inserting
`x` immediately before `y` joins its singleton orbit to the orbit of `y`. -/
private theorem cut_iff (f : α → β) {x y : α} (hne : x ≠ y) (he : f y = f x)
    (σ : Perm α) :
    (Cycles σ f ∧ σ x = y) ↔ Cycles (swap x y * σ) (splitOff f x) := by
  let δ := swap x y * σ
  have hs (a : α) : f (swap x y a) = f a := by
    by_cases hx : a = x
    · simp [hx, he]
    by_cases hy : a = y
    · simp [hy, he]
    rw [swap_apply_of_ne_of_ne hx hy]
  constructor
  · rintro ⟨hc, hx⟩
    have hδ : δ x = x := by simp [δ, hx]
    refine ⟨fun i => split_eq.mpr ⟨(hs (σ i)).trans (hc.1 i), ?_⟩, ?_⟩
    · change δ i = x ↔ i = x
      exact ⟨fun h => δ.injective (h.trans hδ.symm), fun e => e.symm ▸ hδ⟩
    intro g hg i j hij
    obtain ⟨heq, hx'⟩ := split_eq.mp hij
    by_cases hi : i = x
    · rw [hi, hx'.mp hi]
    have hj := mt hx'.mpr hi
    let g' := fun a => if a = x then g y else g a
    have hg' (a : α) : g' (σ a) = g' a := by
      by_cases ha : a = x
      · simp [g', ha, hx]
      have hy : σ a ≠ y := fun h => ha (σ.injective (h.trans hx.symm))
      have H := hg a
      rw [Perm.mul_apply] at H
      by_cases hi' : σ a = x
      · simpa [g', ha, hi'] using H
      rw [swap_apply_of_ne_of_ne hi' hy] at H
      simpa [g', hi', ha] using H
    simpa [g', hi, hj] using hc.2 g' hg' i j heq
  · intro hc
    have hδ : δ x = x := (split_eq.mp (hc.1 x)).2.mpr rfl
    have hx : σ x = y := (swap x y).injective (hδ.trans (swap_apply_right x y).symm)
    refine ⟨⟨fun i => (hs (σ i)).symm.trans (split_eq.mp (hc.1 i)).1, ?_⟩, hx⟩
    intro g hg i j hij
    have hgy : g y = g x := hx ▸ hg x
    have hs' (a : α) : g (swap x y a) = g a := by
      by_cases ha : a = x
      · simp [ha, hgy]
      by_cases hb : a = y
      · simp [hb, hgy]
      rw [swap_apply_of_ne_of_ne ha hb]
    have H := hc.2 g (fun i => (hs' (σ i)).trans (hg i))
    have replace (a : α) : ∃ b, b ≠ x ∧ f b = f a ∧ g b = g a := by
      by_cases ha : a = x
      · subst a; exact ⟨y, hne.symm, he, hgy⟩
      exact ⟨a, ha, rfl, rfl⟩
    obtain ⟨a, ha, hfa, hga⟩ := replace i
    obtain ⟨b, hb, hfb, hgb⟩ := replace j
    exact hga.symm.trans ((H a b (split_eq.mpr ⟨hfa.trans (hij.trans hfb.symm),
      by simp [ha, hb]⟩)).trans hgb)

variable [Fintype α]

private def signedCount (f : α → β) : ℤ :=
  ∑ σ : Perm α, if Cycles σ f then (Perm.sign σ : ℤ) else 0

private theorem signedCount_cut (f : α → β) {x y : α} (hne : x ≠ y) (he : f y = f x) :
    (∑ σ : Perm α, if Cycles σ f ∧ σ x = y then (Perm.sign σ : ℤ) else 0) =
      -signedCount (splitOff f x) := by
  unfold signedCount
  rw [← Equiv.sum_comp (Equiv.mulLeft (swap x y)) (fun σ : Perm α =>
    if Cycles σ (splitOff f x) then (Perm.sign σ : ℤ) else 0), ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  change _ = - (if Cycles (swap x y * σ) (splitOff f x) then
    (Perm.sign (swap x y * σ) : ℤ) else 0)
  simp only [cut_iff f hne he, Perm.sign_mul, Perm.sign_swap hne]
  split <;> simp

private def fiber (f : α → β) (b : β) := univ.filter fun a => f a = b

private theorem signedCount_step (f : α → β) {x z : α} (hne : x ≠ z) (he : f x = f z) :
    signedCount f = -((fiber f (f x)).erase x).card * signedCount (splitOff f x) := by
  let s := (fiber f (f x)).erase x
  have hs (y : α) : y ∈ s ↔ y ≠ x ∧ f y = f x := by simp [s, fiber]
  have H (σ : Perm α) : (if Cycles σ f then (Perm.sign σ : ℤ) else 0) =
      ∑ y ∈ s, if Cycles σ f ∧ σ x = y then (Perm.sign σ : ℤ) else 0 := by
    by_cases hc : Cycles σ f
    · have hx := (hs (σ x)).mpr ⟨hc.moves hne he, hc.1 x⟩
      simp [hc, hx]
    simp [hc]
  unfold signedCount at *
  simp only [H]
  rw [sum_comm]
  have e (y : α) (hy : y ∈ s) := signedCount_cut f (hs y |>.mp hy).1.symm (hs y |>.mp hy).2
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  unfold signedCount s
  ring

private theorem signedCount_injective (f : α → β) (hf : Function.Injective f) :
    signedCount f = 1 := by
  have he (σ : Perm α) : Cycles σ f ↔ σ = 1 := by
    refine ⟨fun h => Equiv.ext fun i => hf (h.1 i), ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun g _ i j e => congrArg g (hf e)⟩
  simp [signedCount, he]

private def factor (r : ℕ) : ℤ := (-1 : ℤ) ^ (r - 1) * (r - 1).factorial

private theorem factor_step (r : ℕ) (hr : 2 ≤ r) :
    factor r = -((r - 1 : ℕ) : ℤ) * factor (r - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
  unfold factor
  rw [show r - 1 = m + 1 by omega, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul]
  ring

variable [Fintype β]

private theorem product_step (f : α → β) {x z : α} (hne : x ≠ z) (he : f x = f z) :
    (∏ b, factor (fiber f b).card) =
      -((fiber f (f x)).erase x).card * ∏ b, factor (fiber (splitOff f x) b).card := by
  have none : fiber (splitOff f x) none = {x} := by
    ext a
    by_cases hx : a = x <;> simp [fiber, splitOff, hx]
  have some (b : β) : fiber (splitOff f x) (Option.some b) = (fiber f b).erase x := by
    ext a
    by_cases hx : a = x <;> simp [fiber, splitOff, hx]
  have hx : x ∈ fiber f (f x) := by simp [fiber]
  have hz : z ∈ fiber f (f x) := by simp [fiber, he]
  have hc : 2 ≤ (fiber f (f x)).card := by
    by_contra! h
    exact hne (card_le_one.mp (by omega : (fiber f (f x)).card ≤ 1) _ hx _ hz)
  rw [Fintype.prod_option, none, card_singleton, show factor 1 = 1 by norm_num [factor], one_mul]
  rw [← mul_prod_erase _ (fun b => factor (fiber f b).card) (mem_univ (f x)),
    ← mul_prod_erase _ (fun b => factor (fiber (splitOff f x) (Option.some b)).card)
      (mem_univ (f x)), factor_step _ hc, some, card_erase_of_mem hx, mul_assoc]
  congr 2
  refine prod_congr rfl fun b hb => ?_
  have hb' : x ∉ fiber f b := by simp [fiber, Ne.symm (mem_erase.mp hb).1]
  rw [some, erase_eq_of_notMem hb']

private def collisions (f : α → β) := univ.filter fun p : α × α => f p.1 = f p.2

omit [DecidableEq α] [Fintype β] in
private theorem mem_collisions {f : α → β} {p : α × α} :
    p ∈ collisions f ↔ f p.1 = f p.2 := by simp [collisions]

omit [Fintype β] in
private theorem collisions_lt (f : α → β) {x z : α} (hne : x ≠ z) (he : f x = f z) :
    (collisions (splitOff f x)).card < (collisions f).card := by
  apply card_lt_card
  have H : collisions (splitOff f x) ⊆ collisions f := by
    intro p hp
    exact mem_collisions.mpr (split_eq.mp (mem_collisions.mp hp)).1
  refine (ssubset_iff_of_subset H).mpr ⟨(x, z), ?_, ?_⟩
  · exact mem_collisions.mpr he
  · simp [mem_collisions, splitOff, hne.symm]

/-- Count permutations with prescribed orbits, with their signs. The induction
splits off a point in a nonsingleton fiber; its former successor is arbitrary
among the other points of that fiber. -/
private theorem signedCount_eq (f : α → β) :
    signedCount f = ∏ b, factor (fiber f b).card := by
  suffices ∀ m : ℕ, ∀ {γ : Type} [Fintype γ] (g : α → γ), (collisions g).card = m →
      signedCount g = ∏ b, factor (fiber g b).card from this _ f rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro γ _ g hm
    by_cases hg : Function.Injective g
    · rw [signedCount_injective g hg]
      symm
      refine prod_eq_one fun b _ => ?_
      have hc : (fiber g b).card ≤ 1 := card_le_one.mpr fun a ha c hc =>
        hg ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
      simp [factor, Nat.sub_eq_zero_of_le hc]
    unfold Function.Injective at hg
    push Not at hg
    obtain ⟨x, z, he, hne⟩ := hg
    have hlt := collisions_lt g hne he
    rw [hm] at hlt
    rw [signedCount_step g hne he, product_step g hne he, ih _ hlt _ rfl]

/-- Number of `π`-blocks in the `τ`-block `D` when `π ≤ τ`. -/
def blockCount (π τ : Setoid α) (D : Quotient τ) : ℕ :=
  (univ.filter fun q : Quotient π => Quotient.mk τ q.out = D).card

omit [DecidableEq α] in
/-- The signed cycle formula for the partition-lattice Möbius function. -/
theorem mobius_eq_product {π τ : Setoid α} (h : π ≤ τ) :
    mobius π τ = ∏ D : Quotient τ,
      (-1 : ℤ) ^ (blockCount π τ D - 1) * (blockCount π τ D - 1).factorial := by
  unfold mobius
  simp only [merge_iff h]
  refine (signedCount_eq (fun q : Quotient π => Quotient.mk τ q.out)).trans ?_
  refine prod_congr rfl fun D _ => congrArg factor ?_
  unfold blockCount fiber
  exact congrArg Finset.card (Finset.ext fun q => by simp)

omit [DecidableEq α] in
/-- Formula (chart:inversion) before multiplication by the common power of two. -/
theorem gamma_eq_product (m : Setoid α → ℝ) (τ : Setoid α) :
    gamma m τ = ∑ π : Setoid α with π ≤ τ, m π *
      ∏ D : Quotient τ, (-1 : ℝ) ^ (blockCount π τ D - 1) *
        (blockCount π τ D - 1).factorial := by
  rw [gamma_eq]
  refine sum_congr rfl fun π hπ => ?_
  rw [mobius_eq_product (mem_filter.mp hπ).2]
  push_cast
  rfl

end

end SphericalCovering.ChartGaussian.Inversion
