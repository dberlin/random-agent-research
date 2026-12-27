module

public import Mathlib

/-!
# Theorem 6, products: signs, derivatives, Gowers–Cauchy–Schwarz

Tools for `Thm6.SelExists` (the probabilistic core of Theorem 6).

* `sgn a = (-1)^a` for `a : ZMod 2`.
* `avg F` is the uniform average over a finite type.
* `dk k f h c = ∑_{s ∈ F₂^k} f (c + ∑_l s_l h_l)`, the `k`-fold derivative of
  `f : G → F₂` in characteristic two.
* `gcs`: `|E_c (-1)^{f c}|^{2^{k+1}} ≤ E_h E_c (-1)^{dk (k+1) f h c}`
  (Gowers–Cauchy–Schwarz on a finite `F₂`-module).
* `dk_prod_affine`: the `k`-fold derivative of a product of `k` affine maps
  is the permanent of the linear parts, independent of the base point.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset

noncomputable section

/-! ### Signs of `F₂` elements -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- `(-1)^a`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this]; simp

theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

theorem sgn_le_one (a : ZMod 2) : sgn a ≤ 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

theorem neg_one_le_sgn (a : ZMod 2) : -1 ≤ sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

/-! ### Averages -/

/-- The uniform average over a finite type. -/
def avg {α : Type*} [Fintype α] (F : α → ℝ) : ℝ := (∑ x, F x) / Fintype.card α

theorem avg_congr {α : Type*} [Fintype α] {F F' : α → ℝ} (h : ∀ x, F x = F' x) :
    avg F = avg F' := by
  unfold avg; rw [Finset.sum_congr rfl fun x _ => h x]

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_le_avg {α : Type*} [Fintype α] {F F' : α → ℝ} (h : ∀ x, F x ≤ F' x) :
    avg F ≤ avg F' := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem abs_avg_le {α : Type*} [Fintype α] (F : α → ℝ) : |avg F| ≤ avg fun x => |F x| := by
  unfold avg
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem avg_nonneg {α : Type*} [Fintype α] {F : α → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ avg F :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_add {α : Type*} [Fintype α] (F F' : α → ℝ) :
    avg (fun x => F x + F' x) = avg F + avg F' := by
  unfold avg; rw [sum_add_distrib, add_div]

theorem avg_mul_left {α : Type*} [Fintype α] (a : ℝ) (F : α → ℝ) :
    avg (fun x => a * F x) = a * avg F := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (F : β → ℝ) :
    avg (fun x => F (e x)) = avg F := by
  unfold avg
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun x => F (e x)) F (fun _ => rfl)]

theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (F : α × β → ℝ) :
    avg F = avg fun a => avg fun b => F (a, b) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

theorem avg_pi_succ {α : Type*} [Fintype α] (k : ℕ) (F : (Fin (k + 1) → α) → ℝ) :
    avg F = avg fun u : α => avg fun h : Fin k → α => F (Fin.cons u h) := by
  rw [← avg_equiv (Fin.consEquiv fun _ : Fin (k + 1) => α) F, avg_prod]
  rfl

theorem avg_pi_zero {α : Type*} [Fintype α] (F : (Fin 0 → α) → ℝ) :
    avg F = F Fin.elim0 := by
  unfold avg
  rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
  exact congrArg F (Subsingleton.elim _ _)

/-- Jensen: `|E F|^n ≤ E |F|^n`. -/
theorem abs_avg_pow_le {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) (n : ℕ) :
    |avg F| ^ n ≤ avg fun x => |F x| ^ n := by
  rcases n with _ | n
  · simp only [pow_zero]
    rw [avg_const]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le F) _).trans ?_
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have J := pow_sum_div_card_le_sum_pow (s := univ) (f := fun x => |F x|)
    (fun x _ => abs_nonneg _) n
  rw [card_univ] at J
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  calc (∑ x, |F x|) ^ (n + 1) * (Fintype.card α : ℝ)
      = (∑ x, |F x|) ^ (n + 1) / (Fintype.card α : ℝ) ^ n * (Fintype.card α : ℝ) ^ (n + 1) := by
        field_simp
        ring
    _ ≤ (∑ x, |F x| ^ (n + 1)) * (Fintype.card α : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right J (by positivity)

/-! ### Derivatives in characteristic two -/

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- `dk k f h c = ∑_{s ∈ F₂^k} f (c + ∑_l s_l h_l)`. -/
def dk (k : ℕ) (f : G → ZMod 2) (h : Fin k → G) (c : G) : ZMod 2 :=
  ∑ s : Fin k → ZMod 2, f (c + ∑ l, s l • h l)

theorem univ_zmod2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) : ∑ a, g a = g 0 + g 1 := by
  rw [univ_zmod2, sum_pair (by decide)]

theorem dk_zero (f : G → ZMod 2) (h : Fin 0 → G) (c : G) : dk 0 f h c = f c := by
  simp [dk]

theorem dk_succ (k : ℕ) (f : G → ZMod 2) (h : Fin (k + 1) → G) (c : G) :
    dk (k + 1) f h c = dk k (fun z => f (z + h 0) + f z) (Fin.tail h) c := by
  unfold dk
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => ZMod 2) _ _ (fun _ => rfl),
    Fintype.sum_prod_type, sum_zmod2, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_smul,
    zero_add, one_smul, Fin.tail]
  rw [add_comm (f _) (f _)]
  congr 2; abel

theorem dk_add (k : ℕ) (f g : G → ZMod 2) (h : Fin k → G) (c : G) :
    dk k (fun z => f z + g z) h c = dk k f h c + dk k g h c := by
  unfold dk; rw [sum_add_distrib]

theorem dk_const_mul (k : ℕ) (a : ZMod 2) (f : G → ZMod 2) (h : Fin k → G) (c : G) :
    dk k (fun z => a * f z) h c = a * dk k f h c := by
  unfold dk; rw [mul_sum]

theorem dk_sum (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → G → ZMod 2) (h : Fin k → G) (c : G) :
    dk k (fun z => ∑ i ∈ s, f i z) h c = ∑ i ∈ s, dk k (f i) h c := by
  unfold dk; rw [sum_comm]

/-! ### Gowers–Cauchy–Schwarz -/

variable [Fintype G]

omit [Module (ZMod 2) G] in
theorem sq_avg_sgn (f : G → ZMod 2) :
    (avg fun c => sgn (f c)) ^ 2 = avg fun u => avg fun c => sgn (f (c + u) + f c) := by
  have hrow : ∀ c : G, (∑ u : G, sgn (f (c + u) + f c)) = (∑ c' : G, sgn (f c')) * sgn (f c) := by
    intro c
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addLeft c) _ _ fun u => ?_
    simp [sgn_add]
  have hnum : (∑ u, ∑ c, sgn (f (c + u) + f c)) = (∑ c, sgn (f c)) ^ 2 := by
    rw [Finset.sum_comm]
    simp only [hrow]
    rw [← mul_sum, sq]
  unfold avg
  simp only [← sum_div]
  rw [hnum, div_pow, div_div, sq (Fintype.card G : ℝ)]

theorem gcs (k : ℕ) (f : G → ZMod 2) :
    |avg fun c => sgn (f c)| ^ (2 ^ (k + 1)) ≤
      avg fun h : Fin (k + 1) → G => avg fun c => sgn (dk (k + 1) f h c) := by
  induction k generalizing f with
  | zero =>
    rw [avg_pi_succ, pow_one, sq_abs, sq_avg_sgn]
    refine le_of_eq (avg_congr fun u => ?_)
    rw [avg_pi_zero]
    refine avg_congr fun c => ?_
    rw [dk_succ, dk_zero, Fin.cons_zero]
  | succ k ih =>
    set a : G → ℝ := fun u => avg fun c => sgn (f (c + u) + f c) with ha
    have h2 : |avg fun c => sgn (f c)| ^ 2 = avg a := by rw [sq_abs, sq_avg_sgn]
    have hnn : 0 ≤ avg a := by rw [← h2]; positivity
    calc |avg fun c => sgn (f c)| ^ (2 ^ (k + 1 + 1))
        = (avg a) ^ (2 ^ (k + 1)) := by rw [pow_succ', pow_mul, h2]
      _ ≤ |avg a| ^ (2 ^ (k + 1)) := by rw [abs_of_nonneg hnn]
      _ ≤ avg fun u => |a u| ^ (2 ^ (k + 1)) := abs_avg_pow_le a _
      _ ≤ avg fun u => avg fun h : Fin (k + 1) → G =>
            avg fun c => sgn (dk (k + 1) (fun z => f (z + u) + f z) h c) :=
          avg_le_avg fun u => ih _
      _ = avg fun h : Fin (k + 1 + 1) → G => avg fun c => sgn (dk (k + 1 + 1) f h c) := by
          rw [avg_pi_succ (k := k + 1)]
          refine avg_congr fun u => avg_congr fun h => avg_congr fun c => ?_
          rw [dk_succ (k + 1) f (Fin.cons u h) c, Fin.cons_zero, Fin.tail_cons]

/-! ### The derivative of a product of affine maps -/

theorem pow_zmod2 (x : ZMod 2) (n : ℕ) : x ^ n = if n = 0 then 1 else x := by
  rcases zmod2_cases x with rfl | rfl
  · rcases n with _ | n <;> simp
  · simp

/-- `∑_s ∏_l (if l ∈ R then s_l else 1) = [R = univ]` over `F₂`. -/
theorem sum_prod_indicator (k : ℕ) (R : Finset (Fin k)) :
    (∑ s : Fin k → ZMod 2, ∏ l, (if l ∈ R then s l else 1)) = if R = univ then 1 else 0 := by
  classical
  rw [← Fintype.prod_sum (fun l (x : ZMod 2) => if l ∈ R then x else 1)]
  have hl : ∀ l : Fin k, (∑ x : ZMod 2, if l ∈ R then x else 1) = if l ∈ R then 1 else 0 := by
    intro l
    rw [sum_zmod2]
    split_ifs
    · simp
    · decide
  simp only [hl]
  split_ifs with hR
  · subst hR; simp
  · obtain ⟨l, hl'⟩ : ∃ l, l ∉ R := by
      by_contra hc
      push Not at hc
      exact hR (eq_univ_of_forall hc)
    exact prod_eq_zero (mem_univ l) (by simp [hl'])

/-- A map `Fin k → Option (Fin k)` hitting every `some l` is `some ∘ σ`. -/
theorem option_surj_perm (k : ℕ) (F : Fin k → Option (Fin k)) (hF : ∀ l, ∃ j, F j = some l) :
    ∃ σ : Equiv.Perm (Fin k), ∀ j, F j = some (σ j) := by
  classical
  have hsurj : ∀ j, ∃ l, F j = some l := by
    by_contra hc
    push Not at hc
    obtain ⟨j₀, hj₀⟩ := hc
    have hnone : F j₀ = none := by
      cases h : F j₀ with
      | none => rfl
      | some l => exact absurd h (hj₀ l)
    -- `some` hits `k` values from the image of `F`, which misses `none` at `j₀`
    have himg : (univ.image fun l : Fin k => (some l : Option (Fin k))) ⊆
        (univ.erase j₀).image F := by
      intro t ht
      obtain ⟨l, -, rfl⟩ := mem_image.mp ht
      obtain ⟨j, hj⟩ := hF l
      have : j ≠ j₀ := by rintro rfl; rw [hnone] at hj; exact absurd hj (by simp)
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨this, mem_univ _⟩, hj⟩
    have h1 : k ≤ ((univ.erase j₀).image F).card := by
      have := card_le_card himg
      rwa [card_image_of_injective _ (Option.some_injective _), card_univ,
        Fintype.card_fin] at this
    have h2 : ((univ.erase j₀).image F).card ≤ k - 1 :=
      card_image_le.trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have : 0 < k := Fin.pos j₀
    omega
  choose G hG using hsurj
  have hGs : Function.Surjective G := by
    intro l
    obtain ⟨j, hj⟩ := hF l
    exact ⟨j, Option.some_injective _ ((hG j).symm.trans hj)⟩
  have hGi : Function.Injective G := Finite.injective_iff_surjective.mpr hGs
  exact ⟨Equiv.ofBijective G ⟨hGi, hGs⟩, fun j => hG j⟩

/-- **Permanent identity in characteristic two.** -/
theorem perm_identity (k : ℕ) (β : Fin k → ZMod 2) (m : Fin k → Fin k → ZMod 2) :
    (∑ s : Fin k → ZMod 2, ∏ j, (β j + ∑ l, s l * m j l)) =
      ∑ σ : Equiv.Perm (Fin k), ∏ j, m j (σ j) := by
  classical
  -- coefficient and indicator of a choice `t`
  let cf : Fin k → Option (Fin k) → ZMod 2 := fun j t =>
    match t with
    | none => β j
    | some l => m j l
  let ind : (Fin k → ZMod 2) → Option (Fin k) → ZMod 2 := fun s t =>
    match t with
    | none => 1
    | some l => s l
  have hexp : ∀ s : Fin k → ZMod 2, ∀ j, β j + ∑ l, s l * m j l =
      ∑ t : Option (Fin k), cf j t * ind s t := by
    intro s j
    rw [Fintype.sum_option]
    simp only [cf, ind, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [hexp]
  simp only [Fintype.prod_sum, prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← mul_sum]
  -- the inner sum over `s`
  have hind : ∀ F : Fin k → Option (Fin k),
      (∑ s : Fin k → ZMod 2, ∏ j, ind s (F j)) =
        if (∀ l, ∃ j, F j = some l) then 1 else 0 := by
    intro F
    set R : Finset (Fin k) := univ.filter fun l => ∃ j, F j = some l with hR
    have hprod : ∀ s : Fin k → ZMod 2, (∏ j, ind s (F j)) = ∏ l, (if l ∈ R then s l else 1) := by
      intro s
      have e1 : ∀ j, ind s (F j) = ∏ l, (if F j = some l then s l else 1) := by
        intro j
        cases h : F j with
        | none => simp [ind]
        | some l₀ =>
          simp only [ind, Option.some.injEq]
          rw [prod_ite_eq univ l₀ (fun l => s l)]
          simp
      simp only [e1]
      rw [prod_comm]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      rw [pow_zmod2]
      by_cases hl : l ∈ R
      · have : (univ.filter fun j => F j = some l).card ≠ 0 := by
          obtain ⟨j, hj⟩ := (mem_filter.mp hl).2
          exact card_ne_zero.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        simp [this, hl]
      · have : (univ.filter fun j => F j = some l).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro j _ hj
          exact hl (mem_filter.mpr ⟨mem_univ _, j, hj⟩)
        simp [this, hl]
    simp only [hprod]
    rw [sum_prod_indicator]
    congr 1
    apply propext
    constructor
    · intro h l
      have : l ∈ R := by rw [h]; exact mem_univ l
      exact (mem_filter.mp this).2
    · intro h
      exact eq_univ_of_forall fun l => mem_filter.mpr ⟨mem_univ _, h l⟩
  simp only [hind, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  -- reindex by permutations
  symm
  refine Finset.sum_bij' (fun σ _ => fun j => some (σ j))
    (fun F hF => (option_surj_perm k F (mem_filter.mp hF).2).choose) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, fun l => ⟨σ.symm l, by simp⟩⟩
  · intro F hF
    exact mem_univ _
  · intro σ hσ
    have hs := (option_surj_perm k (fun j => some (σ j))
      (mem_filter.mp (show (fun j => some (σ j)) ∈ univ.filter
        (fun F : Fin k → Option (Fin k) => ∀ l, ∃ j, F j = some l) from
        mem_filter.mpr ⟨mem_univ _, fun l => ⟨σ.symm l, by simp⟩⟩)).2).choose_spec
    ext j
    exact congrArg Fin.val (Option.some_injective _ (hs j)).symm
  · intro F hF
    have hs := (option_surj_perm k F (mem_filter.mp hF).2).choose_spec
    funext j
    exact (hs j).symm
  · intro σ _
    refine Finset.prod_congr rfl fun j _ => ?_
    rfl

omit [Fintype G] in
/-- **The `k`-fold derivative of a product of `k` affine maps** is the
permanent of the linear parts: `∑_σ ∏_j ℓ_j (h (σ j))`, for every base point. -/
theorem dk_prod_affine (k : ℕ) (α : Fin k → ZMod 2) (ℓ : Fin k → G →+ ZMod 2)
    (h : Fin k → G) (c : G) :
    dk k (fun z => ∏ j, (α j + ℓ j z)) h c = ∑ σ : Equiv.Perm (Fin k), ∏ j, ℓ j (h (σ j)) := by
  unfold dk
  have e : ∀ s : Fin k → ZMod 2, (∏ j, (α j + ℓ j (c + ∑ l, s l • h l))) =
      ∏ j, ((α j + ℓ j c) + ∑ l, s l * ℓ j (h l)) := by
    intro s
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_add, map_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases zmod2_cases (s l) with h0 | h1
    · rw [h0, zero_smul, map_zero, zero_mul]
    · rw [h1, one_smul, one_mul]
  simp only [e]
  exact perm_identity k (fun j => α j + ℓ j c) fun j l => ℓ j (h l)

end

end Thm6S

end SelectiveLookup
