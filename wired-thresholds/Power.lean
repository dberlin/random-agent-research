import Basic

/-!
# Agreement of six copies

Once a set of active bits meets every remaining table in at most `r`
positions, powering by six reduces `r` directly. All six copies of a
factor supported on agreeing positions cancel. A fifth-root slope is
unchanged by this powering. This avoids any change of fields.
-/

namespace WiredThresholds
open Finset
open scoped BigOperators
noncomputable section

lemma mean_product {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V]
    [Semifield K] [CharZero K] (f : I → V → K) :
    (𝔼 x : I → V, ∏ i, f i (x i)) = ∏ i, 𝔼 v, f i v := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

lemma mean_filter_power {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    [Nonempty V] [DecidableEq V] (S : Finset I) (v : V) (δ : ℝ) :
    (𝔼 x : I → V, (1 - δ) ^ (S.filter (fun i => x i = v)).card) =
      (1 - δ / Fintype.card V) ^ S.card := by
  let f (i : I) (a : V) := if i ∈ S then if a = v then 1 - δ else 1 else 1
  have hf (i : I) : (𝔼 a, f i a) = if i ∈ S then 1 - δ / Fintype.card V else 1 := by
    by_cases hi : i ∈ S
    · have eq (a : V) : f i a = 1 - if a = v then δ else 0 := by simp [f, hi, sub_ite]
      simp_rw [eq]
      rw [expect_sub_distrib, Fintype.expect_one, Fintype.expect_eq_sum_div_card]
      simp [hi]
    · simp [f, hi]
  have eq (x : I → V) : (1 - δ) ^ (S.filter (fun i => x i = v)).card = ∏ i, f i (x i) := by
    rw [← prod_const, prod_filter]
    simp [f]
  simp_rw [eq, mean_product f, hf]
  rw [← prod_filter]
  simp

variable {Y : Type} [Fintype Y] [DecidableEq Y]

abbrev Bits (Y : Type) := Y → ZMod 2

/-- A local dependence certificate counts active coordinates only. -/
def LocalOn (S : Finset Y) (r : ℕ) (f : Bits Y → ℂ) : Prop :=
  ∃ D : Finset Y, (D ∩ S).card ≤ r ∧ ∀ x y, (∀ i ∈ D, x i = y i) → f x = f y

private def restrictShift (S : Finset Y) : Bits Y →+ Bits Y :=
  AddMonoidHom.mk' (fun u i => if i ∈ S then u i else 0) (by
    intro u v
    funext i
    by_cases hi : i ∈ S <;> simp [hi])

private abbrev Copies := Fin 6 → ZMod 2

private lemma six_copies (f : Bits Y → ℂ) :
    (𝔼 x, f x) ^ 6 = 𝔼 h : Y → Copies,
      𝔼 u : Bits Y, ∏ j : Fin 6, f (u + fun i => h i j) := by
  rw [expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := Bits Y) ((𝔼 x, f x) ^ 6)]
  refine expect_congr rfl fun u _ => ?_
  have he : (𝔼 x, f (u + x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addLeft u) _ f fun _ => rfl
  have h := mean_product (fun (_ : Fin 6) (x : Bits Y) => f (u + x))
  simp only [he, prod_const, card_univ, Fintype.card_fin] at h
  rw [← h]
  exact Fintype.expect_equiv (Equiv.piComm (fun (_ : Fin 6) (_ : Y) => ZMod 2)) _ _ fun _ => rfl

private def shifted (S : Finset Y) (x : Bits Y) (h : Y → Copies) (u : Bits Y) (j : Fin 6) :=
  x + restrictShift S (u + fun i => h i j)

private def powered (S : Finset Y) (x : Bits Y) (h : Y → Copies) (F : Bits Y → ℂ) (u : Bits Y) :=
  ∏ j, F (shifted S x h u j)

omit [Fintype Y] in
private lemma lower_locality (S : Finset Y) (x : Bits Y) (h : Y → Copies) (F : Bits Y → ℂ)
    (hF : ∀ u, F u ^ 6 = 1) {r : ℕ} (hlocal : LocalOn S (r + 1) F) :
    LocalOn (S.filter (fun i => h i = 0)) r (powered S x h F) := by
  obtain ⟨D, hd, he⟩ := hlocal
  by_cases hall : ∀ i ∈ D ∩ S, h i = 0
  · have zero (u : Bits Y) : powered S x h F u = 1 := by
      have eq (j : Fin 6) : F (shifted S x h u j) = F (x + restrictShift S u) := by
        apply he
        intro i hi
        by_cases hs : i ∈ S
        · simp [shifted, restrictShift, hs, hall i (mem_inter.mpr ⟨hi,hs⟩)]
        · simp [shifted, restrictShift, hs]
      simp [powered, eq, hF]
    exact ⟨∅, by simp, fun u v _ => by rw [zero, zero]⟩
  push Not at hall
  obtain ⟨i, hi, hne⟩ := hall
  refine ⟨D, ?_, fun u v hu => prod_congr rfl fun j _ => he _ _ ?_⟩
  · have hss : D ∩ S.filter (fun i => h i = 0) ⊂ D ∩ S := by
      refine (ssubset_iff_of_subset (inter_subset_inter (Subset.refl _) (filter_subset _ _))).mpr ?_
      exact ⟨i, hi, by simp [hne]⟩
    exact Nat.le_of_lt_succ ((card_lt_card hss).trans_le hd)
  · intro i hi
    simp [shifted, restrictShift, hu i hi]

private def nextSlope (S : Finset Y) (x : Bits Y) (h : Y → Copies)
    (η : Y → ZMod 2 → ℂ) (i : Y) (z : ZMod 2) :=
  ∏ j, η i (x i + if i ∈ S then z + h i j else 0)

private lemma copies_bound {T : Type} [Fintype T]
    (S : Finset Y) (x : Bits Y) (η : Y → ZMod 2 → ℂ) (F : T → Bits Y → ℂ) (δ : ℝ)
    (hyp : ∀ h : Y → Copies,
      ‖𝔼 u, (∏ i, nextSlope S x h η i (u i)) * (∏ t, powered S x h (F t) u)‖ ≤
        (1 - δ) ^ (S.filter (fun i => h i = 0)).card) :
    ‖𝔼 u : Bits Y, (∏ i, η i ((x + restrictShift S u) i)) *
      (∏ t, F t (x + restrictShift S u))‖ ^ 6 ≤ (1 - δ / 64) ^ S.card := by
  rw [← norm_pow, six_copies]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have eq := mean_filter_power S (0 : Copies) δ
  rw [show Fintype.card Copies = 64 by simp [Copies, ZMod.card], Nat.cast_ofNat] at eq
  rw [← eq]
  refine expect_le_expect fun h _ => ?_
  refine le_trans (le_of_eq ?_) (hyp h)
  apply congrArg norm
  refine expect_congr rfl fun u _ => ?_
  rw [prod_mul_distrib, prod_comm, prod_comm (s := univ) (t := (univ : Finset T))]
  rfl

lemma sixth_unit {z : ℂ} (hz : z ^ 6 = 1) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ (0:ℕ))).mp
  rw [← norm_pow, hz, norm_one, one_pow]

private lemma base_locality {T : Type} [Fintype T] (S : Finset Y) (x : Bits Y)
    (η : Y → ZMod 2 → ℂ) (F : T → Bits Y → ℂ) (δ : ℝ)
    (hη : ∀ i z, ‖η i z‖ = 1) (hgap : ∀ i ∈ S, ‖𝔼 z, η i z‖ ≤ 1 - δ)
    (hF : ∀ t u, F t u ^ 6 = 1) (hl : ∀ t, LocalOn S 0 (F t)) :
    ‖𝔼 u : Bits Y, (∏ i, η i ((x + restrictShift S u) i)) *
      (∏ t, F t (x + restrictShift S u))‖ ≤ (1 - δ) ^ S.card := by
  have constant (t : T) (u : Bits Y) : F t (x + restrictShift S u) = F t x := by
    obtain ⟨D, hd, he⟩ := hl t
    apply he
    intro i hi
    have hs : i ∉ S := fun his => by
      have := card_pos.mpr (show (D ∩ S).Nonempty from ⟨i, mem_inter.mpr ⟨hi, his⟩⟩)
      omega
    simp [restrictShift, hs]
  simp_rw [constant]
  rw [← expect_mul, norm_mul, norm_prod]
  simp only [fun t => sixth_unit (hF t x), prod_const_one, mul_one]
  let g (i : Y) (z : ZMod 2) := η i (x i + if i ∈ S then z else 0)
  change ‖𝔼 u : Bits Y, ∏ i, g i (u i)‖ ≤ _
  rw [mean_product g, norm_prod]
  have he (i : Y) : ‖𝔼 z, g i z‖ ≤ if i ∈ S then 1 - δ else 1 := by
    by_cases hi : i ∈ S
    · have hh : (𝔼 z, g i z) = 𝔼 z, η i z :=
        Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ fun z => by simp [g, hi]
      rw [hh, ite_eq_left hi]; exact hgap i hi
    · simp [g, hi, hη]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he i)) ?_
  rw [← prod_filter]; simp

/-- Uniform decay on a set meeting every table in at most `r` bits. -/
theorem sixth_power_decay {T : Type} [Fintype T] (r : ℕ) (S : Finset Y)
    (η : Y → ZMod 2 → ℂ) (F : T → Bits Y → ℂ) (δ : ℝ) (hd' : δ ≤ 1)
    (hη : ∀ i z, ‖η i z‖ = 1) (hpow : ∀ i z, η i z ^ 6 = η i z)
    (hgap : ∀ i ∈ S, ‖𝔼 z, η i z‖ ≤ 1 - δ)
    (hF : ∀ t u, F t u ^ 6 = 1) (hl : ∀ t, LocalOn S r (F t)) :
    ‖𝔼 u : Bits Y, (∏ i, η i (u i)) * (∏ t, F t u)‖ ≤ (1 - δ / 384 ^ r) ^ S.card := by
  induction r generalizing S η F with
  | zero =>
    rw [pow_zero, div_one, ← mean_translate (restrictShift S)]
    exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty
      fun x _ => base_locality S x η F δ hη hgap hF hl)
  | succ r ih =>
    rw [← mean_translate (restrictShift S)]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => ?_)
    have hδ (n : ℕ) : δ / 384 ^ n ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact hd'.trans (one_le_pow₀ (by norm_num))
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (sub_nonneg.mpr (hδ _)) _)
      (by decide : 6 ≠ (0:ℕ))).mp
    refine le_trans (copies_bound S x η F (δ / 384 ^ r) ?_) ?_
    swap
    · rw [← pow_mul, mul_comm S.card, pow_mul]
      apply pow_le_pow_left₀ (by linarith [hδ r] : 0 ≤ 1 - δ / 384 ^ r / 64)
      have h := one_add_mul_le_pow (show -2 ≤ -(δ / 384 ^ (r+1)) by linarith [hδ (r+1)]) 6
      rw [pow_succ (384 : ℝ) r, ← div_div] at h ⊢
      norm_num at h
      simp only [sub_eq_add_neg]
      linarith
    · intro h
      apply ih
      · intro i z
        simp [nextSlope, norm_prod, hη]
      · intro i z
        simp [nextSlope, ← prod_pow, hpow]
      · intro i hi
        obtain ⟨his, hzero⟩ := mem_filter.mp hi
        have eq : (𝔼 z, nextSlope S x h η i z) = 𝔼 z, η i z := by
          apply Fintype.expect_equiv (Equiv.addLeft (x i))
          intro z
          simp [nextSlope, his, hzero, hpow]
        rw [eq]; exact hgap i his
      · intro t u
        simp [powered, ← prod_pow, hF]
      · exact fun t => lower_locality S x h _ (hF t) (hl t)

end
end WiredThresholds
