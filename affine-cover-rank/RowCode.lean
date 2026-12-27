import TwoShift

/-! # Encoding rows (second bound of Theorem 12)

For a sign `f`, arbitrary `X, Y` with representation floor `δ`, `r` the rank of the
restricted table, `A = r/δ²` and `j = ⌈ln(16A)/δ⌉`, the span of the Walsh support has
dimension `m ≤ 1 + j (r+1)`.

* `shifts`: `j` shifts leave at most `(1-δ)^j 4^n` pairs `(x,y)` uncovered (greedy averaging).
* `column_basis`: at most `rank` columns determine every row of a real matrix.
* `encoding_rows`: the bound.
-/

namespace AffineCoverRank.RowCode
open Finset Matrix Flats TwoShift
noncomputable section
open Classical
variable {n : ℕ}

/-- The shifts `a` moving the pair `(x,y)` into `X × Y`. -/
def cover (X Y : Finset (Cube n)) (p : Cube n × Cube n) : Finset (Cube n) :=
  univ.filter fun a => p.1 + a ∈ X ∧ p.2 + a ∈ Y

lemma cover_card (X Y : Finset (Cube n)) (p : Cube n × Cube n) :
    (cover X Y p).card = (X.filter fun x => x + (p.1 + p.2) ∈ Y).card := by
  refine card_nbij' (fun a => p.1 + a) (fun x => p.1 + x) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨h1, ?_⟩
    have e : p.1 + a + (p.1 + p.2) = p.2 + a := by
      rw [add_add_add_comm, add_self_cube, zero_add, add_comm]
    rwa [e]
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rwa [← add_assoc, add_self_cube, zero_add]
    · have e : p.2 + (p.1 + x) = x + (p.1 + p.2) := by ac_rfl
      rwa [e]
  · intro a _; simp only [← add_assoc, add_self_cube, zero_add]
  · intro a _; simp only [← add_assoc, add_self_cube, zero_add]

/-- The pairs covered by no shift of `S`. -/
def unc (X Y : Finset (Cube n)) (S : Finset (Cube n)) : Finset (Cube n × Cube n) :=
  univ.filter fun p => ∀ a ∈ S, a ∉ cover X Y p

/-- **Sampling shifts.** Some `j` shifts leave at most a `(1-δ)^j` fraction of all pairs
uncovered. -/
theorem shifts (X Y : Finset (Cube n)) {δ : ℝ} (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) (j : ℕ) :
    ∃ S : Finset (Cube n), S.card ≤ j ∧
      ((unc X Y S).card : ℝ) ≤ (1 - δ) ^ j * (2 ^ n) ^ 2 := by
  induction j with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    have h : ((unc X Y ∅).card : ℝ) ≤ (Fintype.card (Cube n × Cube n) : ℝ) :=
      Nat.cast_le.mpr (card_le_univ _)
    rw [Fintype.card_prod, Nat.cast_mul, card_cube] at h
    rw [pow_zero, one_mul, sq]; exact h
  | succ j ih =>
    obtain ⟨S, hS, hU⟩ := ih
    set U := unc X Y S
    have total : ∑ a : Cube n, ((U.filter fun p => a ∈ cover X Y p).card : ℝ) =
        ∑ p ∈ U, ((cover X Y p).card : ℝ) := by
      have e1 (a : Cube n) : ((U.filter fun p => a ∈ cover X Y p).card : ℝ) =
          ∑ p ∈ U, if a ∈ cover X Y p then (1 : ℝ) else 0 := by rw [sum_boole]
      simp_rw [e1]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_boole]
      have : (univ.filter fun a => a ∈ cover X Y p) = cover X Y p := by ext a; simp
      rw [this]
    have lower : (U.card : ℝ) * (δ * 2 ^ n) ≤ ∑ p ∈ U, ((cover X Y p).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p _ => by rw [cover_card]; exact floor _
    obtain ⟨a, ha⟩ : ∃ a, δ * U.card ≤ ((U.filter fun p => a ∈ cover X Y p).card : ℝ) := by
      by_contra! bad
      have lt : ∑ a : Cube n, ((U.filter fun p => a ∈ cover X Y p).card : ℝ) <
          ∑ _a : Cube n, δ * U.card :=
        sum_lt_sum_of_nonempty univ_nonempty fun a _ => bad a
      rw [sum_const, card_univ, nsmul_eq_mul, card_cube, total] at lt
      linarith
    refine ⟨insert a S, (card_insert_le _ _).trans (Nat.succ_le_succ hS), ?_⟩
    have sub : unc X Y (insert a S) ⊆ U.filter fun p => ¬ a ∈ cover X Y p := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun b hb => h b (mem_insert_of_mem hb)⟩,
        h a (mem_insert_self _ _)⟩
    have split := card_filter_add_card_filter_not (s := U) (fun p => a ∈ cover X Y p)
    have c1 : ((unc X Y (insert a S)).card : ℝ) ≤
        ((U.filter fun p => ¬ a ∈ cover X Y p).card : ℝ) := by exact_mod_cast card_le_card sub
    have c2 : ((U.filter fun p => a ∈ cover X Y p).card : ℝ) +
        ((U.filter fun p => ¬ a ∈ cover X Y p).card : ℝ) = U.card := by exact_mod_cast split
    calc ((unc X Y (insert a S)).card : ℝ) ≤ (1 - δ) * U.card := by linarith
      _ ≤ (1 - δ) * ((1 - δ) ^ j * (2 ^ n) ^ 2) :=
        mul_le_mul_of_nonneg_left hU (by linarith)
      _ = _ := by ring

/-- **Column basis.** In a real matrix, at most `rank` columns determine every row: two rows
agreeing on them agree everywhere. -/
theorem column_basis {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) :
    ∃ C : Finset k, C.card ≤ M.rank ∧
      ∀ x x' : m, (∀ c ∈ C, M x c = M x' c) → ∀ y, M x y = M x' y := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range M.col)
  have hfin : b.Finite := (Set.finite_range M.col).subset hb
  have : Fintype b := hfin.fintype
  choose idx hidx using fun v : b => hb v.2
  refine ⟨univ.image idx, ?_, ?_⟩
  · calc (univ.image idx).card ≤ (univ : Finset b).card := card_image_le
      _ = b.toFinset.card := by rw [Set.toFinset_card, card_univ]
      _ = Module.finrank ℝ (Submodule.span ℝ b) := (finrank_span_set_eq_card hli).symm
      _ = M.rank := by rw [hspan, ← Matrix.rank_eq_finrank_span_cols]
  · intro x x' agree y
    let φ : (m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj x : (m → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj x'
    have le : Submodule.span ℝ b ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro v hv
      have e := hidx ⟨v, hv⟩
      have a := agree (idx ⟨v, hv⟩) (mem_image_of_mem _ (mem_univ _))
      change v x - v x' = 0
      have ex : v x = M x (idx ⟨v, hv⟩) := (congrFun e x).symm
      have ex' : v x' = M x' (idx ⟨v, hv⟩) := (congrFun e x').symm
      rw [ex, ex', a, sub_self]
    have mem : M.col y ∈ Submodule.span ℝ b := by
      rw [hspan]; exact Submodule.subset_span ⟨y, rfl⟩
    have z : M x y - M x' y = 0 := le mem
    exact sub_eq_zero.mp z

/-- A coset of a subspace has `2^dim` points. -/
lemma coset_card (P : Space n) (x : Cube n) :
    (univ.filter fun x' => x + x' ∈ P).card = 2 ^ dim P := by
  rw [← Fintype.card_subtype]
  let e : {x' // x + x' ∈ P} ≃ P :=
    (Equiv.addLeft x).subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr e]
  exact dim_card P

/-- The code of a row: for each sampled shift, absence, or presence with the signs of the
shifted row on the chosen columns. -/
def code (f : Cube n → ℝ) (X Y S : Finset (Cube n)) (C : Finset Y) (x : Cube n) :
    S → Option (C → Bool) :=
  fun a => if x + a.1 ∈ X then some (fun c => decide (f (x + a.1 + c.1.1) = 1)) else none

private lemma cancel1 (x a z : Cube n) : x + a + (x + z + a) = z := by
  funext i
  have h : ∀ p q r : ZMod 2, p + q + (p + r + q) = r := by decide
  exact h _ _ _

private lemma cancel2 (x x' a z : Cube n) : x' + a + (x + z + a) = z + (x + x') := by
  funext i
  have h : ∀ p p' q r : ZMod 2, p' + q + (p + r + q) = r + (p + p') := by decide
  exact h _ _ _ _

/-- **Encoding rows (Theorem 12, second bound).** For a sign `f` and arbitrary `X, Y` with
floor `δ`, with `r` the rank of the restricted table, `A = r/δ²` and `j = ⌈ln(16A)/δ⌉`, the
span of the Walsh support has dimension at most `1 + j (r+1)`. -/
theorem encoding_rows {f : Cube n → ℝ} {X Y : Finset (Cube n)} {δ : ℝ}
    (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      1 + (⌈Real.log (16 * price f X Y δ) / δ⌉₊ : ℝ) * (((tbl f X Y).rank : ℝ) + 1) := by
  have Npos : (0 : ℝ) < 2 ^ n := by positivity
  have hA := one_le_price sign hδ floor
  set A := price f X Y δ
  have d1 : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ Npos
    rw [one_mul]
    refine (floor 0).trans ?_
    rw [← card_cube]
    exact Nat.cast_le.mpr (card_le_univ _)
  set j := ⌈Real.log (16 * A) / δ⌉₊
  set r := (tbl f X Y).rank
  set W := Submodule.span (ZMod 2) (wsupp f : Set (Cube n))
  obtain ⟨S, hS, hU⟩ := shifts X Y d1 floor j
  have hpow : (1 - δ) ^ j ≤ 1 / (16 * A) := by
    have hj : Real.log (16 * A) ≤ j * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    calc (1 - δ) ^ j ≤ Real.exp (-δ) ^ j :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg δ) j
      _ = Real.exp (j * -δ) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (16 * A)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (16 * A) := by
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  set U := unc X Y S
  let miss : Cube n → ℕ := fun x => (U.filter fun p => p.1 = x).card
  have msum : ∑ x, miss x = U.card :=
    (card_eq_sum_card_fiberwise (fun p _ => mem_univ p.1)).symm
  let G := univ.filter fun x => (miss x : ℝ) * (8 * A) ≤ 2 ^ n
  let B := univ.filter fun x => ¬ ((miss x : ℝ) * (8 * A) ≤ 2 ^ n)
  have hB : (B.card : ℝ) * 2 ^ n ≤ (2 ^ n / 2) * 2 ^ n := by
    calc (B.card : ℝ) * 2 ^ n = ∑ _x ∈ B, (2 : ℝ) ^ n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, (miss x : ℝ) * (8 * A) :=
        sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
      _ ≤ ∑ x, (miss x : ℝ) * (8 * A) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (by linarith))
      _ = (U.card : ℝ) * (8 * A) := by rw [← sum_mul, ← msum]; push_cast; rfl
      _ ≤ (1 / (16 * A) * (2 ^ n) ^ 2) * (8 * A) :=
        mul_le_mul_of_nonneg_right
          (hU.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) (by linarith)
      _ = _ := by field_simp; ring
  have hB' : (B.card : ℝ) ≤ 2 ^ n / 2 := le_of_mul_le_mul_right hB Npos
  have hGB : (G.card : ℝ) + B.card = 2 ^ n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Cube n)))
      (fun x => (miss x : ℝ) * (8 * A) ≤ 2 ^ n)
    have h' : G.card + B.card = Fintype.card (Cube n) := by rw [← card_univ]; exact h
    have h'' : ((G.card + B.card : ℕ) : ℝ) = (Fintype.card (Cube n) : ℝ) := congrArg _ h'
    rw [card_cube, Nat.cast_add] at h''
    exact h''
  have hG : (2 : ℝ) ^ n ≤ 2 * G.card := by linarith
  obtain ⟨C, hC, hrow⟩ := column_basis (tbl f X Y)
  -- matching codes give a period
  have key : ∀ x ∈ G, ∀ x', code f X Y S C x' = code f X Y S C x → x + x' ∈ perp W := by
    intro x hx x' hcode
    have good : (miss x : ℝ) * (8 * A) ≤ 2 ^ n := (mem_filter.mp hx).2
    have period : ∀ z, f z = f (z + (x + x')) := by
      by_contra! changed
      have fl := disagreement_floor sign hδ floor (x + x') changed
      change 1 / (2 * A) ≤ _ at fl
      set Dz := univ.filter fun z => f z ≠ f (z + (x + x'))
      have le : Dz.card ≤ miss x := by
        refine card_le_card_of_injOn (fun z => (x, x + z)) ?_ ?_
        · intro z hz
          have hz' : f z ≠ f (z + (x + x')) := (mem_filter.mp (mem_coe.mp hz)).2
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
          intro a haS hcov
          obtain ⟨hxa, hya⟩ := (mem_filter.mp hcov).2
          change x + a ∈ X at hxa
          change x + z + a ∈ Y at hya
          have e := congrFun hcode ⟨a, haS⟩
          simp only [code, hxa, ↓reduceIte] at e
          by_cases hx'a : x' + a ∈ X
          · simp only [hx'a, ↓reduceIte] at e
            have e' := Option.some.inj e
            have rows := hrow ⟨x + a, hxa⟩ ⟨x' + a, hx'a⟩ (fun c hc => by
              have ec := congrFun e' ⟨c, hc⟩
              have iff := decide_eq_decide.mp ec
              change f (x + a + c.1) = f (x' + a + c.1)
              rcases sign (x + a + c.1) with h | h <;> rcases sign (x' + a + c.1) with h' | h'
              · rw [h, h']
              · exact absurd (iff.mpr h) (by rw [h']; norm_num)
              · exact absurd (iff.mp h') (by rw [h]; norm_num)
              · rw [h, h']) ⟨x + z + a, hya⟩
            change f (x + a + (x + z + a)) = f (x' + a + (x + z + a)) at rows
            rw [cancel1, cancel2] at rows
            exact hz' rows
          · simp only [hx'a, ↓reduceIte] at e
            exact absurd e (by simp)
        · intro z _ z' _ h
          exact add_left_cancel (Prod.ext_iff.mp h).2
      have leR : (Dz.card : ℝ) ≤ miss x := Nat.cast_le.mpr le
      have Apos : 0 < A := by linarith
      rw [div_le_div_iff₀ (by linarith) Npos] at fl
      have nn : (0 : ℝ) ≤ miss x := Nat.cast_nonneg _
      nlinarith [mul_nonneg nn Apos.le, mul_le_mul_of_nonneg_right leR (by linarith : (0:ℝ) ≤ 2 * A)]
    have orth := period_orthogonal (x + x') period
    apply mem_perp.mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu => rw [dot_comm]; exact orth u (mem_coe.mp hu)
    | zero => exact dot_zero _
    | add u v _ _ hu hv => rw [dot_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [dot_comm, dot_smul, dot_comm, hu, mul_zero]
  -- counting
  have fiber : ∀ c ∈ G.image (code f X Y S C),
      (G.filter fun x => code f X Y S C x = c).card ≤ 2 ^ dim (perp W) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    rw [← coset_card (perp W) x]
    refine card_le_card fun x' hx' => mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact key x hx x' (mem_filter.mp hx').2
  have count := card_le_mul_card_image (f := code f X Y S C) G _ fiber
  have codes : (G.image (code f X Y S C)).card ≤ 2 ^ ((r + 1) * j) := by
    calc (G.image (code f X Y S C)).card ≤ Fintype.card (S → Option (C → Bool)) :=
          card_le_univ _
      _ = (2 ^ C.card + 1) ^ S.card := by
        simp [Fintype.card_option]
      _ ≤ (2 ^ (r + 1)) ^ j := by
        have b : 2 ^ C.card + 1 ≤ 2 ^ (r + 1) := by
          have : 2 ^ C.card ≤ 2 ^ r := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hC
          have one : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          rw [pow_succ]; omega
        exact (Nat.pow_le_pow_left b _).trans
          (Nat.pow_le_pow_right Nat.one_le_two_pow hS)
      _ = _ := by rw [← pow_mul]
  have hGn : 2 ^ n ≤ 2 * G.card := by exact_mod_cast hG
  have fin : 2 ^ n ≤ 2 ^ (1 + dim (perp W) + (r + 1) * j) := by
    rw [pow_add, pow_add, pow_one]
    calc 2 ^ n ≤ 2 * G.card := hGn
      _ ≤ 2 * (2 ^ dim (perp W) * (G.image (code f X Y S C)).card) :=
        Nat.mul_le_mul_left _ count
      _ ≤ 2 * (2 ^ dim (perp W) * 2 ^ ((r + 1) * j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ codes)
      _ = _ := by ring
  have exps := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp fin
  have dp := dim_perp W
  have nat : dim W ≤ 1 + j * (r + 1) := by
    rw [mul_comm j]; omega
  have cast : ((dim W : ℕ) : ℝ) ≤ ((1 + j * (r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr nat
  push_cast at cast
  exact cast

end
end AffineCoverRank.RowCode

#print axioms AffineCoverRank.RowCode.shifts
#print axioms AffineCoverRank.RowCode.column_basis
#print axioms AffineCoverRank.RowCode.encoding_rows
