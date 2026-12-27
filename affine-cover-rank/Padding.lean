import Spectrum
import FlatGeometry

/-!
# Proposition 2 (padding), parts (a)–(d)

The padded cube `G × 𝔽₂^b` is `Cube (n + b)`, with `fst`/`snd` the two coordinate blocks.
For a sign `f` on `Cube n`:

* `padLabel b f (z, w) = -1` if `w = 0` and `f z = -1`, and `1` otherwise (`f' = 1 - 2·1_D`);
* `padSet b S = S × 𝔽₂^b`, `padSpace b U = U × 𝔽₂^b`, `padShift b a = (a, 0)`.

Results: `pad_pieces`, `pad_codim`, `pad_floor` (a); `pad_rank` (b); `sp_padInd`, `sp_padLabel`
(c); `pad_density`, `small_density_entropy`, `pad_entropy` (d).
-/

namespace AffineCoverRank.Padding

open Finset Matrix Flats Real

noncomputable section

variable {n b : ℕ}

/-! ## The product structure of `Cube (n + b)` -/

def fst (z : Cube (n + b)) : Cube n := fun i => z (Fin.castAdd b i)
def snd (z : Cube (n + b)) : Cube b := fun j => z (Fin.natAdd n j)
def join (x : Cube n) (c : Cube b) : Cube (n + b) := Fin.append x c

@[simp] lemma fst_join (x : Cube n) (c : Cube b) : fst (join x c) = x := by
  funext i; simp [fst, join]

@[simp] lemma snd_join (x : Cube n) (c : Cube b) : snd (join x c) = c := by
  funext i; simp [snd, join]

@[simp] lemma join_fst_snd (z : Cube (n + b)) : join (fst z) (snd z) = z := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [fst, snd, join]

@[simp] lemma fst_add (z z' : Cube (n + b)) : fst (z + z') = fst z + fst z' := rfl
@[simp] lemma snd_add (z z' : Cube (n + b)) : snd (z + z') = snd z + snd z' := rfl

/-- `Cube n × Cube b ≃ Cube (n + b)`. -/
def joinEquiv : Cube n × Cube b ≃ Cube (n + b) where
  toFun p := join p.1 p.2
  invFun z := (fst z, snd z)
  left_inv p := by simp
  right_inv z := by simp

lemma sum_join {M : Type*} [AddCommMonoid M] (F : Cube (n + b) → M) :
    ∑ z, F z = ∑ x, ∑ c, F (join x c) := by
  rw [← Fintype.sum_equiv joinEquiv (fun p => F (join p.1 p.2)) F (fun p => rfl),
    Fintype.sum_prod_type]

lemma dot_join (w z : Cube (n + b)) :
    dot w z = dot (fst w) (fst z) + dot (snd w) (snd z) := by
  simp [dot, Fin.sum_univ_add, fst, snd]

lemma chi_join (w z : Cube (n + b)) :
    chi w z = chi (fst w) (fst z) * chi (snd w) (snd z) := by
  simp [chi, dot_join, sgn_add]

/-- The first projection as a linear map. -/
def fstL : Cube (n + b) →ₗ[ZMod 2] Cube n where
  toFun := fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma fstL_apply (z : Cube (n + b)) : fstL z = fst z := rfl

/-! ## The padded instance -/

/-- `f' = 1 - 2·1_D` with `D = {(z, 0) : f z = -1}`. -/
def padLabel (b : ℕ) (f : Cube n → ℝ) (z : Cube (n + b)) : ℝ :=
  if snd z = 0 ∧ f (fst z) = -1 then -1 else 1

/-- `S × 𝔽₂^b`. -/
def padSet (b : ℕ) (S : Finset (Cube n)) : Finset (Cube (n + b)) :=
  univ.filter fun z => fst z ∈ S

/-- `U × 𝔽₂^b`. -/
def padSpace (b : ℕ) (U : Space n) : Space (n + b) := U.comap fstL

/-- `(a, 0)`. -/
def padShift (b : ℕ) (a : Cube n) : Cube (n + b) := join a 0

/-- The set where a label equals `-1`. -/
def minus {d : ℕ} (f : Cube d → ℝ) : Finset (Cube d) := univ.filter fun x => f x = -1

/-- The indicator of the set `D = {(z, 0) : f z = -1}`. -/
def padInd (b : ℕ) (f : Cube n → ℝ) (z : Cube (n + b)) : ℝ :=
  if snd z = 0 ∧ f (fst z) = -1 then 1 else 0

/-- The indicator of `{f = -1}`. -/
def minusInd {d : ℕ} (f : Cube d → ℝ) (x : Cube d) : ℝ := if f x = -1 then 1 else 0

lemma padLabel_sign (b : ℕ) (f : Cube n → ℝ) (z : Cube (n + b)) :
    padLabel b f z = 1 ∨ padLabel b f z = -1 := by
  unfold padLabel; split <;> simp

lemma card_padSet (b : ℕ) (S : Finset (Cube n)) : (padSet b S).card = S.card * 2 ^ b := by
  rw [padSet, card_filter, sum_join]
  simp only [fst_join, sum_const, card_univ, smul_eq_mul]
  rw [← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter, mul_comm]
  simp [ZMod.card]

/-! ## (a) pieces, codimensions, floor -/

/-- **Proposition 2(a), pieces.** `X' = ⋃ᵢ (Cᵢ × 𝔽₂^b)` with the same number of pieces. -/
theorem pad_pieces {s : ℕ} (b : ℕ) (X : Finset (Cube n)) (D : Fin s → Space n)
    (a : Fin s → Cube n) (pieces : ∀ x, x ∈ X ↔ ∃ i, x + a i ∈ D i) :
    ∀ z, z ∈ padSet b X ↔ ∃ i, z + padShift b (a i) ∈ padSpace b (D i) := by
  intro z
  simp [padSet, padSpace, padShift, pieces]

lemma dim_padSpace (b : ℕ) (U : Space n) : dim (padSpace b U) = dim U + b := by
  let φ : padSpace b U →ₗ[ZMod 2] U × Cube b :=
    { toFun := fun z => (⟨fst z.1, z.2⟩, snd z.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective φ := by
    constructor
    · intro z z' h
      have h1 : fst z.1 = fst z'.1 := congrArg (fun p => (p.1 : Cube n)) h
      have h2 : snd z.1 = snd z'.1 := congrArg Prod.snd h
      apply Subtype.ext
      rw [← join_fst_snd z.1, ← join_fst_snd z'.1, h1, h2]
    · rintro ⟨u, c⟩
      refine ⟨⟨join u.1 c, ?_⟩, ?_⟩
      · change fst (join u.1 c) ∈ U
        rw [fst_join]; exact u.2
      · apply Prod.ext
        · apply Subtype.ext
          change fst (join u.1 c) = u.1
          rw [fst_join]
        · change snd (join u.1 c) = c
          rw [snd_join]
  have e := (LinearEquiv.ofBijective φ bij).finrank_eq
  rw [Module.finrank_prod] at e
  simpa [dim] using e

/-- **Proposition 2(a), codimensions.** The pieces of `X'` have the same codimensions. -/
theorem pad_codim (b : ℕ) (U : Space n) : dim (perp (padSpace b U)) = dim (perp U) := by
  have h1 := dim_perp (padSpace b U)
  have h2 := dim_perp U
  rw [dim_padSpace] at h1
  omega

/-- The same in the form `n + b - dim D' = n - dim D`. -/
theorem pad_codim' (b : ℕ) (U : Space n) : n + b - dim (padSpace b U) = n - dim U := by
  rw [dim_padSpace]; omega

/-- **Proposition 2(a), floor.** `X', Y'` satisfy the representation floor with the same `δ`. -/
theorem pad_floor (b : ℕ) (X Y : Finset (Cube n)) {δ : ℝ}
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    ∀ z, δ * 2 ^ (n + b) ≤
      (((padSet b X).filter fun x => x + z ∈ padSet b Y).card : ℝ) := by
  intro z
  have e : ((padSet b X).filter fun x => x + z ∈ padSet b Y) =
      padSet b (X.filter fun x => x + fst z ∈ Y) := by
    ext x; simp [padSet]
  rw [e, card_padSet, Nat.cast_mul, pow_add, ← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (floor (fst z)) (by positivity)

/-! ## (b) the rank -/

lemma rank_sum_le {ι m k : Type*} [Fintype m] [Fintype k] (I : Finset ι)
    (A : ι → Matrix m k ℝ) : (∑ i ∈ I, A i).rank ≤ ∑ i ∈ I, (A i).rank := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

/-- **Proposition 2(b).** `r' ≤ (r + 1) 2^b`. -/
theorem pad_rank (b : ℕ) (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (X Y : Finset (Cube n)) :
    (tbl (padLabel b f) (padSet b X) (padSet b Y)).rank ≤ ((tbl f X Y).rank + 1) * 2 ^ b := by
  classical
  let X' := padSet b X
  let Y' := padSet b Y
  let ρ : X' → X := fun z => ⟨fst z.1, by simpa [X', padSet] using z.2⟩
  let κ : Y' → Y := fun z => ⟨fst z.1, by simpa [Y', padSet] using z.2⟩
  let P : Matrix X' (Cube b) ℝ := Matrix.of fun z c => if snd z.1 = c then 0 else 1
  let Q : Matrix (Cube b) Y' ℝ := Matrix.of fun c z => if snd z.1 = c then 1 else 0
  let B : Cube b → Matrix X' Y' ℝ := fun c => Matrix.of fun z z' =>
    (if snd z.1 = c then (1 : ℝ) else 0) * f (fst z.1 + fst z'.1) *
      (if snd z'.1 = c then (1 : ℝ) else 0)
  have factor (c : Cube b) : B c =
      Matrix.diagonal (fun z : X' => if snd z.1 = c then (1 : ℝ) else 0) *
        (tbl f X Y).submatrix ρ κ *
        Matrix.diagonal (fun z : Y' => if snd z.1 = c then (1 : ℝ) else 0) := by
    ext z z'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have split : tbl (padLabel b f) X' Y' = P * Q + ∑ c, B c := by
    ext z z'
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [B, Matrix.mul_apply, P, Q, Matrix.of_apply, tbl]
    have same : ∀ a c : Cube b, a + c = 0 ↔ a = c := fun a c => add_eq_zero_iff_eq' a c
    simp only [padLabel, snd_add, fst_add, same]
    by_cases h : snd z.1 = snd z'.1
    · have z1 : ∑ c, (if snd z.1 = c then (0 : ℝ) else 1) * (if snd z'.1 = c then 1 else 0) = 0 := by
        simp [h]
      have z2 : ∑ c, (if snd z.1 = c then (1 : ℝ) else 0) * f (fst z.1 + fst z'.1) *
          (if snd z'.1 = c then 1 else 0) = f (fst z.1 + fst z'.1) := by
        simp [h]
      rw [z1, z2, zero_add]
      rcases sign (fst z.1 + fst z'.1) with e | e
      · simp only [e, h, true_and]; norm_num
      · simp [e, h]
    · have z1 : ∑ c, (if snd z.1 = c then (0 : ℝ) else 1) * (if snd z'.1 = c then 1 else 0) = 1 := by
        simp [h]
      have z2 : ∑ c, (if snd z.1 = c then (1 : ℝ) else 0) * f (fst z.1 + fst z'.1) *
          (if snd z'.1 = c then 1 else 0) = 0 := by
        simp [h]
      rw [z1, z2, add_zero]
      simp [h]
  have rA : (P * Q).rank ≤ 2 ^ b := by
    refine (rank_mul_le_left P Q).trans ((rank_le_card_width P).trans_eq ?_)
    simp [ZMod.card]
  have rB (c : Cube b) : (B c).rank ≤ (tbl f X Y).rank := by
    rw [factor]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))
  change (tbl (padLabel b f) X' Y').rank ≤ _
  rw [split]
  calc
    _ ≤ (P * Q).rank + (∑ c, B c).rank := rank_add_le' _ _
    _ ≤ 2 ^ b + ∑ _c : Cube b, (tbl f X Y).rank :=
      Nat.add_le_add rA ((rank_sum_le _ _).trans (sum_le_sum fun c _ => rB c))
    _ = _ := by simp [ZMod.card]; ring

/-! ## (c) sparsity -/

lemma chi_zero_right {d : ℕ} (u : Cube d) : chi u 0 = 1 := by
  rw [chi_comm]; exact chi_zero_left u

lemma walsh_padInd (b : ℕ) (g : Cube n → ℝ) (w : Cube (n + b)) :
    walsh (fun z : Cube (n + b) => if snd z = 0 then g (fst z) else 0) w = walsh g (fst w) := by
  unfold walsh
  rw [sum_join]
  refine sum_congr rfl fun x _ => ?_
  simp only [snd_join, fst_join, chi_join, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ (0 : Cube b)]
  simp [chi_zero_right]

/-- Padding a function by the indicator of `w = 0` multiplies its sparsity by `2^b`. -/
theorem sp_pad (b : ℕ) (g : Cube n → ℝ) :
    sp (fun z : Cube (n + b) => if snd z = 0 then g (fst z) else 0) = 2 ^ b * sp g := by
  have e : wsupp (fun z : Cube (n + b) => if snd z = 0 then g (fst z) else 0) =
      padSet b (wsupp g) := by
    ext w; simp [wsupp, padSet, walsh_padInd]
  rw [sp, e, card_padSet, mul_comm, sp]

lemma padInd_eq (b : ℕ) (f : Cube n → ℝ) :
    padInd b f = fun z : Cube (n + b) => if snd z = 0 then minusInd f (fst z) else 0 := by
  funext z
  by_cases h : snd z = 0 <;> simp [padInd, minusInd, h]

/-- **Proposition 2(c), first part.** `sp(1_D) = 2^b sp(1_{f = -1})`. -/
theorem sp_padInd (b : ℕ) (f : Cube n → ℝ) : sp (padInd b f) = 2 ^ b * sp (minusInd f) := by
  rw [padInd_eq, sp_pad]

/-- An affine change `α + β g` only changes the coefficient at `0`. -/
lemma walsh_affine {d : ℕ} (g : Cube d → ℝ) (α β : ℝ) {u : Cube d} (hu : u ≠ 0) :
    walsh (fun x => α + β * g x) u = β * walsh g u := by
  unfold walsh
  simp only [add_mul, sum_add_distrib, ← mul_sum, sum_chi, hu, ite_false, mul_zero, zero_add,
    mul_assoc]

lemma sp_near {d : ℕ} (g h : Cube d → ℝ)
    (imp : ∀ u, u ≠ 0 → walsh g u ≠ 0 → walsh h u ≠ 0) : sp g ≤ sp h + 1 := by
  classical
  have sub : wsupp g ⊆ insert 0 (wsupp h) := by
    intro u hu
    by_cases h0 : u = 0
    · simp [h0]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, imp u h0 (mem_filter.mp hu).2⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

lemma minusInd_eq {d : ℕ} (f : Cube d → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) :
    minusInd f = fun x => 1 / 2 + (-1 / 2) * f x := by
  funext x
  rcases sign x with e | e <;> simp [minusInd, e] <;> norm_num

lemma padLabel_eq (b : ℕ) (f : Cube n → ℝ) :
    padLabel b f = fun z => 1 + (-2) * padInd b f z := by
  funext z
  unfold padLabel padInd
  split <;> norm_num

lemma sp_minusInd {d : ℕ} (f : Cube d → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) :
    sp (minusInd f) ≤ sp f + 1 ∧ sp f ≤ sp (minusInd f) + 1 := by
  constructor
  · apply sp_near
    intro u hu
    rw [minusInd_eq f sign, walsh_affine f _ _ hu]
    intro h e; exact h (by rw [e, mul_zero])
  · apply sp_near
    intro u hu
    rw [minusInd_eq f sign, walsh_affine f _ _ hu]
    intro h; exact mul_ne_zero (by norm_num) h

lemma sp_padLabel_near (b : ℕ) (f : Cube n → ℝ) :
    sp (padLabel b f) ≤ sp (padInd b f) + 1 ∧ sp (padInd b f) ≤ sp (padLabel b f) + 1 := by
  constructor
  · apply sp_near
    intro u hu
    rw [padLabel_eq, walsh_affine _ _ _ hu]
    intro h e; exact h (by rw [e, mul_zero])
  · apply sp_near
    intro u hu
    rw [padLabel_eq, walsh_affine _ _ _ hu]
    intro h; exact mul_ne_zero (by norm_num) h

/-- **Proposition 2(c).** `(k - 1) 2^b - 1 ≤ k' ≤ (k + 1) 2^b + 1`. -/
theorem sp_padLabel (b : ℕ) (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) :
    ((sp f : ℝ) - 1) * 2 ^ b - 1 ≤ sp (padLabel b f) ∧
      (sp (padLabel b f) : ℝ) ≤ ((sp f : ℝ) + 1) * 2 ^ b + 1 := by
  obtain ⟨h1, h2⟩ := sp_minusInd f sign
  obtain ⟨h3, h4⟩ := sp_padLabel_near b f
  rw [sp_padInd] at h3 h4
  have h1' : (sp (minusInd f) : ℝ) ≤ sp f + 1 := by exact_mod_cast h1
  have h2' : (sp f : ℝ) ≤ sp (minusInd f) + 1 := by exact_mod_cast h2
  have h3' : (sp (padLabel b f) : ℝ) ≤ 2 ^ b * sp (minusInd f) + 1 := by exact_mod_cast h3
  have h4' : (2 : ℝ) ^ b * sp (minusInd f) ≤ sp (padLabel b f) + 1 := by exact_mod_cast h4
  have p : (0 : ℝ) < 2 ^ b := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2' p.le]
  · nlinarith [mul_le_mul_of_nonneg_left h1' p.le]

/-! ## (d) density and entropy -/

lemma minus_padLabel (b : ℕ) (f : Cube n → ℝ) :
    minus (padLabel b f) = univ.filter fun z : Cube (n + b) => snd z = 0 ∧ f (fst z) = -1 := by
  ext z
  rw [minus, mem_filter, mem_filter]
  by_cases h : snd z = 0 ∧ f (fst z) = -1
  · simp [padLabel, h]
  · simp only [padLabel, h, ite_false, mem_univ, true_and, iff_false]
    norm_num

lemma card_minus_padLabel (b : ℕ) (f : Cube n → ℝ) :
    (minus (padLabel b f)).card = (minus f).card := by
  rw [minus_padLabel, card_filter, sum_join, minus, card_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [snd_join, fst_join]
  by_cases h : f x = -1 <;> simp [h]

/-- **Proposition 2(d), density.** `D = {f' = -1}` has density
`μ = |{f = -1}| / (2^b N) ≤ 2^{-b}`. -/
theorem pad_density (b : ℕ) (f : Cube n → ℝ) :
    ((minus (padLabel b f)).card : ℝ) / 2 ^ (n + b) = ((minus f).card : ℝ) / (2 ^ b * 2 ^ n) ∧
      ((minus (padLabel b f)).card : ℝ) / 2 ^ (n + b) ≤ 1 / 2 ^ b := by
  rw [card_minus_padLabel, pow_add, mul_comm ((2 : ℝ) ^ n)]
  refine ⟨rfl, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← card_cube]
  exact Nat.cast_le.mpr (card_le_univ _)

end

end AffineCoverRank.Padding
