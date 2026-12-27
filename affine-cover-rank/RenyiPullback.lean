import RectangleSpectrum
import FlatGeometry
import Damping

/-!
# Fourier norm of a cancelling sum of affine pullbacks (Theorem 13, norm estimates)

* `V_add_le`, `V_const_mul`, `V_sum_le`, `V_one`, `V_prod_le`, `V_eval_le`: the normalized
  Fourier norm `V` is a submultiplicative seminorm, and a polynomial of a function of norm at
  most one costs at most the coefficient sum.
* `V_pull_le`: `V (F ∘ affine) ≤ V F` for an arbitrary (not necessarily injective) linear map.
* `V_pullback_sq_le`: for `g z = ∑ i, c i * f (A i z + b i)`,
  `V (g ∏ᵢ dᵢ)² ≤ l · rank(tbl f X Y) · 𝔼 g²`, where `dᵢ` are the pulled-back
  representation densities. No floor is needed for this estimate.
-/

namespace AffineCoverRank.Renyi
open Finset Matrix Real
open AffineCoverRank.RectangleSpectrum AffineCoverRank.Damping
noncomputable section

section Seminorm
variable {d : ℕ}

lemma walsh_add (F G : Cube d → ℝ) (u : Cube d) :
    walsh (F + G) u = walsh F u + walsh G u := by
  simp [walsh, add_mul, sum_add_distrib]

lemma walsh_const_mul (c : ℝ) (F : Cube d → ℝ) (u : Cube d) :
    walsh (fun z => c * F z) u = c * walsh F u := by
  simp [walsh, mul_sum, mul_assoc]

lemma walsh_sum {α : Type*} (s : Finset α) (F : α → Cube d → ℝ) (u : Cube d) :
    walsh (fun z => ∑ a ∈ s, F a z) u = ∑ a ∈ s, walsh (F a) u := by
  simp only [walsh, sum_mul]
  exact sum_comm

lemma V_nonneg (F : Cube d → ℝ) : 0 ≤ V F := by unfold V; positivity

lemma V_add_le (F G : Cube d → ℝ) : V (F + G) ≤ V F + V G := by
  unfold V
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun u _ => by rw [walsh_add]; exact abs_add_le _ _) (by positivity)

lemma V_const_mul (c : ℝ) (F : Cube d → ℝ) : V (fun z => c * F z) = |c| * V F := by
  unfold V
  simp_rw [walsh_const_mul, abs_mul]
  rw [← mul_sum, mul_div_assoc]

lemma V_sum_le {α : Type*} (s : Finset α) (F : α → Cube d → ℝ) :
    V (fun z => ∑ a ∈ s, F a z) ≤ ∑ a ∈ s, V (F a) := by
  unfold V
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_comm]
  exact sum_le_sum fun u _ => by rw [walsh_sum]; exact abs_sum_le_sum_abs _ _

lemma V_one : V (1 : Cube d → ℝ) = 1 := by
  unfold V
  have h (u : Cube d) : walsh (1 : Cube d → ℝ) u = if u = 0 then 2 ^ d else 0 := by
    simp only [walsh, Pi.one_apply, one_mul]
    exact sum_chi u
  simp_rw [h]
  have e : ∑ u : Cube d, |if u = 0 then (2 : ℝ) ^ d else 0| = 2 ^ d := by
    rw [sum_eq_single 0]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  rw [e, div_self (by positivity)]

lemma V_pow_le (F : Cube d → ℝ) (k : ℕ) (h : V F ≤ 1) : V (F ^ k) ≤ 1 := by
  induction k with
  | zero => rw [pow_zero, V_one]
  | succ k ih =>
    rw [pow_succ]
    exact (V_mul_le _ _).trans ((mul_le_of_le_one_left (V_nonneg F) ih).trans h)

/-- A polynomial of a function of Fourier norm at most one. -/
lemma V_eval_le (p : Polynomial ℝ) (F : Cube d → ℝ) (h : V F ≤ 1) :
    V (fun z => p.eval (F z)) ≤ csum p := by
  have e : (fun z => p.eval (F z)) = fun z => ∑ k ∈ p.support, p.coeff k * (F ^ k) z := by
    funext z
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rfl
  rw [e]
  refine (V_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [V_const_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (V_pow_le F k h)

lemma V_prod_le {α : Type*} (s : Finset α) (F : α → Cube d → ℝ) (B : α → ℝ)
    (h : ∀ a ∈ s, V (F a) ≤ B a) : V (∏ a ∈ s, F a) ≤ ∏ a ∈ s, B a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (V_mul_le _ _).trans (mul_le_mul (h a (mem_insert_self a s))
      (ih fun x hx => h x (mem_insert_of_mem hx)) (V_nonneg _)
      ((V_nonneg _).trans (h a (mem_insert_self a s))))

end Seminorm

variable {n m : ℕ}

lemma chi_tr (A : Cube m →ₗ[ZMod 2] Cube n) (v : Cube n) (z : Cube m) :
    chi v (A z) = chi (Flats.tr A v) z := by
  unfold chi
  rw [Flats.dot_tr]

/-- Affine substitution groups Fourier coefficients with signs. -/
theorem V_pull_le (A : Cube m →ₗ[ZMod 2] Cube n) (b : Cube n) (F : Cube n → ℝ) :
    V (fun z => F (A z + b)) ≤ V F := by
  have key (w : Cube m) : 2 ^ n * walsh (fun z => F (A z + b)) w =
      ∑ v, walsh F v * chi v b * (if Flats.tr A v = w then 2 ^ m else 0) := by
    calc
      _ = ∑ z, (∑ v, walsh F v * chi v (A z + b)) * chi w z := by
        change 2 ^ n * ∑ z, F (A z + b) * chi w z = _
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [walsh_inversion]
        ring
      _ = ∑ v, walsh F v * chi v b * ∑ z, chi (Flats.tr A v + w) z := by
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [chi_add_right, chi_tr, chi_add_left]
        ring
      _ = _ := by
        refine sum_congr rfl fun v _ => ?_
        simp only [sum_chi, add_eq_zero_iff_eq']
  have hb (v : Cube n) : |chi v b| = 1 := by
    have h := chi_mul_self v b
    rw [← abs_mul_abs_self] at h
    nlinarith [abs_nonneg (chi v b)]
  have h : (2 : ℝ) ^ n * ∑ w, |walsh (fun z => F (A z + b)) w| ≤
      2 ^ m * ∑ v, |walsh F v| := by
    rw [mul_sum]
    calc
      _ ≤ ∑ w, ∑ v, |walsh F v| * (if Flats.tr A v = w then (2 : ℝ) ^ m else 0) := by
        refine sum_le_sum fun w _ => ?_
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), ← abs_mul, key]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_mul, hb, mul_one]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
        split <;> simp
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [← mul_sum, sum_ite_eq]
        simp [mul_comm]
  unfold V
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

section Rank
variable {α β : Type*} [Fintype α] [Fintype β]

lemma rank_sum_le {κ : Type*} (s : Finset κ) (B : κ → Matrix α β ℝ) (r : ℕ)
    (h : ∀ i ∈ s, (B i).rank ≤ r) : (∑ i ∈ s, B i).rank ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 := rank_add_le' (B a) (∑ i ∈ s, B i)
    have h2 := h a (mem_insert_self a s)
    have h3 := ih fun i hi => h i (mem_insert_of_mem hi)
    calc _ ≤ (B a).rank + (∑ i ∈ s, B i).rank := h1
      _ ≤ r + s.card * r := add_le_add h2 h3
      _ = (s.card + 1) * r := by ring

end Rank

/-- Selecting one row of a matrix indexed by a finset. -/
lemma sel {γ : Type*} [DecidableEq γ] (X : Finset γ) (p : Prop) [Decidable p] (t : γ) (c : ℝ)
    (F : X → ℝ) (h : p → t ∈ X) :
    ∑ x : X, (if p ∧ t = x.1 then c else 0) * F x =
      if hp : p then c * F ⟨t, h hp⟩ else 0 := by
  by_cases hp : p
  · rw [sum_eq_single ⟨t, h hp⟩]
    · simp [hp]
    · intro x _ hx
      have hne : t ≠ x.1 := fun e => hx (Subtype.ext e.symm)
      simp [hne]
    · intro hx; exact absurd (mem_univ _) hx
  · simp [hp]

/-- The full Walsh matrix. -/
def H (m : ℕ) : Matrix (Cube m) (Cube m) ℝ := Matrix.of fun w u => chi w u

lemma H_gram : (H m)ᴴ * H m = (2 : ℝ) ^ m • 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, H, of_apply,
    ← chi_add_right, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have he : (∑ u, chi u (x + y)) = ∑ u, chi (x + y) u :=
    sum_congr rfl fun _ _ => chi_comm _ _
  rw [he, sum_chi]
  simp [add_eq_zero_iff_eq']

lemma H_energy (M : Matrix (Cube m) (Cube m) ℝ) :
    ((H m * M * (H m)ᴴ) * (H m * M * (H m)ᴴ)ᴴ).trace =
      (2 : ℝ) ^ m * (2 ^ m * (M * Mᴴ).trace) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (H m)ᴴ, H_gram, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, H_gram,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma H_diag (M : Matrix (Cube m) (Cube m) ℝ) (w : Cube m) :
    (H m * M * (H m)ᴴ) w w = ∑ u, ∑ v, M u v * chi w (u + v) := by
  simp only [Matrix.mul_apply, H, of_apply, conjTranspose_apply, star_trivial, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [chi_add_right]
  ring

lemma sum_sum_add (h : Cube m → ℝ) : ∑ u, ∑ v, h (u + v) = 2 ^ m * ∑ z, h z := by
  simp_rw [sum_translate h]
  rw [sum_const, card_univ, nsmul_eq_mul, card_cube]

section Core
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (f : Cube n → ℝ) (X Y : Finset (Cube n))
variable (A : ι → Cube m →ₗ[ZMod 2] Cube n) (b : ι → Cube n) (c : ι → ℝ)

/-- A real combination of affine pullbacks of `f`. -/
def comb (z : Cube m) : ℝ := ∑ i, c i * f (A i z + b i)

/-- Kept rows and columns for an offset family. -/
def kept (a : ι → Cube n) (u v : Cube m) : Prop :=
  (∀ i, A i u + a i ∈ X) ∧ ∀ i, A i v + b i + a i ∈ Y

instance (a : ι → Cube n) (u v : Cube m) : Decidable (kept X Y A b a u v) := by
  unfold kept; infer_instance

/-- The retained part of the XOR matrix of the combination. -/
def keptMatrix (a : ι → Cube n) : Matrix (Cube m) (Cube m) ℝ :=
  Matrix.of fun u v => if kept X Y A b a u v then comb f A b c (u + v) else 0

omit [DecidableEq ι] in
lemma keptMatrix_rank (a : ι → Cube n) :
    (keptMatrix f X Y A b c a).rank ≤ Fintype.card ι * (tbl f X Y).rank := by
  let P (i : ι) : Matrix (Cube m) X ℝ := Matrix.of fun u x =>
    if (∀ k, A k u + a k ∈ X) ∧ A i u + a i = x.1 then c i else 0
  let Q (i : ι) : Matrix Y (Cube m) ℝ := Matrix.of fun y v =>
    if (∀ k, A k v + b k + a k ∈ Y) ∧ A i v + b i + a i = y.1 then 1 else 0
  have he : keptMatrix f X Y A b c a = ∑ i, P i * tbl f X Y * Q i := by
    ext u v
    rw [Matrix.sum_apply]
    have hi (i : ι) : (P i * tbl f X Y * Q i) u v =
        if kept X Y A b a u v then c i * f (A i (u + v) + b i) else 0 := by
      rw [Matrix.mul_apply]
      have h1 (y : Y) : (P i * tbl f X Y) u y =
          if hp : (∀ k, A k u + a k ∈ X) then c i * f (A i u + a i + y.1) else 0 := by
        rw [Matrix.mul_apply]
        have := sel X (∀ k, A k u + a k ∈ X) (A i u + a i) (c i)
          (fun x => tbl f X Y x y) (fun hp => hp i)
        simpa [P, tbl] using this
      simp_rw [h1]
      have h2 := sel Y (∀ k, A k v + b k + a k ∈ Y) (A i v + b i + a i) 1
        (fun y => if hp : (∀ k, A k u + a k ∈ X) then c i * f (A i u + a i + y.1) else 0)
        (fun hp => hp i)
      have h3 : ∑ y : Y, (if hp : (∀ k, A k u + a k ∈ X) then c i * f (A i u + a i + y.1)
          else 0) * Q i y v = ∑ y : Y,
          (if (∀ k, A k v + b k + a k ∈ Y) ∧ A i v + b i + a i = y.1 then (1 : ℝ) else 0) *
          (if hp : (∀ k, A k u + a k ∈ X) then c i * f (A i u + a i + y.1) else 0) :=
        sum_congr rfl fun y _ => by simp only [Q, of_apply]; ring
      rw [h3, h2]
      have harg : A i u + a i + (A i v + b i + a i) = A i (u + v) + b i := by
        rw [map_add]
        calc _ = A i u + A i v + b i + (a i + a i) := by abel
          _ = _ := by rw [add_self_cube, add_zero]
      unfold kept
      by_cases hr : ∀ k, A k u + a k ∈ X <;> by_cases hc : ∀ k, A k v + b k + a k ∈ Y <;>
        simp [hr, hc, harg]
    simp_rw [hi]
    simp only [keptMatrix, of_apply, comb]
    split
    · rfl
    · simp
  rw [he]
  have := rank_sum_le (univ : Finset ι) (fun i => P i * tbl f X Y * Q i) (tbl f X Y).rank
    fun i _ => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  simpa using this

omit [DecidableEq ι] in
lemma keptMatrix_frob (a : ι → Cube n) :
    (keptMatrix f X Y A b c a * (keptMatrix f X Y A b c a)ᴴ).trace ≤
      2 ^ m * ∑ z, comb f A b c z ^ 2 := by
  rw [← sum_sum_add (fun z => comb f A b c z ^ 2)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  simp only [keptMatrix, of_apply]
  split
  · exact le_of_eq (sq _).symm
  · simp; positivity

omit [DecidableEq ι] in
/-- The Walsh diagonal of one retained matrix. -/
lemma keptMatrix_diag (a : ι → Cube n) :
    (∑ w, |∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v)|) ^ 2 ≤
      ((Fintype.card ι : ℝ) * (tbl f X Y).rank) *
        (2 ^ m * (2 ^ m * (2 ^ m * ∑ z, comb f A b c z ^ 2))) := by
  set M := keptMatrix f X Y A b c a
  have h := diagonal_sq (H m * M * (H m)ᴴ)
  simp_rw [H_diag] at h
  refine h.trans ?_
  rw [H_energy]
  have hr : ((H m * M * (H m)ᴴ).rank : ℝ) ≤ (Fintype.card ι : ℝ) * (tbl f X Y).rank := by
    have h1 : (H m * M * (H m)ᴴ).rank ≤ M.rank :=
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact_mod_cast h1.trans (keptMatrix_rank f X Y A b c a)
  have ht := keptMatrix_frob f X Y A b c a
  have h0 : 0 ≤ (M * Mᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _
  exact mul_le_mul hr (by gcongr) (by positivity) (by positivity)

/-- The number of offset families keeping a given entry. -/
lemma kept_count (u v : Cube m) :
    ∑ a : ι → Cube n, (if kept X Y A b a u v then (1 : ℝ) else 0) =
      ∏ i, (2 ^ n * density X Y (A i (u + v) + b i)) := by
  have h1 (a : ι → Cube n) : (if kept X Y A b a u v then (1 : ℝ) else 0) =
      ∏ i, (if A i u + a i ∈ X ∧ A i v + b i + a i ∈ Y then (1 : ℝ) else 0) := by
    rw [prod_boole]
    unfold kept
    simp only [mem_univ, forall_const, forall_and]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (i : ι) (t : Cube n) =>
    if A i u + t ∈ X ∧ A i v + b i + t ∈ Y then (1 : ℝ) else 0)]
  refine prod_congr rfl fun i _ => ?_
  have h2 : ∑ t : Cube n, (if A i u + t ∈ X ∧ A i v + b i + t ∈ Y then (1 : ℝ) else 0) =
      ∑ x : Cube n, (if x ∈ X ∧ x + (A i (u + v) + b i) ∈ Y then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.addLeft (A i u)) _ _ fun t => ?_
    have harg : A i u + t + (A i (u + v) + b i) = A i v + b i + t := by
      rw [map_add]
      calc _ = A i v + b i + t + (A i u + A i u) := by abel
        _ = _ := by rw [add_self_cube, add_zero]
    simp only [Equiv.coe_addLeft, harg]
  rw [h2, density, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), sum_boole]
  congr 2
  ext x
  simp

/-- **Estimate (2) of Theorem 13.** The combination damped by all pulled-back densities has
squared Fourier norm at most `l · rank · 𝔼 g²`. -/
theorem V_pullback_sq_le :
    V (fun z => comb f A b c z * ∏ i, density X Y (A i z + b i)) ^ 2 ≤
      ((Fintype.card ι : ℝ) * (tbl f X Y).rank) * ((∑ z, comb f A b c z ^ 2) / 2 ^ m) := by
  set G : Cube m → ℝ := fun z => comb f A b c z * ∏ i, density X Y (A i z + b i) with hG
  set K : ℝ := ((Fintype.card ι : ℝ) * (tbl f X Y).rank) *
    (2 ^ m * (2 ^ m * (2 ^ m * ∑ z, comb f A b c z ^ 2))) with hK
  set L : ℝ := (2 ^ n) ^ Fintype.card ι with hL
  have hLpos : 0 < L := by positivity
  have hsum0 : 0 ≤ ∑ z, comb f A b c z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK0 : 0 ≤ K := by positivity
  -- averaging over the offsets
  have avg (w : Cube m) :
      ∑ a : ι → Cube n, ∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v) =
        L * (2 ^ m * walsh G w) := by
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (ι → Cube n)))]
    have e (u v : Cube m) : ∑ a : ι → Cube n, keptMatrix f X Y A b c a u v * chi w (u + v) =
        L * (G (u + v) * chi w (u + v)) := by
      have e1 (a : ι → Cube n) : keptMatrix f X Y A b c a u v * chi w (u + v) =
          (if kept X Y A b a u v then (1 : ℝ) else 0) *
            (comb f A b c (u + v) * chi w (u + v)) := by
        simp only [keptMatrix, of_apply]
        split <;> simp
      simp_rw [e1]
      rw [← sum_mul, kept_count, prod_mul_distrib, prod_const, card_univ, hG]
      ring
    simp_rw [e, ← mul_sum]
    rw [sum_sum_add (fun z => G z * chi w z)]
    rfl
  have per (a : ι → Cube n) :
      ∑ w, |∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v)| ≤ √K :=
    Real.le_sqrt_of_sq_le (keptMatrix_diag f X Y A b c a)
  have total : L * (2 ^ m * ∑ w, |walsh G w|) ≤ L * √K := by
    calc
      _ = ∑ w, |∑ a : ι → Cube n, ∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v)| := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [avg, abs_mul, abs_mul, abs_of_pos hLpos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
      _ ≤ ∑ w, ∑ a : ι → Cube n,
          |∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v)| :=
        sum_le_sum fun w _ => abs_sum_le_sum_abs _ _
      _ = ∑ a : ι → Cube n, ∑ w,
          |∑ u, ∑ v, keptMatrix f X Y A b c a u v * chi w (u + v)| := sum_comm
      _ ≤ ∑ _a : ι → Cube n, √K := sum_le_sum fun a _ => per a
      _ = L * √K := by
        rw [sum_const, card_univ, nsmul_eq_mul, hL]
        congr 1
        rw [Fintype.card_fun]
        push_cast
        rw [card_cube]
  have h1 : 2 ^ m * ∑ w, |walsh G w| ≤ √K := le_of_mul_le_mul_left total hLpos
  have h2 : (2 ^ m * ∑ w, |walsh G w|) ^ 2 ≤ K := by
    have h0 : 0 ≤ 2 ^ m * ∑ w, |walsh G w| :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
    calc _ ≤ √K ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = K := Real.sq_sqrt hK0
  unfold V
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : ((Fintype.card ι : ℝ) * (tbl f X Y).rank) * ((∑ z, comb f A b c z ^ 2) / 2 ^ m) *
      (2 ^ m) ^ 2 * (2 ^ m) ^ 2 = K := by
    rw [hK]; field_simp
  have h3 : (∑ w, |walsh G w|) ^ 2 * (2 ^ m) ^ 2 ≤ K := by rw [← mul_pow, mul_comm]; exact h2
  have h4 := e ▸ h3
  exact le_of_mul_le_mul_right h4 (by positivity)

end Core

#print axioms V_pull_le
#print axioms V_pullback_sq_le
end
end AffineCoverRank.Renyi
