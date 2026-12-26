import SpectralTail
import FlatGeometry

/-! Two independent translates of a rectangle, and detection of periods by heavy
Walsh coefficients. No affine-piece assumption on either side is needed. -/

namespace AffineCoverRank.TwoShift
open Finset Matrix Flats
noncomputable section
variable {n : ℕ}

/-- Normalized coefficient, in contrast to `walsh`. -/
def coeff (f : Cube n → ℝ) (u : Cube n) := walsh f u / 2 ^ n

def diff (f : Cube n → ℝ) (v x : Cube n) := (f x - f (x + v)) / 2

def energy (g : Cube n → ℝ) := (∑ z, g z ^ 2) / 2 ^ n

def price (f : Cube n → ℝ) (X Y : Finset (Cube n)) (δ : ℝ) :=
  ((tbl f X Y).rank : ℝ) / δ ^ 2

/-- The upper bound on the squared Frobenius norm from the proof of `tail_rank`,
without a representation floor on the particular submatrix being estimated. -/
lemma rectangle_energy (g : Cube n → ℝ) (U V : Finset (Cube n)) {m : ℝ}
    (hm : ∀ u, walsh g u ^ 2 ≤ m) :
    ∑ x ∈ U, ∑ y ∈ V, g (x + y) ^ 2 ≤ m * (tbl g U V).rank := by
  have gram (a : U → ℝ) : a ⬝ᵥ (tbl g U V * (tbl g U V)ᴴ) *ᵥ a ≤ m * (a ⬝ᵥ a) := by
    let c : Cube n → ℝ := fun x => if hx : x ∈ U then a ⟨x,hx⟩ else 0
    have extend (y : Cube n) : ∑ x : U, a x * g (x.val + y) = ∑ x, c x * g (x + y) := by
      rw [← sum_subset (subset_univ U) (fun x _ hx => by simp [c,hx]), ← sum_coe_sort U]
      exact sum_congr rfl fun x _ => by simp [c,x.property]
    have norm : ∑ x, c x ^ 2 = a ⬝ᵥ a := by
      rw [← sum_subset (subset_univ U) (fun x _ hx => by simp [c,hx]), ← sum_coe_sort U]
      simp [c,dotProduct,sq]
    calc
      _ = ∑ y : V, (∑ x : U, a x * g (x.val + y.val)) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, tbl, conjTranspose_apply,
          of_apply, star_trivial, sq]
        refine sum_congr rfl fun y _ => ?_
        congr 1
        exact sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ y ∈ V, (∑ x, c x * g (x + y)) ^ 2 := by
        rw [← sum_coe_sort V]
        exact sum_congr rfl fun y _ => by rw [extend]
      _ ≤ ∑ y, (∑ x, c x * g (x + y)) ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ m * ∑ x, c x ^ 2 := conv_energy_le c g hm
      _ = _ := by rw [norm]
  refine le_trans (le_of_eq ?_) (rank_ge_frobenius _ gram)
  rw [← sum_coe_sort U]
  exact sum_congr rfl fun x _ => by rw [← sum_coe_sort V]; rfl

private def joint (X : Finset (Cube n)) (a b : Cube n) :=
  univ.filter fun u => u + a ∈ X ∧ u + b ∈ X

private lemma joint_rank (f : Cube n → ℝ) (X Y : Finset (Cube n)) (a b v : Cube n) :
    (tbl (diff f v) (joint X a b) (joint Y a (b+v))).rank ≤
      (tbl f X Y).rank + (tbl f X Y).rank := by
  let U := joint X a b
  let V := joint Y a (b+v)
  let L₁ : U → X := fun u => ⟨u.val+a,(mem_filter.mp u.property).2.1⟩
  let L₂ : U → X := fun u => ⟨u.val+b,(mem_filter.mp u.property).2.2⟩
  let R₁ : V → Y := fun w => ⟨w.val+a,(mem_filter.mp w.property).2.1⟩
  let R₂ : V → Y := fun w => ⟨w.val+(b+v),(mem_filter.mp w.property).2.2⟩
  let M := tbl f X Y
  have split : tbl (diff f v) U V = (1/2 : ℝ) • M.submatrix L₁ R₁ +
      (-1/2 : ℝ) • M.submatrix L₂ R₂ := by
    ext u w
    change (f (u.val+w.val) - f (u.val+w.val+v)) / 2 =
      1/2 * f (u.val+a+(w.val+a)) + -1/2 * f (u.val+b+(w.val+(b+v)))
    rw [add_add_add_comm u.val a w.val a, add_self_cube, add_zero,
      add_add_add_comm u.val b w.val (b+v), ← add_assoc b, add_self_cube, zero_add]
    ring
  change (tbl (diff f v) U V).rank ≤ _
  rw [split]
  refine (rank_add_le' _ _).trans ?_
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  exact Nat.add_le_add (rank_submatrix_le _ _ _) (rank_submatrix_le _ _ _)

private def hit (X Y : Finset (Cube n)) (u w a : Cube n) : ℝ :=
  if u + a ∈ X ∧ w + a ∈ Y then 1 else 0

private lemma hit_sum (X Y : Finset (Cube n)) (u w : Cube n) :
    ∑ a, hit X Y u w a = ((X.filter fun x => x + (u + w) ∈ Y).card : ℝ) := by
  calc
    _ = ∑ x, if x ∈ X ∧ x + (u+w) ∈ Y then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun a => ?_
      have e : u + a + (u+w) = w + a := by
        rw [add_add_add_comm u a u w, add_self_cube, zero_add, add_comm a w]
      simp only [hit, Equiv.coe_addLeft, e]
    _ = _ := by
      have e : (univ.filter fun x => x ∈ X ∧ x + (u+w) ∈ Y) =
          X.filter fun x => x + (u+w) ∈ Y := by ext; simp
      rw [← sum_filter, e, sum_const, nsmul_eq_mul, mul_one]

private lemma joint_energy (g : Cube n → ℝ) (X Y : Finset (Cube n)) (a b v : Cube n) :
    ∑ u ∈ joint X a b, ∑ w ∈ joint Y a (b+v), g (u+w) ^ 2 =
      ∑ u, ∑ w, hit X Y u w a * hit X Y u (w+v) b * g (u+w) ^ 2 := by
  simp only [joint, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases ha : u + a ∈ X
  · by_cases hb : u + b ∈ X
    · simp only [ha,hb,true_and,ite_true,hit,show ∀ w : Cube n, w + v + b = w + (b+v)
        from fun _ => by ac_rfl]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : w+a ∈ Y <;> by_cases k : w+(b+v) ∈ Y <;> simp [h,k]
    · simp [hit,hb]
  · simp [hit,ha]

private lemma swap_pairs (F : Cube n → Cube n → Cube n → Cube n → ℝ) :
    ∑ u, ∑ w, ∑ a, ∑ b, F u w a b = ∑ a, ∑ b, ∑ u, ∑ w, F u w a b := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := fun (x y : Cube n × Cube n) =>
      F x.1 x.2 y.1 y.2))

/-- Two-shift bound, with unnormalized Walsh cap and no sign hypothesis. -/
theorem two_shift_raw (f : Cube n → ℝ) (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) {m : ℝ} (cap : ∀ u, walsh (diff f v) u ^ 2 ≤ m) :
    δ^2 * (2^n * ∑ z, diff f v z ^ 2) ≤ m * (2 * (tbl f X Y).rank) := by
  let g := diff f v
  let N : ℝ := 2^n
  have pos : 0 < N := by unfold N; positivity
  have hm := (sq_nonneg _).trans (cap 0)
  have lower (u w : Cube n) :
      (δ*N)^2 ≤ (∑ a, hit X Y u w a) * (∑ b, hit X Y u (w+v) b) := by
    rw [sq, hit_sum, hit_sum]
    exact mul_le_mul (floor _) (floor _) (by positivity) (by positivity)
  have upper (a b : Cube n) :
      ∑ u, ∑ w, hit X Y u w a * hit X Y u (w+v) b * g (u+w) ^ 2 ≤
        m * (2 * (tbl f X Y).rank) := by
    rw [← joint_energy]
    refine (rectangle_energy _ _ _ cap).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [two_mul]
    exact_mod_cast joint_rank f X Y a b v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  calc
    _ = ∑ u, ∑ w, (δ*N)^2 * g (u+w) ^ 2 := by
      simp_rw [← Finset.mul_sum, sum_translate (fun z => g z ^ 2)]
      rw [sum_const, card_univ, nsmul_eq_mul, card_cube]
      unfold N g; ring
    _ ≤ ∑ u, ∑ w, ((∑ a, hit X Y u w a) * (∑ b, hit X Y u (w+v) b)) * g (u+w) ^ 2 :=
      sum_le_sum fun u _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (lower u w) (sq_nonneg _)
    _ = ∑ a, ∑ b, ∑ u, ∑ w, hit X Y u w a * hit X Y u (w+v) b * g (u+w) ^ 2 := by
      simp_rw [sum_mul_sum, sum_mul]
      exact swap_pairs (fun u w a b => hit X Y u w a * hit X Y u (w+v) b * g (u+w) ^ 2)
    _ ≤ ∑ _a : Cube n, ∑ _b : Cube n, m * (2 * (tbl f X Y).rank) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => upper a b
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, card_cube, N]; ring

variable {f : Cube n → ℝ} {X Y : Finset (Cube n)} {δ t : ℝ}

/-- The representation floor is paid twice, but the rank is paid only twice,
not squared. Coefficients and energy here are normalized by the cube size. -/
theorem two_shift (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) (bound : ∀ u, |coeff (diff f v) u| ≤ t) :
    energy (diff f v) ≤ 2 * price f X Y δ * t ^ 2 := by
  have N : (0 : ℝ) < 2 ^ n := by positivity
  have cap (u) : walsh (diff f v) u ^ 2 ≤ (t * 2 ^ n) ^ 2 := by
    have e := bound u
    rw [coeff, abs_div, abs_of_pos N, div_le_iff₀ N] at e
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) e 2)
  have le := two_shift_raw f X Y hδ floor v cap
  unfold price energy
  field_simp
  apply le_of_mul_le_mul_left _ N
  linarith only [le]

lemma coeff_diff (f : Cube n → ℝ) (v u : Cube n) :
    coeff (diff f v) u = if dot u v = 0 then 0 else coeff f u := by
  have e : walsh (diff f v) u = (walsh f u - chi u v * walsh f u) / 2 := by
    rw [← row_transform f u v]
    unfold walsh
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun x _ => by unfold diff; ring
  unfold coeff
  rw [e]
  by_cases bit : dot u v = 0 <;> simp [chi,sgn,bit]

/-- A shift orthogonal to all coefficients above the cutoff only sees the
remaining ones. No independence or spanning hypothesis on the labels. -/
theorem light_shift (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) (ht : 0 ≤ t) (orth : ∀ u, t < |coeff f u| → dot u v = 0) :
    energy (diff f v) ≤ 2 * price f X Y δ * t ^ 2 := by
  apply two_shift hδ floor
  intro u
  rw [coeff_diff]
  split
  · simpa using ht
  · exact le_of_not_gt (fun lt => ‹dot u v ≠ 0› (orth _ lt))

/-- For a sign, energy is exactly disagreement probability. -/
lemma diff_sq (sign : ∀ x, f x = 1 ∨ f x = -1) (v x : Cube n) :
    diff f v x ^ 2 = if f x ≠ f (x+v) then 1 else 0 := by
  rcases sign x with e|e <;> rcases sign (x+v) with e'|e' <;> norm_num [diff,e,e']

lemma energy_diff (sign : ∀ x, f x = 1 ∨ f x = -1) (v : Cube n) :
    energy (diff f v) = ((univ.filter fun x => f x ≠ f (x+v)).card : ℝ) / 2 ^ n := by
  simp only [energy, diff_sq sign, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma coeff_le_disagreement (sign : ∀ x, f x = 1 ∨ f x = -1) (v u : Cube n) :
    |coeff (diff f v) u| ≤ energy (diff f v) := by
  rw [coeff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^n), energy]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, show |chi u x| = 1 by unfold chi sgn; split <;> norm_num]
  rcases sign x with e|e <;> rcases sign (x+v) with e'|e' <;> norm_num [diff,e,e']

/-- The natural parameter is at least one, even for a constant sign. -/
theorem one_le_price (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    1 ≤ price f X Y δ := by
  have N : (0 : ℝ) < 2^n := by positivity
  have d1 : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ N
    rw [one_mul]
    refine (floor 0).trans ?_
    rw [← card_cube]
    exact Nat.cast_le.mpr (card_le_univ _)
  have total : ∑ u, walsh f u ^ 2 = (2^n : ℝ)^2 := by
    have e (x) : f x ^ 2 = 1 := by rcases sign x with h|h <;> simp [h]
    rw [parseval_walsh]
    simp only [e, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one, sq]
  have cap (u : Cube n) (_ : u ∉ (∅ : Finset (Cube n))) : walsh f u ^ 2 ≤ (2^n : ℝ)^2 := by
    rw [← total]
    exact single_le_sum (f := fun v => walsh f v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)
  have h := tail_rank f X Y ∅ floor cap (sq_nonneg _)
  simp only [notMem_empty, not_false_eq_true, filter_true, total, card_empty,
    Nat.cast_zero, add_zero] at h
  rw [price, le_div_iff₀ (sq_pos_of_pos hδ), one_mul]
  have ds : δ ^ 2 ≤ δ := by nlinarith
  refine ds.trans (le_of_mul_le_mul_left ?_ (sq_pos_of_pos N))
  rwa [mul_comm _ δ]

/-- A nonperiod has a witness that is both a maximal difference coefficient
and an unchanged coefficient of the original sign. -/
theorem nonperiod (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) (changed : ∃ x, f x ≠ f (x+v)) :
    ∃ u, dot u v ≠ 0 ∧
      (∀ w, |coeff (diff f v) w| ≤ |coeff f u|) ∧
      1 / (2 * price f X Y δ) ≤ |coeff f u| ∧
      |coeff f u| ≤ energy (diff f v) := by
  have hp : 0 < energy (diff f v) := by
    obtain ⟨x,hx⟩ := changed
    rw [energy_diff sign]
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))
      (by positivity)
  obtain ⟨u,_,maximal⟩ := exists_max_image univ (fun a => |coeff (diff f v) a|) univ_nonempty
  have best := fun w => maximal w (mem_univ _)
  have upper := two_shift hδ floor v best
  have lower := coeff_le_disagreement sign v u
  have nz : 0 < |coeff (diff f v) u| := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro e
    rw [← e, zero_pow (by decide : 2 ≠ 0), mul_zero] at upper
    exact hp.not_ge upper
  have bit : dot u v ≠ 0 := by
    intro e
    simp [coeff_diff,e] at nz
  have eq : coeff (diff f v) u = coeff f u := by rw [coeff_diff, ite_eq_right bit]
  rw [eq] at upper lower nz
  refine ⟨u,bit,fun w => (best w).trans_eq (congrArg abs eq),?_,lower⟩
  have pp := one_le_price sign hδ floor
  rw [div_le_iff₀ (by linarith : 0 < 2 * price f X Y δ)]
  apply le_of_mul_le_mul_right _ nz
  linarith only [lower,upper]

/-- Every pair of distinct translates differs on at least a `1/(2A)`
fraction of the cube. This is also the separation needed by the row code. -/
theorem disagreement_floor (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) (changed : ∃ x, f x ≠ f (x+v)) :
    1 / (2 * price f X Y δ) ≤ ((univ.filter fun x => f x ≠ f (x+v)).card : ℝ) / 2^n := by
  obtain ⟨_,_,_,a,b⟩ := nonperiod sign hδ floor v changed
  rw [← energy_diff sign]
  exact a.trans b

lemma period_orthogonal (v : Cube n) (period : ∀ x, f x = f (x+v)) :
    ∀ u ∈ wsupp f, dot u v = 0 := by
  intro u hu
  by_contra bit
  have e : coeff (diff f v) u = 0 := by
    have zero : diff f v = fun _ => 0 := funext fun x => by
      unfold diff; rw [← period x, sub_self, zero_div]
    simp [zero, coeff, walsh]
  rw [coeff_diff, ite_eq_right bit, coeff] at e
  exact (mem_filter.mp hu).2 ((div_eq_zero_iff.mp e).resolve_right (by positivity))

def heavy (f : Cube n → ℝ) (t : ℝ) := univ.filter fun u => t ≤ |coeff f u|

/-- Heavy labels alone test period membership, including the equality case
at the cutoff. -/
theorem period_iff_heavy (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (v : Cube n) : (∀ x, f x = f (x+v)) ↔
      ∀ u ∈ heavy f (1 / (2 * price f X Y δ)), dot u v = 0 := by
  have pp := one_le_price sign hδ floor
  constructor
  · intro period u hu
    apply period_orthogonal v period
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e
    have pos := lt_of_lt_of_le (by exact div_pos one_pos (by linarith) :
      0 < 1 / (2 * price f X Y δ)) (mem_filter.mp hu).2
    simp [coeff,e] at pos
  · intro orth
    by_contra! changed
    obtain ⟨u,bit,_,a,_⟩ := nonperiod sign hδ floor v changed
    exact bit (orth _ (mem_filter.mpr ⟨mem_univ _,a⟩))

/-- The heavy set spans the entire Walsh support over the binary field. -/
theorem heavy_span (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    Submodule.span (ZMod 2) (heavy f (1 / (2 * price f X Y δ)) : Set (Cube n)) =
      Submodule.span (ZMod 2) (wsupp f : Set (Cube n)) := by
  let W := Submodule.span (ZMod 2) (heavy f (1 / (2 * price f X Y δ)) : Set (Cube n))
  apply le_antisymm
  · apply Submodule.span_mono
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have pp := one_le_price sign hδ floor
    have pos := lt_of_lt_of_le (div_pos one_pos (by linarith : 0 < 2 * price f X Y δ))
      (mem_filter.mp hu).2
    intro e
    simp [coeff,e] at pos
  · change _ ≤ W
    rw [← perp_perp W, Submodule.span_le]
    intro u hu
    apply mem_perp.mpr
    intro v hv
    apply period_orthogonal v _ u hu
    apply (period_iff_heavy sign hδ floor v).mpr
    intro w hw
    rw [dot_comm]
    exact mem_perp.mp hv w (Submodule.subset_span hw)

/-- Greedy selection in decreasing order cannot retain a label below
the cutoff: all strictly larger magnitudes precede it, including ties
among those larger labels. -/
theorem greedy_floor (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    {u : Cube n} (hu : u ∈ wsupp f)
    (outside : u ∉ Submodule.span (ZMod 2) {w | |coeff f u| < |coeff f w|}) :
    1 / (2 * price f X Y δ) ≤ |coeff f u| := by
  by_contra! small
  apply outside
  have le : Submodule.span (ZMod 2) (heavy f (1 / (2 * price f X Y δ)) : Set (Cube n)) ≤
      Submodule.span (ZMod 2) {w | |coeff f u| < |coeff f w|} :=
    Submodule.span_mono fun _ hw => small.trans_le (mem_filter.mp hw).2
  apply le
  rw [heavy_span sign hδ floor]
  exact Submodule.subset_span hu

/-- On the full cube, rows whose heavy labels disagree at any bit
are separated in normalized Hamming distance. -/
theorem row_separation (sign : ∀ x, f x = 1 ∨ f x = -1) (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (x x' : Cube n) {u : Cube n}
    (hu : u ∈ heavy f (1 / (2 * price f X Y δ))) (bit : dot u x ≠ dot u x') :
    1 / (2 * price f X Y δ) ≤
      ((univ.filter fun y => f (x+y) ≠ f (x'+y)).card : ℝ) / 2 ^ n := by
  have changed : ∃ z, f z ≠ f (z+(x+x')) := by
    by_contra! h
    have e := (period_iff_heavy sign hδ floor (x+x')).mp h u hu
    rw [dot_add_right] at e
    have same : ∀ a b : ZMod 2, a+b = 0 → a = b := by decide
    exact bit (same _ _ e)
  have eq : (univ.filter fun y => f (x+y) ≠ f (x'+y)).card =
      (univ.filter fun z => f z ≠ f (z+(x+x'))).card := by
    refine card_nbij' (fun y => x+y) (fun z => x+z) ?_ ?_ ?_ ?_
    · intro y hy
      have e : x+y+(x+x') = x'+y := by
        rw [add_add_add_comm x y x x', add_self_cube, zero_add, add_comm]
      simpa [e] using (mem_filter.mp hy).2
    · intro z hz
      have e : x'+(x+z) = z+(x+x') := by ac_rfl
      simpa [e, ← add_assoc x x, add_self_cube] using (mem_filter.mp hz).2
    · intro y _; simp only [← add_assoc, add_self_cube, zero_add]
    · intro z _; simp only [← add_assoc, add_self_cube, zero_add]
  rw [eq]
  exact disagreement_floor sign hδ floor _ changed

#check row_separation
#print axioms row_separation
#check period_orthogonal
#print axioms period_orthogonal
#check one_le_price
#print axioms one_le_price
#check nonperiod
#print axioms nonperiod
#check disagreement_floor
#print axioms disagreement_floor
#check period_iff_heavy
#print axioms period_iff_heavy
#check heavy_span
#print axioms heavy_span
#check greedy_floor
#print axioms greedy_floor
#check coeff_diff
#print axioms coeff_diff
#check two_shift
#print axioms two_shift
#check light_shift
#print axioms light_shift
#check energy_diff
#print axioms energy_diff
#check coeff_le_disagreement
#print axioms coeff_le_disagreement
#check rectangle_energy
#print axioms rectangle_energy
#check two_shift_raw
#print axioms two_shift_raw
end
end AffineCoverRank.TwoShift
