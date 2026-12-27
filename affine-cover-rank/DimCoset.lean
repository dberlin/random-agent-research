import DimPolynomial
import TwoShift

/-!
# Dual families, cosets and the mean minority bound (framework for Theorems 10–12)

A *dual family* is a pair `a b : Fin l → Cube n` with `dot (a i) (b j) = δ_ij` (`Dual a b`).
The labels `a i` are then linearly independent, and `lin b : Cube l → Cube n` parametrizes an
`l`-dimensional subspace `V = range (lin b)` on whose cosets `z + V` the character of `a i`
restricts to the `i`-th coordinate character, up to the sign `chi (a i) z`.
In the paper's proof `V` lies in `W(t)^⊥` and the cosets of `W(t)^⊥` are unions of cosets of `V`;
all estimates below are stated for the cosets `z + V`, `z` ranging over the whole cube
(each coset is counted `2^l` times).

* `transfer`: `2^l |walsh f (a i)| ≤ ∑ z, |walsh (y ↦ f (z + lin b y)) e_i|`
  (absolute coefficient on the cube ≤ mean of absolute restricted coefficients), any real `f`.
* `minority`: for a sign `f`, if every shift `lin b y` has disagreement `energy (diff f _) ≤ ε`,
  then `∑ z, (2^l - |∑ y, f (z + lin b y)|) ≤ 2 · 2^l · 2^n · ε`
  (`2^l - |∑ y f|` is twice the minority count on the coset: mean minority fraction `≤ ε`).
* `level_one_coset`, `level_one_full`, `level_one_light`: first-level estimate for binary
  polynomial signs along a dual family.
* `fourth_moment`, `shift_energy`, `light_squares`: the fourth-moment step of Theorem 11.
-/

namespace AffineCoverRank.Dim
open Finset MvPolynomial TwoShift
noncomputable section
variable {n l D : ℕ}

/-- `a` and `b` are dual: `dot (a i) (b j) = δ_ij`. -/
def Dual (a b : Fin l → Cube n) : Prop := ∀ i j, dot (a i) (b j) = if i = j then 1 else 0

lemma dot_lin_dual {a b : Fin l → Cube n} (h : Dual a b) (i : Fin l) (y : Cube l) :
    dot (a i) (lin b y) = y i := by
  rw [dot_lin]
  simp [h i]

lemma chi_coord (y : Cube l) (i : Fin l) : chi (Pi.single i 1) y = sgn (y i) := by
  simp [chi, dot, Pi.single_apply]

lemma abs_chi (u x : Cube n) : |chi u x| = 1 := by
  unfold chi sgn; split <;> norm_num

lemma chi_lin_dual {a b : Fin l → Cube n} (h : Dual a b) (i : Fin l) (y : Cube l) :
    chi (a i) (lin b y) = sgn (y i) := by
  rw [chi, dot_lin_dual h]

/-- The absolute coefficient at `a i` on the whole cube is at most the mean over the cosets
`z + range (lin b)` of the absolute `i`-th coordinate coefficient of the restriction. -/
theorem transfer (f : Cube n → ℝ) {a b : Fin l → Cube n} (h : Dual a b) (i : Fin l) :
    2 ^ l * |walsh f (a i)| ≤
      ∑ z, |walsh (fun y => f (z + lin b y)) (Pi.single i 1)| := by
  have key (z : Cube n) : chi (a i) z * walsh (fun y => f (z + lin b y)) (Pi.single i 1) =
      ∑ y, f (z + lin b y) * chi (a i) (z + lin b y) := by
    unfold walsh
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [chi_add_right, chi_coord, chi_lin_dual h]
    ring
  have tot : ∑ z, chi (a i) z * walsh (fun y => f (z + lin b y)) (Pi.single i 1) =
      2 ^ l * walsh f (a i) := by
    simp_rw [key]
    rw [sum_comm]
    have e (y : Cube l) : ∑ z, f (z + lin b y) * chi (a i) (z + lin b y) = walsh f (a i) :=
      Fintype.sum_equiv (Equiv.addRight (lin b y)) _ _ (fun _ => rfl)
    simp_rw [e]
    rw [sum_const, card_univ, nsmul_eq_mul, card_cube]
  calc 2 ^ l * |walsh f (a i)|
      = |∑ z, chi (a i) z * walsh (fun y => f (z + lin b y)) (Pi.single i 1)| := by
        rw [tot, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ l)]
    _ ≤ ∑ z, |chi (a i) z * walsh (fun y => f (z + lin b y)) (Pi.single i 1)| :=
        abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl fun z _ => by rw [abs_mul, abs_chi, one_mul]

/-- **Mean minority bound.** For a sign `f` and a parametrized subspace `range (lin b)` all of
whose shifts change `f` on at most an `ε` fraction of the cube, the minority counts on the cosets
`z + range (lin b)` (`2^l - |∑ y, f (z + lin b y)|` is twice the minority count) have mean at
most `ε 2^l`. -/
theorem minority {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) (b : Fin l → Cube n)
    {ε : ℝ} (hε : ∀ y, energy (diff f (lin b y)) ≤ ε) :
    ∑ z, ((2 : ℝ) ^ l - |∑ y, f (z + lin b y)|) ≤ 2 * 2 ^ l * 2 ^ n * ε := by
  set K : ℝ := 2 ^ l with hK
  have Kpos : 0 < K := by positivity
  let s : Cube n → ℝ := fun z => ∑ y, f (z + lin b y)
  have h1 (z : Cube n) : |s z| ≤ K := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : ∀ y : Cube l, |f (z + lin b y)| = 1 := fun y => by
      rcases sign (z + lin b y) with e | e <;> simp [e]
    simp_rw [e]
    rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]
  have h2 (z : Cube n) : K * (K - |s z|) ≤ K ^ 2 - s z ^ 2 := by
    have := sq_abs (s z)
    nlinarith [abs_nonneg (s z), h1 z]
  have h3 (z : Cube n) : K ^ 2 - s z ^ 2 =
      ∑ y, ∑ w, 2 * diff f (lin b w) (z + lin b y) ^ 2 := by
    have e1 : K ^ 2 = ∑ _y : Cube l, ∑ _w : Cube l, (1 : ℝ) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one, hK, sq]
    have e2 : s z ^ 2 = ∑ y, ∑ w, f (z + lin b y) * f (z + lin b (y + w)) := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun y _ => ?_
      exact (sum_translate (fun y' => f (z + lin b y) * f (z + lin b y')) y).symm
    rw [e1, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    unfold diff
    rw [lin_add, ← add_assoc]
    rcases sign (z + lin b y) with e | e <;> rcases sign (z + lin b y + lin b w) with e' | e' <;>
      norm_num [e, e']
  have h4 : ∑ z, ∑ y : Cube l, ∑ w, 2 * diff f (lin b w) (z + lin b y) ^ 2 =
      ∑ _y : Cube l, ∑ w, 2 * (2 ^ n * energy (diff f (lin b w))) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    unfold energy
    rw [mul_div_cancel₀ _ (by positivity)]
    exact Fintype.sum_equiv (Equiv.addRight (lin b y)) _ _ (fun _ => rfl)
  have h5 : K * ∑ z, (K - |s z|) ≤ K * (2 * K * 2 ^ n * ε) := by
    rw [mul_sum]
    calc ∑ z, K * (K - |s z|) ≤ ∑ z, (K ^ 2 - s z ^ 2) := sum_le_sum fun z _ => h2 z
      _ = ∑ _y : Cube l, ∑ w, 2 * (2 ^ n * energy (diff f (lin b w))) := by
        simp_rw [h3]; exact h4
      _ ≤ ∑ _y : Cube l, ∑ _w : Cube l, 2 * (2 ^ n * ε) :=
        sum_le_sum fun y _ => sum_le_sum fun w _ => by
          have := hε w
          have : (0 : ℝ) < 2 ^ n := by positivity
          nlinarith
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring
  exact le_of_mul_le_mul_left h5 Kpos

/-- First-level estimate along a dual family, in coset form: the binary degree is preserved by
the affine parametrization of each coset, and `LevelOne.binary` is applied on each coset. -/
theorem level_one_coset (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ D)
    {a b : Fin l → Cube n} (h : Dual a b) :
    2 ^ l * ∑ i, |walsh (fun x => sgn (eval x p)) (a i)| ≤
      D * ∑ z, ((2 : ℝ) ^ l - |∑ y, sgn (eval (z + lin b y) p)|) := by
  set f : Cube n → ℝ := fun x => sgn (eval x p) with hf
  have hz (z : Cube n) : ∑ i, |walsh (fun y => f (z + lin b y)) (Pi.single i 1)| ≤
      D * ((2 : ℝ) ^ l - |∑ y, f (z + lin b y)|) := by
    obtain ⟨q, hq, he⟩ := affine_subst p z b
    have e : (fun y => sgn (eval y q)) = fun y => f (z + lin b y) := funext fun y => by
      rw [he]
    have := LevelOne.binary q (hq.trans hp)
    rw [e] at this
    have e0 : walsh (fun y => f (z + lin b y)) 0 = ∑ y, f (z + lin b y) := by
      simp [walsh, chi_zero_left]
    rwa [e0] at this
  calc 2 ^ l * ∑ i, |walsh f (a i)| = ∑ i, 2 ^ l * |walsh f (a i)| := mul_sum _ _ _
    _ ≤ ∑ i, ∑ z, |walsh (fun y => f (z + lin b y)) (Pi.single i 1)| :=
        sum_le_sum fun i _ => transfer f h i
    _ = ∑ z, ∑ i, |walsh (fun y => f (z + lin b y)) (Pi.single i 1)| := sum_comm
    _ ≤ ∑ z, D * ((2 : ℝ) ^ l - |∑ y, f (z + lin b y)|) := sum_le_sum fun z _ => hz z
    _ = _ := by rw [mul_sum]

lemma abs_coeff (f : Cube n → ℝ) (u : Cube n) : |coeff f u| = |walsh f u| / 2 ^ n := by
  rw [coeff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]

lemma sgn_sign (c : ZMod 2) : sgn c = 1 ∨ sgn c = -1 := by
  unfold sgn; split <;> simp

/-- First-level estimate on the full cube for independent labels:
`∑ i, |f̂(a i)| ≤ D (1 - |f̂(0)|)`. -/
theorem level_one_full (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ D)
    {a b : Fin l → Cube n} (h : Dual a b) :
    ∑ i, |coeff (fun x => sgn (eval x p)) (a i)| ≤
      D * (1 - |coeff (fun x => sgn (eval x p)) 0|) := by
  have main := level_one_coset p hp h
  set f : Cube n → ℝ := fun x => sgn (eval x p) with hf
  have Kpos : (0 : ℝ) < 2 ^ l := by positivity
  have Npos : (0 : ℝ) < 2 ^ n := by positivity
  have tot : ∑ z, ∑ y, f (z + lin b y) = 2 ^ l * walsh f 0 := by
    rw [sum_comm]
    have e (y : Cube l) : ∑ z, f (z + lin b y) = walsh f 0 := by
      simp only [walsh, chi_zero_left, mul_one]
      exact Fintype.sum_equiv (Equiv.addRight (lin b y)) _ _ (fun _ => rfl)
    simp_rw [e]
    rw [sum_const, card_univ, nsmul_eq_mul, card_cube]
  have low : 2 ^ l * |walsh f 0| ≤ ∑ z, |∑ y, f (z + lin b y)| := by
    rw [← abs_of_pos Kpos, ← abs_mul, ← tot]
    exact abs_sum_le_sum_abs _ _
  have up : ∑ z, ((2 : ℝ) ^ l - |∑ y, f (z + lin b y)|) ≤ 2 ^ l * (2 ^ n - |walsh f 0|) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube]
    linarith
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have fin : 2 ^ l * ∑ i, |walsh f (a i)| ≤ 2 ^ l * (D * (2 ^ n - |walsh f 0|)) := by
    refine main.trans ?_
    calc (D : ℝ) * _ ≤ D * (2 ^ l * (2 ^ n - |walsh f 0|)) := mul_le_mul_of_nonneg_left up D0
      _ = _ := by ring
  have fin' := le_of_mul_le_mul_left fin Kpos
  simp_rw [abs_coeff]
  rw [← sum_div, div_le_iff₀ Npos]
  calc ∑ i, |walsh f (a i)| ≤ D * (2 ^ n - |walsh f 0|) := fin'
    _ = _ := by field_simp

/-- First-level estimate for light labels: if every shift in `range (lin b)` changes `f` on at
most an `ε` fraction of the cube, then `∑ i, |f̂(a i)| ≤ 2 D ε`. -/
theorem level_one_light (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ D)
    {a b : Fin l → Cube n} (h : Dual a b) {ε : ℝ}
    (hε : ∀ y, energy (diff (fun x => sgn (eval x p)) (lin b y)) ≤ ε) :
    ∑ i, |coeff (fun x => sgn (eval x p)) (a i)| ≤ 2 * D * ε := by
  have main := level_one_coset p hp h
  have mino := minority (f := fun x => sgn (eval x p)) (fun x => sgn_sign _) b hε
  set f : Cube n → ℝ := fun x => sgn (eval x p) with hf
  have Kpos : (0 : ℝ) < 2 ^ l := by positivity
  have Npos : (0 : ℝ) < 2 ^ n := by positivity
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have fin : 2 ^ l * ∑ i, |walsh f (a i)| ≤ 2 ^ l * (D * (2 * 2 ^ n * ε)) := by
    refine main.trans ?_
    calc (D : ℝ) * _ ≤ D * (2 * 2 ^ l * 2 ^ n * ε) := mul_le_mul_of_nonneg_left mino D0
      _ = _ := by ring
  have fin' := le_of_mul_le_mul_left fin Kpos
  simp_rw [abs_coeff]
  rw [← sum_div, div_le_iff₀ Npos]
  calc ∑ i, |walsh f (a i)| ≤ D * (2 * 2 ^ n * ε) := fin'
    _ = _ := by ring

/-! ### Fourth moment (Theorem 11) -/

/-- Four labels of a dual family sum to zero only if they pair up. -/
lemma dual_pair {a b : Fin l → Cube n} (h : Dual a b) {i j k m : Fin l}
    (e : a i + a j + a k + a m = 0) :
    (i = j ∧ k = m) ∨ (i = k ∧ j = m) ∨ (i = m ∧ j = k) := by
  have key (r : Fin l) : (if i = r then 1 else 0 : ZMod 2) + (if j = r then 1 else 0) +
      (if k = r then 1 else 0) + (if m = r then 1 else 0) = 0 := by
    have e' : dot (a i + a j + a k + a m) (b r) = dot 0 (b r) := by rw [e]
    rw [dot_add_left, dot_add_left, dot_add_left, h, h, h, h] at e'
    rw [e']
    simp [dot]
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have one : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hij : i = j
  · subst hij
    left
    refine ⟨rfl, ?_⟩
    by_contra hkm
    have := key k
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hkm, two] at this
    · simp [hik, Ne.symm hkm] at this
  · by_cases hik : i = k
    · subst hik
      right; left
      refine ⟨rfl, ?_⟩
      by_contra hjm
      have := key j
      simp [hij, Ne.symm hjm] at this
    · right; right
      have hi := key i
      have him : i = m := by
        by_contra him
        simp [Ne.symm hij, Ne.symm hik, Ne.symm him] at hi
      subst him
      refine ⟨rfl, ?_⟩
      by_contra hjk
      have := key j
      simp [hij, Ne.symm hjk] at this

private lemma ite_nonneg' (P : Prop) [Decidable P] {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ (if P then v else 0) := by
  split <;> simp [hv]

/-- Linear combinations of the characters of a dual family have fourth moment at most three
times the squared second moment (they behave like independent fair signs). -/
theorem fourth_moment {a b : Fin l → Cube n} (h : Dual a b) (c : Fin l → ℝ) :
    ∑ x, (∑ i, c i * chi (a i) x) ^ 4 ≤ 3 * 2 ^ n * (∑ i, c i ^ 2) ^ 2 := by
  have N0 : (0 : ℝ) ≤ 2 ^ n := by positivity
  have expand (x : Cube n) : (∑ i, c i * chi (a i) x) ^ 4 =
      ∑ i, ∑ j, ∑ k, ∑ m, c i * c j * c k * c m * chi (a i + a j + a k + a m) x := by
    rw [show (∑ i, c i * chi (a i) x) ^ 4 = (∑ i, c i * chi (a i) x) * (∑ i, c i * chi (a i) x) *
      ((∑ i, c i * chi (a i) x) * (∑ i, c i * chi (a i) x)) by ring, sum_mul_sum, sum_mul_sum]
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun m _ => ?_
    rw [chi_add_left, chi_add_left, chi_add_left]
    ring
  have swap : ∑ x, (∑ i, c i * chi (a i) x) ^ 4 =
      ∑ i, ∑ j, ∑ k, ∑ m, c i * c j * c k * c m *
        (if a i + a j + a k + a m = 0 then (2 : ℝ) ^ n else 0) := by
    simp_rw [expand]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum, sum_chi]
  have term (i j k m : Fin l) : c i * c j * c k * c m *
      (if a i + a j + a k + a m = 0 then (2 : ℝ) ^ n else 0) ≤
      2 ^ n * ((if i = j ∧ k = m then c i ^ 2 * c k ^ 2 else 0) +
        (if i = k ∧ j = m then c i ^ 2 * c j ^ 2 else 0) +
        (if i = m ∧ j = k then c i ^ 2 * c j ^ 2 else 0)) := by
    have n1 : 0 ≤ (if i = j ∧ k = m then c i ^ 2 * c k ^ 2 else 0) :=
      ite_nonneg' _ (by positivity)
    have n2 : 0 ≤ (if i = k ∧ j = m then c i ^ 2 * c j ^ 2 else 0) :=
      ite_nonneg' _ (by positivity)
    have n3 : 0 ≤ (if i = m ∧ j = k then c i ^ 2 * c j ^ 2 else 0) :=
      ite_nonneg' _ (by positivity)
    by_cases e : a i + a j + a k + a m = 0
    · rw [ite_eq_left e]
      rcases dual_pair h e with hh | hh | hh
      · rw [ite_eq_left hh] at n1 ⊢
        obtain ⟨rfl, rfl⟩ := hh
        nlinarith
      · rw [ite_eq_left hh] at n2 ⊢
        obtain ⟨rfl, rfl⟩ := hh
        nlinarith
      · rw [ite_eq_left hh] at n3 ⊢
        obtain ⟨rfl, rfl⟩ := hh
        nlinarith
    · rw [ite_eq_right e, mul_zero]
      positivity
  have s1 : ∑ i, ∑ j, ∑ k, ∑ m, (if i = j ∧ k = m then c i ^ 2 * c k ^ 2 else 0) =
      (∑ i, c i ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    refine sum_congr rfl fun k _ => ?_
    simp
  have s2 : ∑ i, ∑ j, ∑ k, ∑ m, (if i = k ∧ j = m then c i ^ 2 * c j ^ 2 else 0) =
      (∑ i, c i ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  have s3 : ∑ i, ∑ j, ∑ k, ∑ m, (if i = m ∧ j = k then c i ^ 2 * c j ^ 2 else 0) =
      (∑ i, c i ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  rw [swap]
  calc _ ≤ ∑ i, ∑ j, ∑ k, ∑ m, 2 ^ n * ((if i = j ∧ k = m then c i ^ 2 * c k ^ 2 else 0) +
        (if i = k ∧ j = m then c i ^ 2 * c j ^ 2 else 0) +
        (if i = m ∧ j = k then c i ^ 2 * c j ^ 2 else 0)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
          sum_le_sum fun m _ => term i j k m
    _ = 2 ^ n * ((∑ i, c i ^ 2) ^ 2 + (∑ i, c i ^ 2) ^ 2 + (∑ i, c i ^ 2) ^ 2) := by
        simp_rw [← mul_sum, sum_add_distrib]
        rw [s1, s2, s3]
    _ = _ := by ring

/-- One shift of Theorem 11: for `g` with values in `{0, ±1}` and a dual family,
`J = ∑ i, ĝ(a i)²` satisfies `J² ≤ 3 (E g²)³` (Hölder with the fourth moment). -/
theorem shift_energy {a b : Fin l → Cube n} (h : Dual a b) (g : Cube n → ℝ)
    (hg : ∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) :
    (∑ i, coeff g (a i) ^ 2) ^ 2 ≤ 3 * energy g ^ 3 := by
  set N : ℝ := 2 ^ n with hN
  have Npos : 0 < N := by positivity
  set J : ℝ := ∑ i, coeff g (a i) ^ 2 with hJ
  let L : Cube n → ℝ := fun x => ∑ i, coeff g (a i) * chi (a i) x
  set P : ℝ := ∑ x, g x ^ 2 with hP
  set Q : ℝ := ∑ x, (g x ^ 2 * L x) ^ 2 with hQ
  have J0 : 0 ≤ J := sum_nonneg fun i _ => sq_nonneg _
  have P0 : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg _
  have Q0 : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have hp : energy g = P / N := rfl
  have cube (x : Cube n) : g x ^ 3 = g x := by
    rcases hg x with e | e | e <;> norm_num [e]
  have four (x : Cube n) : (g x ^ 2) ^ 2 = g x ^ 2 := by
    rcases hg x with e | e | e <;> norm_num [e]
  have e1 : ∑ x, g x * (g x ^ 2 * L x) = N * J := by
    have : ∀ x, g x * (g x ^ 2 * L x) = ∑ i, coeff g (a i) * (g x * chi (a i) x) := fun x => by
      rw [← mul_assoc, ← pow_succ', cube]
      simp only [L, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [this]
    rw [sum_comm, hJ, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    change coeff g (a i) * walsh g (a i) = _
    unfold coeff
    rw [← hN]
    field_simp
  have cs1 : (N * J) ^ 2 ≤ P * Q := by
    rw [← e1]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have cs2 : Q ^ 2 ≤ P * ∑ x, L x ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => g x ^ 2) (fun x => L x ^ 2)
    simp_rw [four] at this
    have e : ∀ x, (L x ^ 2) ^ 2 = L x ^ 4 := fun x => by ring
    simp_rw [e] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact sum_congr rfl fun x _ => by rw [mul_pow, four]
  have fm : ∑ x, L x ^ 4 ≤ 3 * N * J ^ 2 := fourth_moment h _
  have big : (N * J) ^ 4 ≤ P ^ 3 * (3 * N * J ^ 2) := by
    calc (N * J) ^ 4 = ((N * J) ^ 2) ^ 2 := by ring
      _ ≤ (P * Q) ^ 2 := pow_le_pow_left₀ (by positivity) cs1 2
      _ = P ^ 2 * Q ^ 2 := by ring
      _ ≤ P ^ 2 * (P * ∑ x, L x ^ 4) := mul_le_mul_of_nonneg_left cs2 (by positivity)
      _ ≤ P ^ 2 * (P * (3 * N * J ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fm P0) (by positivity)
      _ = _ := by ring
  rw [hp]
  rcases J0.eq_or_lt with e | Jpos
  · rw [← e, zero_pow two_ne_zero]; positivity
  have J2 : 0 < J ^ 2 := by positivity
  have big' : J ^ 2 * (N ^ 4 * J ^ 2) ≤ J ^ 2 * (3 * N * P ^ 3) := by nlinarith
  have big'' := le_of_mul_le_mul_left big' J2
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have : N ^ 4 * J ^ 2 = N * (J ^ 2 * N ^ 3) := by ring
  rw [this] at big''
  have := le_of_mul_le_mul_left (by linarith : N * (J ^ 2 * N ^ 3) ≤ N * (3 * P ^ 3)) Npos
  exact this

lemma half_cube (i : Fin l) :
    ∑ y : Cube l, (if y i = 0 then (0 : ℝ) else 1) = 2 ^ l / 2 := by
  have e : ∀ y : Cube l, (if y i = 0 then (0 : ℝ) else 1) = (1 - chi (Pi.single i 1) y) / 2 := by
    intro y
    rw [chi_coord]
    unfold sgn
    split <;> norm_num
  simp_rw [e]
  rw [← sum_div, sum_sub_distrib, sum_chi]
  have hi : (Pi.single i 1 : Cube l) ≠ 0 := by
    intro he
    simpa using congrFun he i
  rw [ite_eq_right hi]
  simp

lemma diff_values {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) (v x : Cube n) :
    diff f v x = 0 ∨ diff f v x = 1 ∨ diff f v x = -1 := by
  rcases sign x with e | e <;> rcases sign (x + v) with e' | e' <;> norm_num [diff, e, e']

lemma energy_nonneg (g : Cube n → ℝ) : 0 ≤ energy g :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Averaged form of the fourth-moment step: if every shift in `range (lin b)` changes the sign
`f` on at most an `ε` fraction of the cube, then `(∑ i, f̂(a i)²)² ≤ 12 ε³`. -/
theorem light_squares {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1)
    {a b : Fin l → Cube n} (h : Dual a b) {ε : ℝ}
    (hε : ∀ y, energy (diff f (lin b y)) ≤ ε) :
    (∑ i, coeff f (a i) ^ 2) ^ 2 ≤ 12 * ε ^ 3 := by
  have ε0 : 0 ≤ ε := (energy_nonneg _).trans (hε 0)
  set H : ℝ := ∑ i, coeff f (a i) ^ 2 with hH
  have H0 : 0 ≤ H := sum_nonneg fun i _ => sq_nonneg _
  let Jy : Cube l → ℝ := fun y => ∑ i, coeff (diff f (lin b y)) (a i) ^ 2
  have hJ (y : Cube l) : Jy y = ∑ i, coeff f (a i) ^ 2 * (if y i = 0 then (0 : ℝ) else 1) := by
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_diff, dot_lin_dual h]
    split <;> simp
  have bound (y : Cube l) : Jy y ≤ Real.sqrt (3 * ε ^ 3) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (shift_energy h _ (diff_values sign _)).trans ?_
    have := pow_le_pow_left₀ (energy_nonneg _) (hε y) 3
    linarith
  have tot : ∑ y, Jy y = 2 ^ l / 2 * H := by
    simp_rw [hJ]
    rw [sum_comm, hH, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, half_cube]
    ring
  have le : 2 ^ l / 2 * H ≤ 2 ^ l * Real.sqrt (3 * ε ^ 3) := by
    rw [← tot]
    calc ∑ y, Jy y ≤ ∑ _y : Cube l, Real.sqrt (3 * ε ^ 3) := sum_le_sum fun y _ => bound y
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube]
  have Kpos : (0 : ℝ) < 2 ^ l := by positivity
  have le' : H ≤ 2 * Real.sqrt (3 * ε ^ 3) := by
    have : 2 ^ l * (H / 2) ≤ 2 ^ l * Real.sqrt (3 * ε ^ 3) := by linarith
    have := le_of_mul_le_mul_left this Kpos
    linarith
  calc H ^ 2 ≤ (2 * Real.sqrt (3 * ε ^ 3)) ^ 2 := pow_le_pow_left₀ H0 le' 2
    _ = 4 * (3 * ε ^ 3) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    _ = _ := by ring

end
end AffineCoverRank.Dim
