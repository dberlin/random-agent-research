module

public import Basic

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped ComplexConjugate RealInnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    {U P : Type} [Fintype U] [Fintype P]

abbrev Word (A : I → Type) := ∀ i, A i

def law (w : ∀ i, A i → ℝ) (x : Word A) := ∏ i, w i (x i)

def pin (S : Finset I) (x y : Word A) : Word A := fun i => if i ∈ S then x i else y i

/-- Arbitrarily many local factors; multiplying does not union their scopes. -/
inductive Factors (A : I → Type) (d : ℕ) : (Word A → ℂ) → Prop
  | table (s : Finset I) (f : Word A → ℂ) (size : s.card ≤ d)
      (bound : ∀ x, ‖f x‖ ≤ 1) (locality : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
      Factors A d f
  | mul {f g} : Factors A d f → Factors A d g → Factors A d (fun x => f x * g x)

variable {d : ℕ} {F : Word A → ℂ}

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] in
lemma Factors.one : Factors A d (fun _ => 1) :=
  .table ∅ _ (by simp) (by simp) (by simp)

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] in
lemma Factors.bound (h : Factors A d F) (x : Word A) : ‖F x‖ ≤ 1 := by
  induction h with
  | table _ _ _ b _ => exact b x
  | mul _ _ ih jh => rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) jh).trans ih

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] in
lemma Factors.constant (h : Factors A 0 F) (x y : Word A) : F x = F y := by
  induction h with
  | table s _ n _ l =>
    have : s = ∅ := by simpa using n
    exact l x y (by simp [this])
  | mul _ _ ih jh => simp only [ih, jh]

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] in
lemma Factors.conjugate (h : Factors A d F) : Factors A d (fun x => conj (F x)) := by
  induction h with
  | table s _ n b l =>
    exact .table s _ n (by simpa using b) (fun x y h => congrArg _ (l x y h))
  | mul _ _ ih jh => simp only [map_mul]; exact ih.mul jh

omit [Fintype I] [(i : I) → Fintype (A i)] in
/-- Unread-only factors are shared, not divided out. -/
theorem Factors.split (h : Factors A (d + 1) F) (S : Finset I) :
    ∃ (f : Word A → Word A → ℂ) (g : Word A → ℂ),
      (∀ x, Factors A d (f x)) ∧ (∀ y, ‖g y‖ ≤ 1) ∧ ∀ x y, F (pin S x y) = f x y * g y := by
  induction h with
  | table s t n b l =>
    by_cases e : Disjoint s S
    · refine ⟨fun _ _ => 1, t, fun _ => .one, b, fun x y => ?_⟩
      rw [one_mul]; exact l _ _ fun i hi => by simp [pin, disjoint_left.mp e hi]
    obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp e
    refine ⟨fun x y => t (pin S x y), fun _ => 1, fun x => ?_, by simp, by simp⟩
    refine .table (s.erase i) _ (by rw [card_erase_of_mem hi]; omega) (fun _ => b _) ?_
    intro y z hy
    apply l
    intro j hjs
    by_cases h : j ∈ S
    · simp [pin, h]
    · simp [pin, h, hy j (mem_erase.mpr ⟨by rintro rfl; contradiction, hjs⟩)]
  | mul _ _ ih jh =>
    obtain ⟨f,g,hf,hg,e⟩ := ih
    obtain ⟨a,b,ha,hb,q⟩ := jh
    refine ⟨fun x y => f x y * a x y, fun y => g y * b y, fun x => (hf x).mul (ha x), ?_, ?_⟩
    · intro y; rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hb y)).trans (hg y)
    · intro x y; simp only [e,q]; ring

def uniform (m : ℕ) (_ : Fin m) : ℝ := (m : ℝ)⁻¹

lemma uniform_mass {m : ℕ} (hm : 0 < m) : ∑ i, uniform m i = 1 := by
  simp [uniform, mul_inv_cancel₀ (show (m : ℝ) ≠ 0 by positivity)]

lemma realize_counts {m : ℕ} (c : P → ℕ) (h : ∑ p, c p = m) :
    ∃ D : Fin m → P, ∀ z : P → ℂ, mix (uniform m) (fun i => z (D i)) = mix (empirical c m) z := by
  let e := (Fintype.equivFinOfCardEq (α := Σ p, Fin (c p)) (n := m) (by simp [h])).symm
  refine ⟨fun i => (e i).1, fun z => ?_⟩
  unfold mix uniform
  rw [e.sum_comp (fun p => (m : ℝ)⁻¹ • z p.1), Fintype.sum_sigma]
  simp [empirical, div_eq_mul_inv, mul_smul]

lemma law_mass {w : ∀ i, A i → ℝ} (h : ∀ i, ∑ a, w i a = 1) : ∑ x, law w x = 1 := by
  unfold law
  rw [← Fintype.prod_sum]; simp [h]

/-- A fresh symbol can replace its coordinate in an independent word. -/
lemma refresh {w : ∀ i, A i → ℝ} (h : ∀ i, ∑ a, w i a = 1) (i : I) (z : Word A → ℂ) :
    mix (w i) (fun a => mix (law w) (fun y => z (Function.update y i a))) = mix (law w) z := by
  let swap := fun p : A i × Word A => (p.2 i, Function.update p.2 i p.1)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  let r := fun p : A i × Word A => (w i p.1 * law w p.2) • z p.2
  have eq (a : A i) (y : Word A) : w i a * law w y = w i (y i) * law w (Function.update y i a) := by
    unfold law
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => w j (Function.update y i a j)) (mem_univ i), Function.update_self, mul_left_comm]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have t := Equiv.sum_comp inv.toPerm r
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at t
  change (∑ a, ∑ y, r (swap (a,y))) = _ at t
  simp only [r, swap, ← eq] at t
  simp only [mul_smul, ← smul_sum, ← sum_smul, h, one_smul] at t
  exact t

def trials (I U : Type) [Fintype I] [Fintype U] (ρ : ℝ) :=
  ⌈4 * (Fintype.card U : ℝ) * (max 1 (Fintype.card I) : ℝ) ^ 2 / ρ ^ 2⌉₊

omit [DecidableEq I] in
lemma trials_pos [Nonempty U] (hρ : 0 < ρ) : 0 < trials I U ρ := by
  have : 0 < Fintype.card U := Fintype.card_pos
  unfold trials
  positivity

def entry (T : P → P → U → ℂ) (p q : P) : ℝ :=
  (∑ u, (T p q u).re) / Fintype.card U

omit [Fintype P] in
lemma entry_error [Nonempty U] (μ : Word A → ℝ) (f : P → U → Word A → ℂ)
    (T : P → P → U → ℂ) {γ : ℝ}
    (he : ∀ p q u, ‖T p q u - mix μ (fun y => f q u y * conj (f p u y))‖ ≤ γ)
    (p q : P) : |entry T p q - gram μ f p q| ≤ γ := by
  let E := fun u => mix μ (fun y => f q u y * conj (f p u y))
  have eq : gram μ f p q = (∑ u, (E u).re) / Fintype.card U := by
    simp only [gram, E, mix, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      real_inner_eq_re_inner ℂ, RCLike.inner_apply, sum_div, div_mul_eq_mul_div]
    simp [RCLike.re_to_complex]
  rw [eq, entry, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card U) : 0 ≤ (_ : ℝ)), ← sum_sub_distrib]
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hu).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : U, γ := sum_le_sum fun u _ => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (he p q u)
    _ = _ := by simp [mul_comm]

variable [∀ i, Nonempty (A i)] [Nonempty U]

def hybrid {m : ℕ} (w : ∀ i, A i → ℝ) (S : Finset I) (D : Fin m → Word A)
    (z : Word A → ℂ) :=
  mix (uniform m) (fun j => mix (law w) (fun y => z (pin S (D j) y)))

omit [∀ (i : I), Nonempty (A i)] in
lemma candidate_hybrid {w : ∀ i, A i → ℝ} (h : ∀ i, ∑ a, w i a = 1)
    {S : Finset I} {i : I} (hi : i ∉ S) {m : ℕ} (D : Fin m → Word A) (z : Word A → ℂ) :
    mix (fun p : Fin m × A i => uniform m p.1 * w i p.2)
      (fun p => mix (law w) (fun y => z (pin (insert i S) (Function.update (D p.1) i p.2) y))) =
    hybrid w S D z := by
  unfold hybrid
  unfold mix
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have e (a : A i) (y : Word A) :
      pin (insert i S) (Function.update (D j) i a) y = pin S (D j) (Function.update y i a) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [pin, hi]
    · simp [pin, hk]
  simp only [e, mul_smul, ← smul_sum]
  exact congrArg (fun t : ℂ => uniform m j • t) (refresh h i (fun y => z (pin S (D j) y)))

/-- One recursive level. The estimator argument is used only on products of
strictly smaller scope, including the conjugated second copy. -/
theorem prefix_compress {w : ∀ i, A i → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    (h : ∀ i, ∑ a, w i a = 1) {m : ℕ} (hm : 0 < m) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2)
    (estimate : ∀ z : Word A → ℂ, Factors A d z → {t : ℂ // ‖t - mix (law w) z‖ ≤ γ})
    (tests : U → Word A → ℂ) (ht : ∀ u, Factors A (d+1) (tests u)) (S : Finset I) :
    ∃ D : Fin m → Word A, ∀ u, ‖hybrid w S D (tests u) - mix (law w) (tests u)‖ ≤ S.card * δ := by
  classical
  have hμ (y : Word A) : 0 ≤ law w y := prod_nonneg (fun i _ => hw i _)
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary _, fun u => ?_⟩
    have e (x y : Word A) : pin ∅ x y = y := by ext; simp [pin]
    simp only [hybrid, e]
    unfold mix
    rw [← sum_smul, uniform_mass hm, one_smul]; simp
  | @insert i S hi ih =>
    obtain ⟨D, hD⟩ := ih
    let : NeZero m := ⟨hm.ne'⟩
    let C := Fin m × A i
    let x := fun p : C => Function.update (D p.1) i p.2
    let W := fun p : C => uniform m p.1 * w i p.2
    have hW (p : C) : 0 ≤ W p := mul_nonneg (by unfold uniform; positivity) (hw _ _)
    have mass : ∑ p, W p = 1 := by
      unfold W C
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, h, mul_one, uniform_mass hm]
    choose f g hf hg eq using fun u => (ht u).split (insert i S)
    let V := fun (p : C) (u : U) => f u (x p)
    let T := fun p q u => estimate _ ((hf u (x q)).mul (hf u (x p)).conjugate)
    have he := entry_error (law w) V (fun p q u => (T p q u).val) (γ := γ)
      (fun p q u => (T p q u).property)
    obtain ⟨c, _, hc, good⟩ := simultaneous_compression hW mass hμ (law_mass h)
      (fun p u y => (hf u (x p)).bound y) hγ he hm hδ size prec
    obtain ⟨J, hJ⟩ := realize_counts c hc
    refine ⟨fun j => x (J j), fun u => ?_⟩
    have step := good u (g u) (hg u)
    have rewriteTest (p : C) (y : Word A) :
        f u (x p) y * g u y = tests u (pin (insert i S) (x p) y) := (eq u _ _).symm
    simp only [rewriteTest, ← hJ] at step
    rw [show mix W (fun p => mix (law w) (fun y => tests u (pin (insert i S) (x p) y))) =
        hybrid w S D (tests u) from candidate_hybrid h hi D _] at step
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (hybrid w S D (tests u)) _).trans
      (add_le_add step (hD u))

lemma mix_const {w : P → ℝ} (h : ∑ p, w p = 1) (z : ℂ) :
    mix w (fun _ => z) = z := by rw [mix, ← sum_smul, h, one_smul]

/-- Theorem 3, finite accuracy and exact list length. Alphabet types consist
of supported symbols. Children can keep all coordinates: the pinned coordinates
are dummy inputs to each restricted product. -/
theorem recursive_compression {w : ∀ i, A i → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    (h : ∀ i, ∑ a, w i a = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (tests : U → Word A → ℂ) (ht : ∀ u, Factors A d (tests u)) :
    ∃ D : Fin (trials I U ρ) → Word A, ∀ u,
      ‖mix (uniform _) (fun j => tests u (D j)) - mix (law w) (tests u)‖ ≤ ρ := by
  classical
  induction d generalizing U ρ with
  | zero =>
    let x : Word A := Classical.arbitrary _
    refine ⟨fun _ => x, fun u => ?_⟩
    have e : tests u = fun _ => tests u x := funext fun y => (ht u).constant y x
    rw [e, mix_const (uniform_mass (trials_pos hρ)), mix_const (law_mass h)]
    simpa using hρ.le
  | succ d ih =>
    let V := max 1 (Fintype.card I : ℝ)
    let δ := ρ / V
    let γ := δ ^ 2 / (16 * Fintype.card U)
    have hv : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd : 0 < δ := div_pos hρ hv
    have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
    have hg : 0 < γ := by unfold γ; positivity
    have size : 4 * (Fintype.card U : ℝ) ≤ trials I U ρ * δ ^ 2 := by
      rw [show δ ^ 2 = ρ ^ 2 / V ^ 2 by rw [show δ = ρ / V from rfl, div_pow],
        ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact (div_le_iff₀ (by positivity : 0 < ρ ^ 2)).mp (Nat.le_ceil _)
    have prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2 := by
      unfold γ; exact le_of_eq (mul_div_cancel₀ _ (by positivity))
    let child (z : Word A → ℂ) (hz : Factors A d z) :=
      ih γ hg (fun _ : Unit => z) (fun _ => hz)
    let estimate (z : Word A → ℂ) (hz : Factors A d z) :
        {t : ℂ // ‖t - mix (law w) z‖ ≤ γ} :=
      ⟨mix (uniform _) (fun j => z ((child z hz).choose j)), (child z hz).choose_spec ()⟩
    obtain ⟨D, good⟩ := prefix_compress hw h (trials_pos hρ) hg.le hd.le size prec
      estimate tests ht univ
    refine ⟨D, fun u => ?_⟩
    have e (x y : Word A) : pin univ x y = x := by ext; simp [pin]
    have t := good u
    simp only [hybrid, e, mix_const (law_mass h), card_univ] at t
    exact t.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 _) hd.le).trans
      (le_of_eq (mul_div_cancel₀ ρ hv.ne')))

open scoped Classical

/-- Evaluate the actual answer on the output, rather than the linear combination. -/
def outputLaw {m : ℕ} (D : Fin m → Word A) (x : Word A) : ℝ :=
  ∑ j, if D j = x then uniform m j else 0

omit [∀ (i : I), Nonempty (A i)] in
lemma outputLaw_mix {m : ℕ} (D : Fin m → Word A) (z : Word A → ℂ) :
    mix (outputLaw D) z = mix (uniform m) (fun j => z (D j)) := by
  simp only [outputLaw, mix, sum_smul]
  rw [sum_comm]
  simp [ite_smul]

omit [∀ (i : I), Nonempty (A i)] in
lemma outputLaw_mass {m : ℕ} (D : Fin m → Word A) (hm : 0 < m) :
    ∑ x, outputLaw D x = 1 := by
  unfold outputLaw
  rw [sum_comm]; simpa using uniform_mass hm

omit [∀ (i : I), Nonempty (A i)] in
omit [Nonempty U] in
/-- The panel estimate holds for any supplied list with the required test accuracy. -/
theorem joint_for_list {w : ∀ i, A i → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    (h : ∀ i, ∑ a, w i a = 1) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (tests : U → Word A → ℂ) {m : ℕ} (hm : 0 < m) (D : Fin m → Word A)
    (good : ∀ u, ‖mix (uniform m) (fun j => tests u (D j)) - mix (law w) (tests u)‖ ≤ ε / (4 * B))
    {Ω : Type} (answers : Word A → Ω)
    (panel : ∀ event : Ω → Bool, ∃ a : U → ℂ, (∑ u, ‖a u‖) ≤ B ∧
      ∀ x, ‖(if event (answers x) then (1 : ℂ) else 0) - ∑ u, a u * tests u x‖ ≤ ε / 4)
    (event : Ω → Bool) :
    ‖mix (uniform _) (fun j => if event (answers (D j)) then 1 else 0) -
      mix (law w) (fun x => if event (answers x) then 1 else 0)‖ ≤ 3 * ε / 4 := by
  have hp : 0 < ε / (4 * B) := by positivity
  obtain ⟨a, ha, he⟩ := panel event
  have hn (x : Word A) : 0 ≤ outputLaw D x := by
    refine sum_nonneg fun j _ => ?_
    split <;> simp [uniform]
  have err := expansion_transfer (w := law w) (w' := outputLaw D) (F := tests)
    (fun x => prod_nonneg fun i _ => hw i _) (law_mass h) hn
    (outputLaw_mass D hm) hp.le ha he (fun u => by rw [outputLaw_mix]; exact good u)
  rw [outputLaw_mix, show B * (ε / (4 * B)) = ε / 4 by field_simp] at err
  exact err.trans (by linarith)

/-- One list for the entire class of events. `panel` is the pointwise panel
specification; there is no assumption on empirical means or Gram errors. -/
theorem joint_counting {w : ∀ i, A i → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    (h : ∀ i, ∑ a, w i a = 1) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (tests : U → Word A → ℂ) (ht : ∀ u, Factors A d (tests u))
    {Ω : Type} (answers : Word A → Ω)
    (panel : ∀ event : Ω → Bool, ∃ a : U → ℂ, (∑ u, ‖a u‖) ≤ B ∧
      ∀ x, ‖(if event (answers x) then (1 : ℂ) else 0) - ∑ u, a u * tests u x‖ ≤ ε / 4) :
    ∃ D : Fin (trials I U (ε / (4 * B))) → Word A, ∀ event : Ω → Bool,
      ‖mix (uniform _) (fun j => if event (answers (D j)) then 1 else 0) -
        mix (law w) (fun x => if event (answers x) then 1 else 0)‖ ≤ 3 * ε / 4 := by
  have hp : 0 < ε / (4 * B) := by positivity
  obtain ⟨D, good⟩ := recursive_compression hw h _ hp tests ht
  exact ⟨D, joint_for_list hw h hε hB tests (trials_pos hp) D good answers panel⟩

/-- Number of invocations including the root, forming the entire matrix rather
than one triangle. The child uses one component and the original product law. -/
def calls (A : I → Type) [∀ i, Fintype (A i)] (U : Type) [Fintype U] (ρ : ℝ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let γ := (ρ / max 1 (Fintype.card I : ℝ)) ^ 2 / (16 * Fintype.card U)
    1 + (∑ i, (trials I U ρ * Fintype.card (A i)) ^ 2 * Fintype.card U) * calls A Unit γ d

omit [DecidableEq I] in
/-- A polynomial base is squared, not raised to a higher power, on descent.
`M` bounds all alphabet sizes. This counts invocations, not bit operations. -/
theorem calls_bound (d : ℕ) {ρ M : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (hm : 1 ≤ M) (ha : ∀ i, (Fintype.card (A i) : ℝ) ≤ M) :
    (calls A U ρ d : ℝ) ≤
      (16 * Fintype.card U * (max 1 (Fintype.card I : ℝ)) ^ 2 * M / ρ) ^ (9 * (2 ^ d - 1)) := by
  induction d generalizing U ρ with
  | zero => simp [calls]
  | succ d ih =>
    let V := max 1 (Fintype.card I : ℝ)
    let H : ℝ := Fintype.card U
    let R := 16 * H * V ^ 2 * M / ρ
    let γ := (ρ / V) ^ 2 / (16 * H)
    have hv : 1 ≤ V := le_max_left _ _
    have hu : 1 ≤ H := by unfold H; exact_mod_cast (show 1 ≤ Fintype.card U from Fintype.card_pos)
    have v2 : V ≤ V ^ 2 := by nlinarith
    have b : 16 * H * V ^ 2 * M ≤ R := le_div_self (by positivity) hρ hr
    have b1 : 16 * H * V ^ 2 ≤ R := (le_mul_of_one_le_right (by positivity) hm).trans b
    have b2 : 16 * H ≤ R := (le_mul_of_one_le_right (by positivity) (hv.trans v2)).trans b1
    have br : 2 ≤ R := by linarith
    have bv : V ≤ R := v2.trans ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 16 * H)).trans b1)
    have bm : M ≤ R := (le_mul_of_one_le_left (by positivity) (by nlinarith : 1 ≤ 16 * H * V ^ 2)).trans b
    have hg : 0 < γ := by unfold γ; positivity
    have hg1 : γ ≤ 1 := div_le_one_of_le₀
      ((pow_le_one₀ (by positivity : 0 ≤ ρ / V) (div_le_one_of_le₀ (hr.trans hv) (by positivity))).trans
        (by linarith)) (by positivity)
    have child := ih (U := Unit) hg hg1
    have scale : 16 * (Fintype.card Unit : ℝ) * V ^ 2 * M / γ ≤ R ^ 2 := by
      simp only [Fintype.card_unit, Nat.cast_one, mul_one]
      calc
        _ = (16 * V ^ 2 * M / ρ) * (16 * H * V ^ 2 / ρ) := by
          unfold γ; field_simp
        _ ≤ R * R := mul_le_mul
          (div_le_div_of_nonneg_right (by gcongr; nlinarith) hρ.le)
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm) hρ.le)
          (by positivity) (by positivity)
        _ = _ := by ring
    have nt : (trials I U ρ : ℝ) ≤ R ^ 2 := by
      have base : 16 * H * V ^ 2 / ρ ≤ R :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm) hρ.le
      have ir : 1 / ρ ≤ R := (div_le_div_of_nonneg_right (by nlinarith) hρ.le).trans base
      have t := mul_le_mul base ir (by positivity) (by positivity)
      have e : 4 * H * V ^ 2 / ρ ^ 2 = (16 * H * V ^ 2 / ρ) * (1 / ρ) / 4 := by field_simp; ring
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * H * V ^ 2 / ρ ^ 2)).le.trans ?_
      rw [e]; nlinarith
    have fan : (∑ i, ((trials I U ρ : ℝ) * Fintype.card (A i)) ^ 2 * H) ≤ R ^ 8 := by
      calc
        _ ≤ ∑ _ : I, (R ^ 2 * R) ^ 2 * R := by
          refine sum_le_sum fun i _ => ?_
          have ai := (ha i).trans bm
          have hR : H ≤ R := by linarith
          gcongr
        _ = (Fintype.card I : ℝ) * ((R ^ 2 * R) ^ 2 * R) := by simp
        _ ≤ R * ((R ^ 2 * R) ^ 2 * R) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans bv) (by positivity)
        _ = _ := by ring
    let n := 9 * (2 ^ d - 1)
    have p : 9 * (2 ^ (d+1) - 1) = 9 + 2 * n := by
      have : 0 < 2 ^ d := by positivity
      unfold n; rw [pow_succ]; omega
    rw [calls, p]
    push_cast
    have cc : (calls A Unit γ d : ℝ) ≤ (R ^ 2) ^ n :=
      child.trans (pow_le_pow_left₀ (by positivity) scale _)
    change 1 + _ * (calls A Unit γ d : ℝ) ≤ R ^ (9 + 2 * n)
    rw [pow_add, pow_mul]
    have big : 1 ≤ (R ^ 2) ^ n := one_le_pow₀ (one_le_pow₀ (by linarith : 1 ≤ R))
    have gap : 1 + R ^ 8 ≤ R ^ 9 := by
      rw [show R ^ 9 = R ^ 8 * R by ring]
      nlinarith [one_le_pow₀ (n := 8) (by linarith : 1 ≤ R)]
    exact (add_le_add big (mul_le_mul fan cc (by positivity) (by positivity))).trans
      (by rw [← one_add_mul]; exact mul_le_mul_of_nonneg_right gap (by positivity))

end
end ThresholdCounting
