import Mathlib

/-!
# Finite lemmas about covers: owners, first hits, second moments, clocks and grouping

* `owner_gap`: the weighted gap `γ = δ/2` of the owner tests (Lemma 8 of the paper).
* `local_charge`: `2^c · 4r/(δ a) ≤ 64 s² r / δ³` when `2^c a ≤ 1` and `a ≥ δ/(4s)` (Lemma 9).
* `first_hit_independent`, `mul_affine_mem_lowDeg`, `prod_affine_mem_lowDeg`, `finrank_lowDeg_le`,
  `first_hit_count`: at most `∑_{j ≤ c} C(l, j)` distinct first hits (Lemma 10(a)).
* `second_moment`, `hit_lower`, `small_owner_mass`: the second-moment step of Lemma 10(b).
* `clock_tail`, `tail_sum`: the light-literal estimate of Lemma 12 from the clock inequality.
* `dyadic_sum`, `greedy_count`: the counting in the grouping step of Theorem 3.
-/

namespace AffineCoverRank

open Finset

/-! ## Owners and their tests -/

/-- **Owner gap (Lemma 8).** Fix a sum `z`. Owner `i` has mass `a i` and contributes `e i`
representations (normalized), with `0 ≤ e i ≤ a i` and `e i ≤ c i`, where `c i` is the normalized
size of the column fiber of the whole piece `i`. If the contributions total at least `δ` and the
masses total at most one, then the kept owners (`a i ≥ δ/(4s)`, `s` the number of owners) whose
test passes (`c i ≥ δ a i / 4`) have total mass at least `δ/2`. -/
theorem owner_gap {ι : Type*} (I : Finset ι) (a e c : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (he0 : ∀ i ∈ I, 0 ≤ e i) (hea : ∀ i ∈ I, e i ≤ a i) (hec : ∀ i ∈ I, e i ≤ c i)
    (ha1 : ∑ i ∈ I, a i ≤ 1) (hsum : δ ≤ ∑ i ∈ I, e i) :
    δ / 2 ≤ ∑ i ∈ (I.filter fun i => δ / (4 * I.card) ≤ a i).filter
      (fun i => δ * a i / 4 ≤ c i), a i := by
  set K := I.filter fun i => δ / (4 * I.card) ≤ a i
  set V := K.filter fun i => δ * a i / 4 ≤ c i
  have ha0 : ∀ i ∈ I, 0 ≤ a i := fun i hi => (he0 i hi).trans (hea i hi)
  -- discarded owners
  have hdisc : ∑ i ∈ I.filter (fun i => ¬ δ / (4 * I.card) ≤ a i), e i ≤ δ / 4 := by
    calc ∑ i ∈ I.filter (fun i => ¬ δ / (4 * I.card) ≤ a i), e i
        ≤ ∑ i ∈ I.filter (fun i => ¬ δ / (4 * I.card) ≤ a i), δ / (4 * I.card) := by
          refine sum_le_sum (fun i hi => ?_)
          simp only [mem_filter, not_le] at hi
          exact (hea i hi.1).trans hi.2.le
      _ ≤ ∑ i ∈ I, δ / (4 * I.card) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ δ / 4 := by
          rw [sum_const, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos I.card with h | h
          · rw [h]; simp; positivity
          · have : (0 : ℝ) < I.card := by exact_mod_cast h
            field_simp; rfl
  -- kept owners failing their test
  have hfail : ∑ i ∈ K.filter (fun i => ¬ δ * a i / 4 ≤ c i), e i ≤ δ / 4 := by
    calc ∑ i ∈ K.filter (fun i => ¬ δ * a i / 4 ≤ c i), e i
        ≤ ∑ i ∈ K.filter (fun i => ¬ δ * a i / 4 ≤ c i), δ * a i / 4 := by
          refine sum_le_sum (fun i hi => ?_)
          simp only [mem_filter, not_le, K] at hi
          exact (hec i hi.1.1).trans hi.2.le
      _ ≤ ∑ i ∈ I, δ * a i / 4 :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
            (fun i hi _ => by have := ha0 i hi; positivity)
      _ = δ / 4 * ∑ i ∈ I, a i := by rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
      _ ≤ δ / 4 * 1 := by gcongr
      _ = δ / 4 := by ring
  have hpass : ∑ i ∈ V, e i ≤ ∑ i ∈ V, a i :=
    sum_le_sum (fun i hi => hea i (by simp only [V, K, mem_filter] at hi; exact hi.1.1))
  have hsplit1 := sum_filter_add_sum_filter_not I (fun i => δ / (4 * I.card) ≤ a i) e
  have hsplit2 := sum_filter_add_sum_filter_not K (fun i => δ * a i / 4 ≤ c i) e
  linarith

/-- **Local charge arithmetic (Lemma 9).** If a piece of codimension `c` has owner mass
`a ≥ δ/(4s)` (so `2^c a ≤ 1`), its at most `2^c` good cosets cost at most `4r/(δa)` frequencies
each, for a total of at most `64 s² r / δ³`. -/
theorem local_charge {δ a r s : ℝ} (c : ℕ) (hδ : 0 < δ) (hr : 0 ≤ r) (hs : 0 < s)
    (hc : (2 : ℝ) ^ c * a ≤ 1) (ha : δ / (4 * s) ≤ a) :
    (2 : ℝ) ^ c * (4 * r / (δ * a)) ≤ 64 * s ^ 2 * r / δ ^ 3 := by
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1 : (2 : ℝ) ^ c ≤ 1 / a := by rw [le_div_iff₀ hapos]; exact hc
  have h2 : 1 / a ≤ 4 * s / δ := by
    rw [div_le_div_iff₀ hapos hδ]; rw [div_le_iff₀ (by positivity)] at ha; linarith
  calc (2 : ℝ) ^ c * (4 * r / (δ * a)) ≤ (1 / a) * (4 * r / (δ * a)) := by gcongr
    _ = 4 * r / δ * (1 / a) ^ 2 := by field_simp
    _ ≤ 4 * r / δ * (4 * s / δ) ^ 2 := by gcongr
    _ = 64 * s ^ 2 * r / δ ^ 3 := by field_simp; ring

/-! ## First hits -/

/-- **Triangular evaluation.** Functions `P i` with witnesses `y i` such that `P i (y i) ≠ 0` and
`P i (y j) = 0` for every earlier `i < j` are linearly independent. -/
theorem first_hit_independent {K α ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (P : ι → α → K) (y : ι → α) (hdiag : ∀ i, P i (y i) ≠ 0)
    (htri : ∀ i j, i < j → P i (y j) = 0) : LinearIndependent K P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := univ.filter fun i => g i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [S, hi]⟩
  set j := S.max' hS
  have hj : g j ≠ 0 := by have := S.max'_mem hS; simpa [S] using this
  have hmax : ∀ i, j < i → g i = 0 := by
    intro i hi
    by_contra h
    have : i ∈ S := by simp [S, h]
    exact absurd (S.le_max' i this) (not_le.mpr hi)
  have heval := congrFun hg (y j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single j] at heval
  · exact mul_ne_zero hj (hdiag j) heval
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [htri i j h, mul_zero]
    · rw [hmax i h, zero_mul]
  · intro h; exact absurd (mem_univ j) h

/-- The monomial function `x ↦ ∏_{i ∈ S} x i` on `𝔽₂^l`. -/
def monomial {l : ℕ} (S : Finset (Fin l)) : (Fin l → ZMod 2) → ZMod 2 := fun x => ∏ i ∈ S, x i

/-- The span of the monomials of degree at most `c`. -/
noncomputable def lowDeg (l c : ℕ) : Submodule (ZMod 2) ((Fin l → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) ((fun S => monomial S) '' {S : Finset (Fin l) | S.card ≤ c})

lemma mul_monomial {l : ℕ} (i : Fin l) (S : Finset (Fin l)) :
    (fun x : Fin l → ZMod 2 => x i * monomial S x) = monomial (insert i S) := by
  funext x
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi, monomial, ← mul_prod_erase S _ hi, ← mul_assoc]
    have : ∀ a : ZMod 2, a * a = a := by decide
    rw [this]
  · rw [monomial, monomial, prod_insert hi]

/-- Multiplying by an affine function raises the degree bound by one. -/
theorem mul_affine_mem_lowDeg {l k : ℕ} (b : ZMod 2) (a : Fin l → ZMod 2)
    {f : (Fin l → ZMod 2) → ZMod 2} (hf : f ∈ lowDeg l k) :
    (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * f x) ∈ lowDeg l (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hS' : S.card ≤ k := hS
    have hmono : ∀ T : Finset (Fin l), T.card ≤ k + 1 → monomial T ∈ lowDeg l (k + 1) :=
      fun T hT => Submodule.subset_span ⟨T, hT, rfl⟩
    have e : (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * monomial S x) =
        b • monomial S + ∑ t, a t • monomial (insert t S) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine sum_congr rfl (fun t _ => ?_)
      rw [← mul_monomial t S, mul_assoc]
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono S (by omega)))
      (Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (hmono _ ?_)))
    exact (card_insert_le t S).trans (by omega)
  | zero =>
    have : (fun x : Fin l → ZMod 2 =>
        (b + ∑ t, a t * x t) * (0 : (Fin l → ZMod 2) → ZMod 2) x) = 0 := by
      funext x; simp
    rw [this]; exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * (f + g) x) =
        (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * f x) +
          (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * g x) := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hf hg
  | smul r f _ hf =>
    have : (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * (r • f) x) =
        r • (fun x : Fin l → ZMod 2 => (b + ∑ t, a t * x t) * f x) := by
      funext x; simp [mul_left_comm]
    rw [this]; exact Submodule.smul_mem _ _ hf

/-- A product of `k` affine functions lies in the span of monomials of degree at most `k`. -/
theorem prod_affine_mem_lowDeg {l : ℕ} (k : ℕ) (b : ℕ → ZMod 2) (a : ℕ → Fin l → ZMod 2) :
    (fun x : Fin l → ZMod 2 => ∏ j ∈ range k, (b j + ∑ t, a j t * x t)) ∈ lowDeg l k := by
  induction k with
  | zero =>
    have : (fun x : Fin l → ZMod 2 => ∏ j ∈ range 0, (b j + ∑ t, a j t * x t)) = monomial ∅ := by
      funext x; simp [monomial]
    rw [this]; exact Submodule.subset_span ⟨∅, by simp, rfl⟩
  | succ k ih =>
    have := mul_affine_mem_lowDeg (b k) (a k) ih
    have e : (fun x : Fin l → ZMod 2 => ∏ j ∈ range (k + 1), (b j + ∑ t, a j t * x t)) =
        (fun x : Fin l → ZMod 2 =>
          (b k + ∑ t, a k t * x t) * ∏ j ∈ range k, (b j + ∑ t, a j t * x t)) := by
      funext x; rw [prod_range_succ, mul_comm]
    rw [e]; exact this

lemma lowDeg_mono {l c c' : ℕ} (h : c ≤ c') : lowDeg l c ≤ lowDeg l c' :=
  Submodule.span_mono (Set.image_mono (fun _ hS => le_trans hS h))

/-- The span of monomials of degree at most `c` in `l` variables has dimension at most
`∑_{j ≤ c} C(l, j)`. -/
theorem finrank_lowDeg_le (l c : ℕ) :
    Module.finrank (ZMod 2) (lowDeg l c) ≤ ∑ j ∈ range (c + 1), l.choose j := by
  classical
  set F : Finset (Finset (Fin l)) := (range (c + 1)).biUnion fun j => powersetCard j univ
  have hF : {S : Finset (Fin l) | S.card ≤ c} = (F : Set (Finset (Fin l))) := by
    ext S; simp [F, mem_powersetCard, Nat.lt_succ_iff]
  have hspan : lowDeg l c = Submodule.span (ZMod 2) ((F.image fun S => monomial S :
      Finset _) : Set ((Fin l → ZMod 2) → ZMod 2)) := by
    rw [lowDeg, hF, coe_image]
  rw [hspan]
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ((F.image fun S => monomial S :
        Finset _) : Set ((Fin l → ZMod 2) → ZMod 2)))
      ≤ (F.image fun S => monomial S).card := finrank_span_finset_le_card _
    _ ≤ F.card := card_image_le
    _ ≤ ∑ j ∈ range (c + 1), (powersetCard j (univ : Finset (Fin l))).card := card_biUnion_le
    _ = ∑ j ∈ range (c + 1), l.choose j := by simp [card_powersetCard]

/-- **First-hit count (Lemma 10(a)).** Let the pieces be indicator functions on `𝔽₂^l`, each a
product of at most `c` affine functions (`k i ≤ c` factors), indexed by an ordered set of hit
owners, with a witness `y i` in each piece lying outside every earlier piece. Then there are at
most `∑_{j ≤ c} C(l, j)` of them. -/
theorem first_hit_count {l c : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] (k : ι → ℕ)
    (hk : ∀ i, k i ≤ c) (b : ι → ℕ → ZMod 2) (a : ι → ℕ → Fin l → ZMod 2)
    (y : ι → Fin l → ZMod 2)
    (hdiag : ∀ i, ∏ j ∈ range (k i), (b i j + ∑ t, a i j t * y i t) ≠ 0)
    (htri : ∀ i i', i < i' → ∏ j ∈ range (k i), (b i j + ∑ t, a i j t * y i' t) = 0) :
    Fintype.card ι ≤ ∑ j ∈ range (c + 1), l.choose j := by
  set P : ι → (Fin l → ZMod 2) → ZMod 2 :=
    fun i x => ∏ j ∈ range (k i), (b i j + ∑ t, a i j t * x t)
  have hind : LinearIndependent (ZMod 2) P := first_hit_independent P y hdiag htri
  have hmem : ∀ i, P i ∈ lowDeg l c := fun i =>
    lowDeg_mono (hk i) (prod_affine_mem_lowDeg (k i) (b i) (a i))
  set Q : ι → lowDeg l c := fun i => ⟨P i, hmem i⟩
  have hQ : LinearIndependent (ZMod 2) Q := by
    apply LinearIndependent.of_comp (lowDeg l c).subtype
    exact hind
  exact hQ.fintype_card_le_finrank.trans (finrank_lowDeg_le l c)

/-! ## Second moments -/

/-- **Second moment (Cauchy–Schwarz).** For weights `p ≥ 0` and `Z ≥ 0` on a finite set,
`(∑ p Z)² ≤ (∑ p Z²) · ∑_{Z > 0} p`. -/
theorem second_moment {Ω : Type*} (U : Finset Ω) (p Z : Ω → ℝ) (hp : ∀ ω ∈ U, 0 ≤ p ω)
    (hZ : ∀ ω ∈ U, 0 ≤ Z ω) :
    (∑ ω ∈ U, p ω * Z ω) ^ 2 ≤ (∑ ω ∈ U, p ω * Z ω ^ 2) * ∑ ω ∈ U.filter (fun ω => 0 < Z ω), p ω := by
  set S := U.filter fun ω => 0 < Z ω
  have h1a : ∑ ω ∈ S, p ω * Z ω = ∑ ω ∈ U, p ω * Z ω :=
    sum_filter_of_ne (fun ω hω h => lt_of_le_of_ne (hZ ω hω)
      (fun h0 => h (by rw [← h0, mul_zero])))
  have h1 : ∑ ω ∈ U, p ω * Z ω = ∑ ω ∈ S, Real.sqrt (p ω) * (Real.sqrt (p ω) * Z ω) := by
    rw [← h1a]
    refine sum_congr rfl (fun ω hω => ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (hp ω (mem_filter.mp hω).1)]
  have h2 := sum_mul_sq_le_sq_mul_sq S (fun ω => Real.sqrt (p ω)) (fun ω => Real.sqrt (p ω) * Z ω)
  have h3 : ∑ ω ∈ S, Real.sqrt (p ω) ^ 2 = ∑ ω ∈ S, p ω :=
    sum_congr rfl (fun ω hω => Real.sq_sqrt (hp ω (mem_filter.mp hω).1))
  have h4 : ∑ ω ∈ S, (Real.sqrt (p ω) * Z ω) ^ 2 ≤ ∑ ω ∈ U, p ω * Z ω ^ 2 := by
    calc ∑ ω ∈ S, (Real.sqrt (p ω) * Z ω) ^ 2 = ∑ ω ∈ S, p ω * Z ω ^ 2 :=
          sum_congr rfl (fun ω hω => by rw [mul_pow, Real.sq_sqrt (hp ω (mem_filter.mp hω).1)])
      _ ≤ ∑ ω ∈ U, p ω * Z ω ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun ω hω _ => mul_nonneg (hp ω hω) (sq_nonneg _))
  have h5 : 0 ≤ ∑ ω ∈ S, p ω := sum_nonneg (fun ω hω => hp ω (mem_filter.mp hω).1)
  rw [h1]
  calc (∑ ω ∈ S, Real.sqrt (p ω) * (Real.sqrt (p ω) * Z ω)) ^ 2
      ≤ (∑ ω ∈ S, Real.sqrt (p ω) ^ 2) * ∑ ω ∈ S, (Real.sqrt (p ω) * Z ω) ^ 2 := h2
    _ = (∑ ω ∈ S, (Real.sqrt (p ω) * Z ω) ^ 2) * ∑ ω ∈ S, p ω := by rw [h3, mul_comm]
    _ ≤ (∑ ω ∈ U, p ω * Z ω ^ 2) * ∑ ω ∈ S, p ω := by gcongr

/-- **Hit probability.** If `(M a)² ≤ (M a + M (M - 1) a²) π` (the second-moment bound for the
hit count of an owner of mass `a` under `M` pairwise independent uniform points) and
`0 < a < 1/M`, then `π ≥ M a / 2`. -/
theorem hit_lower {M a π : ℝ} (hM : 1 ≤ M) (ha : 0 < a) (haM : a * M < 1)
    (h : (M * a) ^ 2 ≤ (M * a + M * (M - 1) * a ^ 2) * π) : M * a / 2 ≤ π := by
  have hMa : 0 < M * a := by positivity
  have hden : 0 < M * a + M * (M - 1) * a ^ 2 := by nlinarith
  have hle : M * a + M * (M - 1) * a ^ 2 ≤ 2 * (M * a) := by nlinarith
  by_contra hπ
  push Not at hπ
  have hπ0 : (M * a + M * (M - 1) * a ^ 2) * π < (M * a) ^ 2 := by
    rcases le_or_gt π 0 with h0 | h0
    · nlinarith
    · calc (M * a + M * (M - 1) * a ^ 2) * π ≤ 2 * (M * a) * π := by gcongr
        _ < 2 * (M * a) * (M * a / 2) := by gcongr
        _ = (M * a) ^ 2 := by ring
  linarith

/-- **Small owners.** If each owner of mass `a i ∈ (0, 1/M)` is hit with probability
`π i ≥ M a i / 2` and the expected number of distinct hit owners is at most `Bc`, the small
owners have total mass at most `2 Bc / M`. -/
theorem small_owner_mass {ι : Type*} (I : Finset ι) (a π : ι → ℝ) {M Bc : ℝ} (hM : 0 < M)
    (_hπ0 : ∀ i ∈ I, 0 ≤ π i) (hπ : ∀ i ∈ I, M * a i / 2 ≤ π i) (hE : ∑ i ∈ I, π i ≤ Bc) :
    ∑ i ∈ I, a i ≤ 2 * Bc / M := by
  rw [le_div_iff₀ hM]
  have : ∑ i ∈ I, M * a i / 2 ≤ ∑ i ∈ I, π i := sum_le_sum hπ
  rw [← sum_div, ← mul_sum] at this
  nlinarith

/-! ## The light-literal tail -/

lemma nat_div_pow_antitone {t m : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) :
    (m : ℝ) / 2 ^ m ≤ t / 2 ^ t := by
  induction m, htm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans ht hm
    have : ((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1) ≤ m / 2 ^ m := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      push_cast
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
    exact this.trans ih

/-- **Clock tail (first part of Lemma 12).** Owners with masses `a i > 0` (total at most one, at
most `s` of them) and light counts `m i` satisfy the clock inequality
`∑ a i² 2^(m i) / (a i + m i D / s) ≤ B`. Then for every integer `t ≥ 1`,
`(∑_{m i ≥ t} a i)² ≤ B (1 + t D) / 2^t`. -/
theorem clock_tail {ι : Type*} (I : Finset ι) (a : ι → ℝ) (m : ι → ℕ) {s D B : ℝ}
    (ha : ∀ i ∈ I, 0 < a i) (ha1 : ∑ i ∈ I, a i ≤ 1) (hs : (I.card : ℝ) ≤ s) (hs0 : 0 < s)
    (hD : 0 ≤ D)
    (hclock : ∑ i ∈ I, a i ^ 2 * 2 ^ m i / (a i + m i * D / s) ≤ B) (t : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ I.filter (fun i => t ≤ m i), a i) ^ 2 ≤ B * (1 + t * D) / 2 ^ t := by
  set J := I.filter fun i => t ≤ m i
  have hg : ∀ i ∈ J, 0 < (a i + m i * D / s) / 2 ^ m i := fun i hi => by
    have := ha i (mem_filter.mp hi).1; positivity
  have hcs := sq_sum_div_le_sum_sq_div J a hg
  have hterm : ∀ i ∈ J, a i ^ 2 / ((a i + m i * D / s) / 2 ^ m i) =
      a i ^ 2 * 2 ^ m i / (a i + m i * D / s) := fun i hi => by
    have := ha i (mem_filter.mp hi).1
    field_simp
  rw [sum_congr rfl hterm] at hcs
  have hJB : ∑ i ∈ J, a i ^ 2 * 2 ^ m i / (a i + m i * D / s) ≤ B :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => by have := ha i hi; positivity)) hclock
  have hden : ∑ i ∈ J, (a i + m i * D / s) / 2 ^ m i ≤ (1 + t * D) / 2 ^ t := by
    have hA : ∑ i ∈ J, a i / 2 ^ m i ≤ 1 / 2 ^ t := by
      calc ∑ i ∈ J, a i / 2 ^ m i ≤ ∑ i ∈ J, a i / 2 ^ t := by
            refine sum_le_sum (fun i hi => ?_)
            have hai := ha i (mem_filter.mp hi).1
            have := (mem_filter.mp hi).2
            exact div_le_div_of_nonneg_left hai.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) this)
        _ = (∑ i ∈ J, a i) / 2 ^ t := by rw [sum_div]
        _ ≤ (∑ i ∈ I, a i) / 2 ^ t :=
            div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun i hi _ => (ha i hi).le)) (by positivity)
        _ ≤ 1 / 2 ^ t := by gcongr
    have hM : ∑ i ∈ J, (m i * D / s) / 2 ^ m i ≤ t * D / 2 ^ t := by
      calc ∑ i ∈ J, (m i * D / s) / 2 ^ m i = ∑ i ∈ J, D / s * ((m i : ℝ) / 2 ^ m i) :=
            sum_congr rfl (fun i _ => by ring)
        _ ≤ ∑ i ∈ J, D / s * ((t : ℝ) / 2 ^ t) := by
            refine sum_le_sum (fun i hi => ?_)
            exact mul_le_mul_of_nonneg_left (nat_div_pow_antitone ht (mem_filter.mp hi).2)
              (div_nonneg hD hs0.le)
        _ = J.card * (D / s * ((t : ℝ) / 2 ^ t)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ s * (D / s * ((t : ℝ) / 2 ^ t)) := by
            gcongr
            exact le_trans (by exact_mod_cast card_filter_le I _) hs
        _ = t * D / 2 ^ t := by field_simp
    calc ∑ i ∈ J, (a i + m i * D / s) / 2 ^ m i
        = ∑ i ∈ J, a i / 2 ^ m i + ∑ i ∈ J, (m i * D / s) / 2 ^ m i := by
          rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
      _ ≤ 1 / 2 ^ t + t * D / 2 ^ t := add_le_add hA hM
      _ = (1 + t * D) / 2 ^ t := by ring
  have hden0 : 0 ≤ ∑ i ∈ J, (a i + m i * D / s) / 2 ^ m i :=
    sum_nonneg (fun i hi => (hg i hi).le)
  rcases hden0.lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos] at hcs
    have hB0 : 0 ≤ B := le_trans (sum_nonneg (fun i hi => by
      have := ha i (mem_filter.mp hi).1; positivity)) hJB
    calc (∑ i ∈ J, a i) ^ 2 ≤ (∑ i ∈ J, a i ^ 2 * 2 ^ m i / (a i + m i * D / s)) *
          ∑ i ∈ J, (a i + m i * D / s) / 2 ^ m i := hcs
      _ ≤ B * ((1 + t * D) / 2 ^ t) := mul_le_mul hJB hden hden0 hB0
      _ = B * (1 + t * D) / 2 ^ t := by ring
  · have hJ : J = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
      have : 0 < ∑ i ∈ J, (a i + m i * D / s) / 2 ^ m i := sum_pos hg ⟨i, hi⟩
      linarith
    rw [hJ, sum_empty]
    have hB0 : 0 ≤ B := le_trans (sum_nonneg (fun i hi => by
      have := ha i hi; positivity)) hclock
    have : 0 ≤ B * (1 + t * D) / 2 ^ t := by positivity
    simpa using this

lemma one_add_sq_le (t : ℕ) : ((1 : ℝ) + t) ^ 2 ≤ 9 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> norm_num
    · have ht : (2 : ℝ) ≤ t := by exact_mod_cast h
      push_cast
      have e : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by ring
      rw [e]
      have : ((1 : ℝ) + (t + 1)) ^ 2 ≤ 2 * (1 + t) ^ 2 := by nlinarith
      linarith

/-- **Tail sum (second part of Lemma 12).** Under the hypotheses of `clock_tail`, with `B ≥ 1` and
`D ≥ 1`, `∑ a i m i ≤ ⌈2 log₂(3BD)⌉ + 6`. -/
theorem tail_sum {ι : Type*} (I : Finset ι) (a : ι → ℝ) (m : ι → ℕ) {s D B : ℝ}
    (ha : ∀ i ∈ I, 0 < a i) (ha1 : ∑ i ∈ I, a i ≤ 1) (hs : (I.card : ℝ) ≤ s) (hs0 : 0 < s)
    (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hclock : ∑ i ∈ I, a i ^ 2 * 2 ^ m i / (a i + m i * D / s) ≤ B) :
    ∑ i ∈ I, a i * m i ≤ ⌈2 * Real.logb 2 (3 * B * D)⌉₊ + 6 := by
  set t0 := ⌈2 * Real.logb 2 (3 * B * D)⌉₊
  set T := I.sup m
  set tail : ℕ → ℝ := fun t => ∑ i ∈ I.filter (fun i => t ≤ m i), a i
  -- layer-cake decomposition
  have hlayer : ∑ i ∈ I, a i * m i = ∑ t ∈ Icc 1 T, tail t := by
    have : ∀ i ∈ I, a i * m i = ∑ t ∈ Icc 1 T, if t ≤ m i then a i else 0 := by
      intro i hi
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hmT : m i ≤ T := le_sup hi
      have : (Icc 1 T).filter (fun t => t ≤ m i) = Icc 1 (m i) := by
        ext t; simp only [mem_filter, mem_Icc]; omega
      rw [this, Nat.card_Icc]; simp
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl (fun t _ => ?_)
    rw [sum_ite, sum_const_zero, add_zero]
  have htail0 : ∀ t, 0 ≤ tail t := fun t =>
    sum_nonneg (fun i hi => (ha i (mem_filter.mp hi).1).le)
  have htail1 : ∀ t, tail t ≤ 1 := fun t =>
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => (ha i hi).le)) ha1
  -- the quartic bound above `t0`
  set ρ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 4)
  have hρ0 : 0 < ρ := by positivity
  have hρ4 : ρ ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hρ67 : ρ ≤ 6 / 7 := by
    by_contra h
    push Not at h
    have : (6 / 7 : ℝ) ^ 4 < ρ ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hρ4] at this; norm_num at this
  have h3BD : (3 * B * D) ^ 2 ≤ 2 ^ t0 := by
    have hpos : 0 < 3 * B * D := by positivity
    have h1 : 2 * Real.logb 2 (3 * B * D) ≤ t0 := Nat.le_ceil _
    have : (3 * B * D) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (3 * B * D)) := by
      rw [mul_comm 2 (Real.logb _ _), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
    rw [this, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hbig : ∀ j : ℕ, 1 ≤ j → tail (t0 + j) ≤ ρ ^ j := by
    intro j hj
    have ht : 1 ≤ t0 + j := by omega
    have hct := clock_tail I a m ha ha1 hs hs0 (by linarith) hclock (t0 + j) ht
    -- tail⁴ ≤ (B(1+tD)/2^t)² ≤ (3BD)²/2^t ≤ 2^(-j)
    set t := t0 + j
    have hq : tail t ^ 4 ≤ 1 / 2 ^ j := by
      have h1 : tail t ^ 4 ≤ (B * (1 + t * D) / 2 ^ t) ^ 2 := by
        rw [show tail t ^ 4 = (tail t ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hct 2
      have h2 : (B * (1 + t * D)) ^ 2 ≤ (3 * B * D) ^ 2 * 2 ^ t := by
        have e1 : B * (1 + t * D) ≤ B * D * (1 + t) := by nlinarith
        have e2 := one_add_sq_le t
        have e3 : (B * (1 + t * D)) ^ 2 ≤ (B * D * (1 + t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) e1 2
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) t]
      have h4 : (B * (1 + t * D) / 2 ^ t) ^ 2 ≤ 1 / 2 ^ j := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ^ t = 2 ^ t0 * 2 ^ j := by rw [← pow_add]
        calc (B * (1 + t * D)) ^ 2 * 2 ^ j ≤ (3 * B * D) ^ 2 * 2 ^ t * 2 ^ j := by gcongr
          _ ≤ 2 ^ t0 * 2 ^ t * 2 ^ j := by gcongr
          _ = 1 * ((2 : ℝ) ^ t) ^ 2 := by rw [this]; ring
      linarith
    by_contra h
    push Not at h
    have : (ρ ^ j) ^ 4 < tail t ^ 4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← pow_mul, mul_comm, pow_mul, hρ4, one_div_pow] at this
    linarith
  -- sum the two ranges
  rw [hlayer]
  have hsplit : ∑ t ∈ Icc 1 T, tail t ≤
      ∑ t ∈ Icc 1 t0, (1 : ℝ) + ∑ j ∈ range T, ρ ^ (j + 1) := by
    have hdec : ∑ t ∈ Icc 1 T, tail t =
        ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ t0), tail t +
          ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ t0), tail t :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hA : ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ t0), tail t ≤ ∑ t ∈ Icc 1 t0, (1 : ℝ) := by
      calc ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ t0), tail t
          ≤ ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ t0), (1 : ℝ) := sum_le_sum (fun t _ => htail1 t)
        _ ≤ ∑ t ∈ Icc 1 t0, (1 : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by norm_num)
            intro t ht; simp only [mem_filter, mem_Icc] at ht ⊢; omega
    have hB' : ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ t0), tail t ≤
        ∑ j ∈ range T, ρ ^ (j + 1) := by
      calc ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ t0), tail t
          ≤ ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ t0), ρ ^ (t - t0) := by
            refine sum_le_sum (fun t ht => ?_)
            simp only [mem_filter, mem_Icc, not_le] at ht
            have := hbig (t - t0) (by omega)
            rwa [show t0 + (t - t0) = t by omega] at this
        _ ≤ ∑ t ∈ Ico (t0 + 1) (t0 + 1 + T), ρ ^ (t - t0) := by
            apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
            intro t ht
            simp only [mem_filter, mem_Icc, not_le, mem_Ico] at ht ⊢
            omega
        _ = ∑ j ∈ range T, ρ ^ (j + 1) := by
            rw [sum_Ico_eq_sum_range, show t0 + 1 + T - (t0 + 1) = T by omega]
            exact sum_congr rfl (fun j _ => by congr 1; omega)
    rw [hdec]; exact add_le_add hA hB'
  have hgeom : ∑ j ∈ range T, ρ ^ (j + 1) ≤ 6 := by
    have hρ1 : ρ < 1 := by linarith
    have e : ∑ j ∈ range T, ρ ^ (j + 1) = ρ * ((1 - ρ ^ T) / (1 - ρ)) := by
      rw [show ∑ j ∈ range T, ρ ^ (j + 1) = ρ * ∑ j ∈ range T, ρ ^ j by
        rw [mul_sum]; exact sum_congr rfl (fun j _ => by ring)]
      rw [geom_sum_eq hρ1.ne]
      congr 1
      have h1' : ρ - 1 ≠ 0 := by linarith
      have h2' : 1 - ρ ≠ 0 := by linarith
      rw [div_eq_div_iff h1' h2']; ring
    rw [e]
    have h1 : (1 - ρ ^ T) / (1 - ρ) ≤ 1 / (1 - ρ) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le T]) (by linarith)
    have h2 : ρ * (1 / (1 - ρ)) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc ρ * ((1 - ρ ^ T) / (1 - ρ)) ≤ ρ * (1 / (1 - ρ)) := by gcongr
      _ ≤ 6 := h2
  have hcount : ∑ t ∈ Icc 1 t0, (1 : ℝ) = t0 := by simp
  linarith

/-! ## Grouping -/

/-- **Dyadic weights.** `∑_{j < J} (L + 2(j + 1)) / 2^j ≤ 2L + 8` for `L ≥ 0`. -/
theorem dyadic_sum (L : ℝ) (hL : 0 ≤ L) (J : ℕ) :
    ∑ j ∈ range J, (L + 2 * (j + 1)) / 2 ^ j ≤ 2 * L + 8 := by
  have key : ∀ J : ℕ, ∑ j ∈ range J, (L + 2 * (j + 1)) / 2 ^ j =
      2 * L + 8 - (2 * L + 4 * J + 8) / 2 ^ J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, ih, pow_succ]
      field_simp
      push_cast
      ring
  rw [key]
  have : 0 ≤ (2 * L + 4 * J + 8) / 2 ^ J := by positivity
  linarith

lemma sum_range_pairs (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n), g i = ∑ k ∈ range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- **Greedy groups.** If `G` groups have nonnegative weights `g i`, the weights of any two
consecutive groups add up to more than `cap > 0`, and the total weight is at most `Λ`, then
`G ≤ 1 + 2Λ/cap`. -/
theorem greedy_count (g : ℕ → ℝ) (G : ℕ) {cap Λ : ℝ} (hcap : 0 < cap)
    (hg : ∀ i < G, 0 ≤ g i) (hpair : ∀ i, i + 1 < G → cap < g i + g (i + 1))
    (htot : ∑ i ∈ range G, g i ≤ Λ) : (G : ℝ) ≤ 1 + 2 * Λ / cap := by
  set n := G / 2
  have hn : 2 * n ≤ G := Nat.mul_div_le G 2
  have hpairs : (n : ℝ) * cap ≤ ∑ i ∈ range G, g i := by
    calc (n : ℝ) * cap = ∑ k ∈ range n, cap := by simp
      _ ≤ ∑ k ∈ range n, (g (2 * k) + g (2 * k + 1)) := by
          refine sum_le_sum (fun k hk => ?_)
          have := mem_range.mp hk
          exact (hpair (2 * k) (by omega)).le
      _ = ∑ i ∈ range (2 * n), g i := (sum_range_pairs g n).symm
      _ ≤ ∑ i ∈ range G, g i :=
          sum_le_sum_of_subset_of_nonneg (range_mono hn)
            (fun i hi _ => hg i (mem_range.mp hi))
  have hG : (G : ℝ) ≤ 2 * n + 1 := by
    have : G ≤ 2 * n + 1 := by omega
    exact_mod_cast this
  have : (n : ℝ) ≤ Λ / cap := by rw [le_div_iff₀ hcap]; linarith
  have e : 2 * Λ / cap = 2 * (Λ / cap) := by ring
  linarith

end AffineCoverRank
