module

public import Mathlib

@[expose] public section

namespace AffineMemory

open Finset
noncomputable section

variable {ι : Type*} {N : ℕ}

/-- Mean of a real statistic on a finite flag. -/
def flagMean [Fintype ι] (μ f : ι → ℝ) : ℝ := ∑ x, μ x * f x

/-- The law of the flag entries selected in the `N` cells. -/
def flagEmpirical [DecidableEq ι] (v : Fin N → ι) (x : ι) : ℝ :=
  (∑ i, if v i = x then (1 : ℝ) else 0) / N

section Ordered
variable [LinearOrder ι] [Fintype ι]

theorem flagEmpirical_law (hN : 0 < N) (v : Fin N → ι) :
    (∀ x, 0 ≤ flagEmpirical v x) ∧ (∑ x, flagEmpirical v x) = 1 ∧
    ∀ x, ∃ n : ℕ, (N : ℝ) * flagEmpirical v x = n := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · unfold flagEmpirical
    rw [sum_boole]
    positivity
  · unfold flagEmpirical
    rw [← sum_div, sum_comm]
    simp [hn]
  · exact ⟨#{i | v i = x}, by rw [flagEmpirical, sum_boole, mul_div_cancel₀ _ hn]⟩

theorem flagEmpirical_mean (v : Fin N → ι) (f : ι → ℝ) :
    flagMean (flagEmpirical v) f = (∑ i, f (v i)) / N := by
  unfold flagMean flagEmpirical
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp

omit [Fintype ι] in
private theorem sum_increments (A : Finset ι) (w : ι → ℝ) (F : ℝ → ℝ) :
    (∑ x ∈ A, (F ((∑ y ∈ A with y < x, w y) + w x) - F (∑ y ∈ A with y < x, w y))) =
      F (∑ y ∈ A, w y) - F 0 := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A hmax ih =>
    have ha : a ∉ A := fun h => (lt_irrefl a) (hmax a h)
    rw [sum_insert ha, sum_insert ha]
    have he : {y ∈ insert a A | y < a} = A := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem hmax]
    rw [he, add_comm (w a)]
    have he' (x) (hx : x ∈ A) : {y ∈ insert a A | y < x} = {y ∈ A | y < x} := by
      rw [filter_insert, ite_eq_right (not_lt_of_ge (hmax x hx).le)]
    have hsum : (∑ x ∈ A, (F ((∑ y ∈ insert a A with y < x, w y) + w x) -
        F (∑ y ∈ insert a A with y < x, w y))) = F (∑ y ∈ A, w y) - F 0 := by
      refine Eq.trans (sum_congr rfl ?_) ih
      intro x hx
      rw [he' x hx]
    rw [hsum]
    ring

/-- Left end of atom `x` on the interval `[0,N]`, in units of one sampling cell. -/
def flagStart (N : ℕ) (μ : ι → ℝ) (x : ι) : ℝ :=
  ∑ y with y < x, (N : ℝ) * μ y

/-- Length of the overlap between the unit cell `i` and atom `x`. -/
def flagOverlap (μ : ι → ℝ) (i : Fin N) (x : ι) : ℝ :=
  let clip := fun z : ℝ => min z ((i.val : ℝ) + 1) - min z (i.val : ℝ)
  clip (flagStart N μ x + N * μ x) - clip (flagStart N μ x)

private theorem start_le (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (x : ι) (A : Finset ι)
    (hA : ∀ y, y ≤ x → y ∈ A) :
    flagStart N μ x + N * μ x ≤ ∑ y ∈ A, (N : ℝ) * μ y := by
  unfold flagStart
  rw [add_comm, ← sum_insert (f := fun y => (N : ℝ) * μ y)
    (show x ∉ (univ.filter fun y => y < x) by simp)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hA _ le_rfl
    · exact hA _ (mem_filter.mp hz).2.le
  · exact fun y _ _ => mul_nonneg (by positivity) (hμ y)

theorem flagOverlap_rows (μ : ι → ℝ) (h1 : ∑ x, μ x = 1) (i : Fin N) :
    ∑ x, flagOverlap μ i x = 1 := by
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hi0 : 0 ≤ (i.val : ℝ) := by positivity
  refine (sum_increments univ (fun y => (N : ℝ) * μ y)
    (fun z => min z ((i.val : ℝ) + 1) - min z (i.val : ℝ))).trans ?_
  rw [← mul_sum, h1, mul_one, min_eq_right hi,
    min_eq_right (show (i.val : ℝ) ≤ N by linarith), min_eq_left (by linarith : (0 : ℝ) ≤ i.val + 1),
    min_eq_left hi0]
  ring

theorem flagOverlap_cols (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (x : ι) :
    ∑ i : Fin N, flagOverlap μ i x = N * μ x := by
  have telescope (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ N) :
      ∑ i : Fin N, (min z ((i.val : ℝ) + 1) - min z (i.val : ℝ)) = z := by
    let f (i : ℕ) := min z (i : ℝ)
    simpa [f, min_eq_left hz', min_eq_right hz] using
      (Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) N).trans (sum_range_sub f N)
  have h0 : 0 ≤ flagStart N μ x := sum_nonneg fun y _ => mul_nonneg (by positivity) (hμ y)
  have htop := start_le (N := N) μ hμ x univ (fun y _ => mem_univ y)
  rw [← mul_sum, h1, mul_one] at htop
  have hpos : 0 ≤ (N : ℝ) * μ x := mul_nonneg (by positivity) (hμ x)
  unfold flagOverlap
  rw [sum_sub_distrib, telescope _ (add_nonneg h0 hpos) htop, telescope _ h0 (by linarith)]
  ring

theorem flagOverlap_nonneg (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (i : Fin N) (x : ι) :
    0 ≤ flagOverlap μ i x := by
  have h : 0 ≤ (N : ℝ) * μ x := mul_nonneg (by positivity) (hμ x)
  simp only [flagOverlap, min_def]
  split_ifs <;> linarith

/-- Positive overlaps in distinct cells cannot cross in the flag order. -/
theorem flagOverlap_order (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) {i j : Fin N} (hij : i < j)
    {x y : ι} (hx : 0 < flagOverlap μ i x) (hy : 0 < flagOverlap μ j y) : x ≤ y := by
  by_contra! hyx
  have hxy : flagStart N μ y + N * μ y ≤ flagStart N μ x :=
    start_le μ hμ y _ fun z hz => mem_filter.mpr ⟨mem_univ _, hz.trans_lt hyx⟩
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.mp hij
  have hx' : flagStart N μ x < i.val + (1 : ℝ) := by
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (hμ x)
    simp only [flagOverlap, min_def] at hx
    split_ifs at hx <;> linarith
  have hy' : (j.val : ℝ) < flagStart N μ y + N * μ y := by
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (hμ y)
    simp only [flagOverlap, min_def] at hy
    split_ifs at hy <;> linarith
  linarith

omit [Fintype ι] in
/-- The ordered, non-overlapping endpoint spans use at most the whole dimension range. -/
theorem flag_oscillation (lo hi : Fin N → ι) (hsep : ∀ i j, i < j → hi i ≤ lo j)
    {d : ι → ℝ} (hd : Monotone d) (hd0 : ∀ x, 0 ≤ d x) {k : ℝ} (hdk : ∀ x, d x ≤ k)
    (hk : 0 ≤ k) : ∑ i, (d (hi i) - d (lo i)) ≤ k := by
  suffices ∀ A : Finset (Fin N), ∀ b : ℝ, 0 ≤ b → (∀ i ∈ A, d (hi i) ≤ b) →
      ∑ i ∈ A, (d (hi i) - d (lo i)) ≤ b from this univ k hk (fun _ _ => hdk _)
  intro A
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A hmax ih =>
    intro b hb hA
    rw [sum_insert (show a ∉ A from fun ha => (lt_irrefl a) (hmax _ ha))]
    have h := ih (d (lo a)) (hd0 _) (fun i hi' => hd (hsep i a (hmax i hi')))
    linarith [hA a (mem_insert_self _ _)]

/-- Select the extreme atoms with positive intersection, ignoring cells that
merely touch an atom's boundary. Both selections work for every increasing statistic. -/
theorem flag_endpoints (hN : 0 < N) (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) :
    ∃ lo hi : Fin N → ι,
      (∀ i, 0 < flagOverlap μ i (lo i) ∧ 0 < flagOverlap μ i (hi i)) ∧
      (∀ i x, 0 < flagOverlap μ i x → lo i ≤ x ∧ x ≤ hi i) ∧
      (∀ i j, i < j → hi i ≤ lo j) ∧
      ∀ f : ι → ℝ, Monotone f →
        flagMean (flagEmpirical lo) f ≤ flagMean μ f ∧
        flagMean μ f ≤ flagMean (flagEmpirical hi) f := by
  let cell (i : Fin N) : Finset ι := {x | 0 < flagOverlap μ i x}
  have ne (i : Fin N) : (cell i).Nonempty := by
    obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ x, flagOverlap μ i x ≠ 0 by rw [flagOverlap_rows μ h1]; norm_num)
    exact ⟨x, mem_filter.mpr ⟨hx, lt_of_le_of_ne (flagOverlap_nonneg μ hμ i x) hn.symm⟩⟩
  let lo (i : Fin N) := (cell i).min' (ne i)
  let hi (i : Fin N) := (cell i).max' (ne i)
  have hp (i : Fin N) : 0 < flagOverlap μ i (lo i) ∧ 0 < flagOverlap μ i (hi i) :=
    ⟨(mem_filter.mp (min'_mem _ (ne i))).2, (mem_filter.mp (max'_mem _ (ne i))).2⟩
  have he (i : Fin N) (x : ι) (hx : 0 < flagOverlap μ i x) : lo i ≤ x ∧ x ≤ hi i := by
    have hx' : x ∈ cell i := mem_filter.mpr ⟨mem_univ _, hx⟩
    exact ⟨min'_le _ _ hx', le_max' _ _ hx'⟩
  refine ⟨lo, hi, hp, he, fun i j h => flagOverlap_order μ hμ h (hp i).2 (hp j).1, ?_⟩
  intro f hf
  have hav : (∑ i : Fin N, ∑ x, flagOverlap μ i x * f x) = flagMean μ f * N := by
    rw [sum_comm, mul_comm (flagMean μ f), flagMean, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, flagOverlap_cols μ hμ h1, mul_assoc]
  have hav' (i : Fin N) (z : ℝ) : (∑ x, flagOverlap μ i x * z) = z := by
    rw [← sum_mul, flagOverlap_rows μ h1, one_mul]
  have hn : 0 < (N : ℝ) := by positivity
  rw [flagEmpirical_mean, flagEmpirical_mean, div_le_iff₀ hn, le_div_iff₀ hn, ← hav]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [← hav' i (f (lo i))]
    refine sum_le_sum fun x _ => ?_
    rcases (flagOverlap_nonneg μ hμ i x).eq_or_lt with hz | hx
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hf (he i x hx).1) hx.le
  · refine sum_le_sum fun i _ => ?_
    rw [← hav' i (f (hi i))]
    refine sum_le_sum fun x _ => ?_
    rcases (flagOverlap_nonneg μ hμ i x).eq_or_lt with hz | hx
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hf (he i x hx).2) hx.le

theorem flag_endpoint_gap (hN : 0 < N) (lo hi : Fin N → ι)
    (hsep : ∀ i j, i < j → hi i ≤ lo j) {d : ι → ℝ} (hd : Monotone d)
    (hd0 : ∀ x, 0 ≤ d x) {k : ℝ} (hdk : ∀ x, d x ≤ k) :
    flagMean (flagEmpirical hi) d - flagMean (flagEmpirical lo) d ≤ k / N := by
  have hk := (hd0 (lo ⟨0, hN⟩)).trans (hdk _)
  rw [flagEmpirical_mean, flagEmpirical_mean, ← sub_div, ← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (flag_oscillation lo hi hsep hd hd0 hdk hk) (by positivity)

end Ordered

section Price
variable {J B : Type*} [Fintype J] [Nonempty J] [Fintype ι]

/-- The normalized flag objective. A cut `j` has parts `parts j` and budget `w j`. -/
def flagPrice (parts : J → Finset B) (w : J → ℝ) (t k : ℝ)
    (d : ι → ℝ) (r : B → ι → ℝ) (μ : ι → ℝ) : ℝ :=
  t * (k - flagMean μ d) + univ.sup' univ_nonempty fun j =>
    (∑ b ∈ parts j, flagMean μ (r b)) - flagMean μ d - w j

private theorem price_change {parts : J → Finset B} (w : J → ℝ) (t k : ℝ)
    (d : ι → ℝ) {r : B → ι → ℝ} {μ ν : ι → ℝ} {C : ℝ}
    (h : ∀ j, (∑ b ∈ parts j, flagMean ν (r b)) - (∑ b ∈ parts j, flagMean μ (r b)) ≤ C) :
    flagPrice parts w t k d r ν ≤ flagPrice parts w t k d r μ +
      (C - (1+t) * (flagMean ν d - flagMean μ d)) := by
  unfold flagPrice
  rw [← le_sub_iff_add_le']
  apply sup'_le
  intro j _
  have hj := le_sup' (s := univ) (fun j =>
    (∑ b ∈ parts j, flagMean μ (r b)) - flagMean μ d - w j) (mem_univ j)
  linarith only [hj, h j]

private theorem better_endpoint {s N : ℕ} {a c t k : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (hgap : a + c ≤ k / N) :
    min ((1+t) * a) (max ((s : ℝ)-1-t) 0 * c) ≤
      (1+t) * max ((s : ℝ)-1-t) 0 * k / ((s : ℝ) * N) := by
  rcases le_total ((s : ℝ)-1-t) 0 with h | h
  · rw [max_eq_right h, mul_zero, zero_mul, zero_mul, zero_div]
    exact min_le_right _ _
  rw [max_eq_left h, mul_comm (s : ℝ) (N : ℝ), ← div_div,
    le_div_iff₀ (by positivity : (0 : ℝ) < s)]
  have ha := mul_le_mul_of_nonneg_left (min_le_left ((1+t)*a) (((s : ℝ)-1-t)*c)) h
  have hc := mul_le_mul_of_nonneg_left (min_le_right ((1+t)*a) (((s : ℝ)-1-t)*c))
    (show 0 ≤ 1+t by positivity)
  have hg := mul_le_mul_of_nonneg_left hgap (mul_nonneg (show 0 ≤ 1+t by positivity) h)
  rw [← mul_div_assoc] at hg
  linarith only [ha, hc, hg]

variable [LinearOrder ι]

/-- Use the bottom atom in every cell or the top atom in every cell. -/
def IsFlagEndpoint (μ : ι → ℝ) (v : Fin N → ι) : Prop :=
  (∀ i, 0 < flagOverlap μ i (v i)) ∧
    ((∀ i x, 0 < flagOverlap μ i x → v i ≤ x) ∨
     (∀ i x, 0 < flagOverlap μ i x → x ≤ v i))

/-- Two endpoint approximation of any flag law. The selected empirical list is
monotone, uses only atoms meeting their assigned cells, and has the improved
one-sided error, including zero error for `t ≥ s-1`. -/
theorem flag_rounding {s : ℕ} (hs : 0 < s) (hN : 0 < N) {t k : ℝ} (ht : 0 ≤ t)
    (parts : J → Finset B) (hparts : ∀ j, (parts j).card ≤ s) (w : J → ℝ)
    (d : ι → ℝ) (hd : Monotone d) (hd0 : ∀ x, 0 ≤ d x) (hdk : ∀ x, d x ≤ k)
    (r : B → ι → ℝ) (hr : ∀ b, Monotone (r b))
    (hinc : ∀ b x y, x ≤ y → r b y - r b x ≤ d y - d x)
    (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) :
    ∃ v : Fin N → ι, Monotone v ∧ IsFlagEndpoint μ v ∧
      flagPrice parts w t k d r (flagEmpirical v) ≤ flagPrice parts w t k d r μ +
        (1+t) * max ((s : ℝ)-1-t) 0 * k / ((s : ℝ) * N) := by
  obtain ⟨lo, hi, hp, he, hsep, hav⟩ := flag_endpoints hN μ hμ h1
  let a := flagMean μ d - flagMean (flagEmpirical lo) d
  let c := flagMean (flagEmpirical hi) d - flagMean μ d
  have hc : 0 ≤ c := sub_nonneg.mpr (hav d hd).2
  have hgap : a + c ≤ k / N := by
    unfold a c
    linarith only [flag_endpoint_gap hN lo hi hsep hd hd0 hdk]
  have hlo : flagPrice parts w t k d r (flagEmpirical lo) ≤
      flagPrice parts w t k d r μ + (1+t) * a := by
    have hrank (j : J) : (∑ b ∈ parts j, flagMean (flagEmpirical lo) (r b)) -
        (∑ b ∈ parts j, flagMean μ (r b)) ≤ 0 :=
      sub_nonpos.mpr (sum_le_sum fun b _ => (hav _ (hr b)).1)
    unfold a
    linarith only [price_change w t k d hrank]
  have hhi : flagPrice parts w t k d r (flagEmpirical hi) ≤
      flagPrice parts w t k d r μ + max ((s : ℝ)-1-t) 0 * c := by
    have hdiff (b : B) : flagMean (flagEmpirical hi) (r b) - flagMean μ (r b) ≤ c := by
      have hmono : Monotone (fun x => d x - r b x) := by
        intro x y hxy
        linarith only [hinc b x y hxy]
      have h := (hav _ hmono).2
      simp only [flagMean, mul_sub, sum_sub_distrib] at h
      unfold c flagMean
      linarith only [h]
    have hrank (j : J) : (∑ b ∈ parts j, flagMean (flagEmpirical hi) (r b)) -
        (∑ b ∈ parts j, flagMean μ (r b)) ≤ (s : ℝ) * c := by
      rw [← sum_sub_distrib]
      refine (sum_le_sum fun b _ => hdiff b).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hparts j) hc
    refine (price_change w t k d hrank).trans (add_le_add_right ?_ _)
    calc
      _ = ((s : ℝ)-1-t) * c := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hc
  have hmono (v : Fin N → ι) (hv : ∀ i, 0 < flagOverlap μ i (v i)) : Monotone v := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact flagOverlap_order μ hμ h (hv i) (hv j)
  rcases min_le_iff.mp (better_endpoint hs ht hgap) with hl | hu
  · have h := fun i => (hp i).1
    exact ⟨lo, hmono lo h, ⟨h, Or.inl fun i x hx => (he i x hx).1⟩,
      hlo.trans (add_le_add_right hl _)⟩
  · have h := fun i => (hp i).2
    exact ⟨hi, hmono hi h, ⟨h, Or.inr fun i x hx => (he i x hx).2⟩,
      hhi.trans (add_le_add_right hu _)⟩

end Price

section Subspaces
open Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Projected ranks along an inclusion change by between zero and the
dimension increment, by rank-nullity and inclusion of restricted kernels. -/
theorem flag_projection_increment {F : Type*} [AddCommGroup F] [Module K F]
    (π : E →ₗ[K] F) {V W : Submodule K E} (h : V ≤ W) :
    finrank K (V.map π) ≤ finrank K (W.map π) ∧
      (finrank K (W.map π) : ℝ) - finrank K (V.map π) ≤
        (finrank K W : ℝ) - finrank K V := by
  have nullity (U : Submodule K E) :
      finrank K (U.map π) + finrank K ↥(U ⊓ LinearMap.ker π) = finrank K U := by
    have e := LinearMap.finrank_range_add_finrank_ker (π.comp U.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq U _, Submodule.map_comap_subtype] at e
    exact e
  refine ⟨Submodule.finrank_mono (Submodule.map_mono h), ?_⟩
  have hk := Submodule.finrank_mono (show V ⊓ LinearMap.ker π ≤ W ⊓ LinearMap.ker π from
    inf_le_inf h le_rfl)
  have he : (finrank K (W.map π) : ℝ) + finrank K V ≤ finrank K W + finrank K (V.map π) := by
    exact_mod_cast (show finrank K (W.map π) + finrank K V ≤ finrank K W + finrank K (V.map π)
      from by linarith only [hk, nullity V, nullity W])
  linarith only [he]

variable {J B : Type*} [Fintype J] [Nonempty J] [Fintype ι] [LinearOrder ι]
  {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module K (F b)]

/-- Normalized price on an actual flag of subspaces with linear observations. -/
def projectedFlagPrice (parts : J → Finset B) (w : J → ℝ) (t : ℝ)
    (V : ι → Submodule K E) (π : ∀ b, E →ₗ[K] F b) (μ : ι → ℝ) : ℝ :=
  flagPrice parts w t (finrank K E) (fun x => finrank K (V x))
    (fun b x => finrank K ((V x).map (π b))) μ

/-- Theorem 2's rounding inequality with ambient dimension `finrank K E`.
The maps can have different codomains, as for the projections to each interval. -/
theorem projected_flag_rounding {s : ℕ} (hs : 0 < s) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (parts : J → Finset B) (hparts : ∀ j, (parts j).card ≤ s) (w : J → ℝ)
    (V : ι → Submodule K E) (hV : Monotone V) (π : ∀ b, E →ₗ[K] F b)
    (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) :
    ∃ v : Fin N → ι, Monotone v ∧ IsFlagEndpoint μ v ∧ (∀ i, 0 < μ (v i)) ∧
      projectedFlagPrice parts w t V π (flagEmpirical v) ≤ projectedFlagPrice parts w t V π μ +
        (1+t) * max ((s : ℝ)-1-t) 0 * finrank K E / ((s : ℝ) * N) := by
  obtain ⟨v, hv, hcell, hprice⟩ := flag_rounding hs hN ht parts hparts w
    (fun x => (finrank K (V x) : ℝ))
    (fun _ _ h => Nat.cast_le.mpr (Submodule.finrank_mono (hV h)))
    (fun _ => Nat.cast_nonneg _) (k := (finrank K E : ℝ))
    (fun x => Nat.cast_le.mpr (V x).finrank_le)
    (fun b x => (finrank K ((V x).map (π b)) : ℝ))
    (fun b _ _ h => Nat.cast_le.mpr (flag_projection_increment (π b) (hV h)).1)
    (fun b _ _ h => (flag_projection_increment (π b) (hV h)).2) μ hμ h1
  refine ⟨v, hv, hcell, fun i => ?_, hprice⟩
  rcases (hμ (v i)).eq_or_lt with h | h
  · have hi := hcell.1 i
    simp [flagOverlap, ← h] at hi
  · exact h

end Subspaces

end
end AffineMemory
