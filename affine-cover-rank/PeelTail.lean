import MaskEntropy

/-!
# Greedy peeling: the tail bound in decreasing-rearrangement form

The first displayed inequality of the Proposition (greedy peeling): with `p = spectralLaw h`,
`q = 1 - γ` and `L_t = M ∑_{j<t} b^j`, the mass of `p` outside its `L_t` largest atoms is at most
`q^t`, for every `t`.

* `approximant_tail`: Parseval. If `energy r ≤ c * energy h`, then `p` has mass at most `c`
  outside the Walsh support of the approximant `h - r`.
* `rearranged_tail`: retaining the largest atoms is optimal. For an enumeration `e` along which
  `p` is nonincreasing and any set `T` of at most `L` atoms, the mass at positions `≥ L`
  (zero-based) is at most the mass outside `T`.
* `peel_tail`, `peel_tail_rearranged`: the two forms of the tail bound for a general budget `b`
  on the sparsities of the complementary masks of positive weight.
* `width_tail`, `width_tail_rearranged`: the same with `b = 2^w` for masks of width `w`.
* `exists_sorting`: a nonincreasing enumeration exists, so the rearranged form is not vacuous.
* `coverage_one`, `width_zero`: the two closing remarks, `sp h ≤ M` at coverage one and at
  width zero (with positive coverage).

Positions are zero-based: `i.val ≥ L_t` is the paper's `i > L_t` for `p*_1 ≥ p*_2 ≥ …`.
For `h = 0` the law is identically zero in Lean and all statements hold trivially.
-/

namespace AffineCoverRank.Peeling
open Finset Real
noncomputable section

variable {d M b w : ℕ} {ι : Type*}

/-- **Parseval for an approximant.** If the residual `r` has energy at most `c` times that of
`h`, the spectral law of `h` has mass at most `c` outside the Walsh support of `h - r`. -/
theorem approximant_tail (h r : Cube d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (he : energy r ≤ c * energy h) :
    ∑ u ∈ univ.filter (· ∉ wsupp (h - r)), spectralLaw h u ≤ c := by
  have agree (u : Cube d) (hu : u ∉ wsupp (h - r)) : walsh h u = walsh r u := by
    have e : walsh (h - r) u = 0 := by simpa [wsupp] using hu
    simp only [walsh, Pi.sub_apply, sub_mul, sum_sub_distrib] at e
    exact sub_eq_zero.mp e
  rcases (Finset.sum_nonneg (s := univ) (fun u _ => sq_nonneg (walsh h u))).eq_or_lt with z | ep
  · have zero : ∀ u, spectralLaw h u = 0 := fun u => by rw [spectralLaw, ← z, div_zero]
    simp [zero, hc]
  · unfold spectralLaw
    rw [← sum_div, div_le_iff₀ ep]
    calc
      _ = ∑ u ∈ univ.filter (· ∉ wsupp (h - r)), walsh r u ^ 2 :=
        sum_congr rfl fun u hu => by rw [agree u (mem_filter.mp hu).2]
      _ ≤ ∑ u, walsh r u ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        rw [parseval_walsh, parseval_walsh, mul_left_comm]
        exact mul_le_mul_of_nonneg_left he (by positivity)

/-- **Optimality of retaining the largest atoms.** Along an enumeration in which `p` is
nonincreasing, the mass at the positions `≥ L` is at most the mass outside any set of at most
`L` atoms. -/
theorem rearranged_tail {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : Fin n ≃ α)
    (p : α → ℝ) (hp : ∀ u, 0 ≤ p u) (desc : Antitone (p ∘ e)) (T : Finset α) {L : ℕ}
    (hT : T.card ≤ L) :
    ∑ i ∈ univ.filter (fun i : Fin n => L ≤ i.val), p (e i) ≤
      ∑ u ∈ univ.filter (· ∉ T), p u := by
  classical
  let q : Fin n → ℝ := p ∘ e
  let A : Finset (Fin n) := univ.filter fun i => i.val < L
  let B : Finset (Fin n) := T.map e.symm.toEmbedding
  have hB : B.card ≤ L := by simpa [B] using hT
  have rhs : ∑ u ∈ univ.filter (· ∉ T), p u = ∑ i ∈ Bᶜ, q i := by
    symm
    refine sum_nbij' (fun i => e i) (fun u => e.symm u) ?_ ?_ ?_ ?_ ?_ <;> simp [B, q]
  have lhs : univ.filter (fun i : Fin n => L ≤ i.val) = Aᶜ := by ext i; simp [A]
  rw [rhs, lhs]
  change ∑ i ∈ Aᶜ, q i ≤ _
  rw [← sum_sdiff (inter_subset_left : Aᶜ ∩ Bᶜ ⊆ Aᶜ),
    ← sum_sdiff (inter_subset_right : Aᶜ ∩ Bᶜ ⊆ Bᶜ)]
  have e1 : Aᶜ \ (Aᶜ ∩ Bᶜ) = B \ A := by
    ext i; simp only [mem_sdiff, mem_inter, mem_compl]; tauto
  have e2 : Bᶜ \ (Aᶜ ∩ Bᶜ) = A \ B := by
    ext i; simp only [mem_sdiff, mem_inter, mem_compl]; tauto
  rw [e1, e2]
  refine add_le_add ?_ le_rfl
  by_cases hn : L < n
  · let m := q ⟨L, hn⟩
    have m0 : 0 ≤ m := hp _
    have cardA : L ≤ A.card := by
      have sub : (univ : Finset (Fin L)).image (Fin.castLE hn.le) ⊆ A := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := mem_image.mp hi
        simp [A]
      have c := card_le_card sub
      rw [card_image_of_injective _ (Fin.castLE_injective _)] at c
      simpa using c
    have cc : (B \ A).card ≤ (A \ B).card := by
      have h1 := card_sdiff_add_card_inter B A
      have h2 := card_sdiff_add_card_inter A B
      rw [inter_comm] at h2
      omega
    calc
      ∑ i ∈ B \ A, q i ≤ ∑ _i ∈ B \ A, m := sum_le_sum fun i hi => by
        have lo : L ≤ i.val := by simpa [A] using (mem_sdiff.mp hi).2
        exact desc (show (⟨L, hn⟩ : Fin n) ≤ i from lo)
      _ = ((B \ A).card : ℝ) * m := by simp
      _ ≤ ((A \ B).card : ℝ) * m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cc) m0
      _ = ∑ _i ∈ A \ B, m := by simp
      _ ≤ _ := sum_le_sum fun i hi => by
        have lo : i.val < L := by simpa [A] using (mem_sdiff.mp hi).1
        exact desc (show i ≤ (⟨L, hn⟩ : Fin n) from lo.le)
  · have empty : B \ A = ∅ := by
      ext i
      have := i.isLt
      simp only [A, mem_sdiff, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hi
      omega
    rw [empty, sum_empty]
    exact sum_nonneg fun i _ => hp _

lemma spectralLaw_nonneg (h : Cube d → ℝ) (u : Cube d) : 0 ≤ spectralLaw h u :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- A nonincreasing enumeration of the spectral law exists. -/
theorem exists_sorting (h : Cube d → ℝ) :
    ∃ e : Fin (2 ^ d) ≃ Cube d, Antitone (spectralLaw h ∘ e) := by
  let e0 : Fin (2 ^ d) ≃ Cube d :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  exact ⟨(Tuple.sortDesc (spectralLaw h ∘ e0)).trans e0,
    Tuple.antitone_sortDesc (spectralLaw h ∘ e0)⟩

variable [Fintype ι]

/-- The greedy sequence, for an arbitrary budget `b` on the complementary masks of positive
weight. One sequence serves every stopping time. -/
theorem greedy_general (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M)
    (comp : ∀ i, 0 < μ i → sp (1 - V i) ≤ b) :
    γ ≤ 1 ∧ ∃ s : ℕ → ι, ∀ t : ℕ, 0 < μ (s t) ∧
      energy (residual h V s t) ≤ (1 - γ) ^ t * energy h ∧
      sp (h - residual h V s t) ≤ M * ∑ j ∈ range t, b ^ j := by
  classical
  have h1 : γ ≤ 1 := (cover 0).trans ((sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hp i) (by rcases hv i 0 with e | e <;> simp [e])).trans_eq mass)
  choose pick live _best step using weighted_choice μ hp mass V hv cover
  let r : ℕ → Cube d → ℝ := Nat.rec h (fun _ f => f * (1 - V (pick f)))
  let s (i : ℕ) := pick (r i)
  have eq (t : ℕ) : residual h V s t = r t := by
    induction t with
    | zero => simp [residual, r]
    | succ t ih => rw [residual_succ, ih]
  have decay := residual_energy h V s h1 hv (fun t => by rw [eq]; exact step (r t))
  have cap (t : ℕ) : sp (residual h V s t * V (s t)) ≤ M * b ^ t := by
    have general (g : Cube d → ℝ) (k : ℕ) : sp (residual g V s k) ≤ sp g * b ^ k := by
      induction k with
      | zero => simp [residual]
      | succ k ih =>
        rw [residual_succ, pow_succ, ← mul_assoc]
        exact (sp_mul_le _ _).trans (Nat.mul_le_mul ih (comp _ (live _)))
    rw [show residual h V s t * V (s t) = residual (h * V (s t)) V s t by
      unfold residual; ring]
    exact (general _ t).trans (Nat.mul_le_mul_right _ (sparse _ (live _)))
  refine ⟨h1, s, fun t => ⟨live _, decay t, ?_⟩⟩
  rw [← removed_sum, mul_sum]
  exact (sp_sum_le _ _).trans (sum_le_sum fun j _ => cap j)

/-- **Greedy peeling, tail bound.** For every `t` there is a set of at most
`L_t = M ∑_{j<t} b^j` frequencies outside which the spectral law has mass at most `(1-γ)^t`. -/
theorem peel_tail (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M)
    (comp : ∀ i, 0 < μ i → sp (1 - V i) ≤ b) :
    ∃ T : ℕ → Finset (Cube d), ∀ t : ℕ, (T t).card ≤ M * ∑ j ∈ range t, b ^ j ∧
      ∑ u ∈ univ.filter (· ∉ T t), spectralLaw h u ≤ (1 - γ) ^ t := by
  obtain ⟨h1, s, hs⟩ := greedy_general h V μ hp mass hv cover sparse comp
  refine ⟨fun t => wsupp (h - residual h V s t), fun t => ⟨(hs t).2.2, ?_⟩⟩
  exact approximant_tail h _ (pow_nonneg (sub_nonneg.mpr h1) t) (hs t).2.1

/-- **Greedy peeling, decreasing-rearrangement form.** Along any enumeration in which the
spectral law is nonincreasing, the mass at the positions `≥ L_t` is at most `(1-γ)^t`:
`∑_{i > L_t} p*_i ≤ q^t`. -/
theorem peel_tail_rearranged (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M)
    (comp : ∀ i, 0 < μ i → sp (1 - V i) ≤ b)
    {n : ℕ} (e : Fin n ≃ Cube d) (desc : Antitone (spectralLaw h ∘ e)) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin n => M * ∑ j ∈ range t, b ^ j ≤ i.val),
      spectralLaw h (e i) ≤ (1 - γ) ^ t := by
  classical
  obtain ⟨T, hT⟩ := peel_tail h V μ hp mass hv cover sparse comp
  exact (rearranged_tail e (spectralLaw h) (spectralLaw_nonneg h) desc (T t) (hT t).1).trans
    (hT t).2

/-- The tail bound for masks of width `w`: `b = 2^w`. -/
theorem width_tail (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i, HasWidth w (V i)) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M) :
    ∃ T : ℕ → Finset (Cube d), ∀ t : ℕ, (T t).card ≤ M * ∑ j ∈ range t, 2 ^ (w * j) ∧
      ∑ u ∈ univ.filter (· ∉ T t), spectralLaw h u ≤ (1 - γ) ^ t := by
  simp only [pow_mul]
  exact peel_tail h V μ hp mass (fun i => (hv i).boolean) cover sparse
    (fun i _ => (hv i).sp_compl)

/-- The decreasing-rearrangement form for masks of width `w`. -/
theorem width_tail_rearranged (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i, HasWidth w (V i)) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M)
    {n : ℕ} (e : Fin n ≃ Cube d) (desc : Antitone (spectralLaw h ∘ e)) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin n => M * ∑ j ∈ range t, 2 ^ (w * j) ≤ i.val),
      spectralLaw h (e i) ≤ (1 - γ) ^ t := by
  simp only [pow_mul]
  exact peel_tail_rearranged h V μ hp mass (fun i => (hv i).boolean) cover sparse
    (fun i _ => (hv i).sp_compl) e desc t

/-- **Coverage one.** If every point is covered with total weight one, a positive-weight mask
does not change `h`, so `sp h ≤ M`. No width or complement hypothesis. -/
theorem coverage_one (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1)
    (cover : ∀ x, 1 ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M) : sp h ≤ M := by
  obtain ⟨i, pos, _, le⟩ := weighted_choice μ hp mass V hv cover h
  rw [one_mul] at le
  have point (x : Cube d) : (h * V i) x ^ 2 ≤ h x ^ 2 := by
    rcases hv i x with e | e <;> simp [e, sq_nonneg]
  have eqs : ∀ x ∈ univ, (h * V i) x ^ 2 = h x ^ 2 :=
    (sum_eq_sum_iff_of_le fun x _ => point x).mp
      (le_antisymm (sum_le_sum fun x _ => point x) le)
  have same : h * V i = h := by
    funext x
    have e := eqs x (mem_univ x)
    rcases hv i x with v | v
    · have z : h x = 0 := by simpa [v] using e.symm
      simp [z]
    · simp [v]
  rw [← same]
  exact sparse i pos

/-- **Width zero.** If every mask is constant and the coverage is positive, some
positive-weight mask is identically one, so `sp h ≤ M`. -/
theorem width_zero (h : Cube d → ℝ) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hv : ∀ i, HasWidth 0 (V i)) {γ : ℝ} (hg : 0 < γ)
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M) : sp h ≤ M := by
  obtain ⟨i, _, ne⟩ := exists_ne_zero_of_sum_ne_zero (hg.trans_le (cover 0)).ne'
  have pos : 0 < μ i := (hp i).lt_of_ne fun z => ne (by rw [← z, zero_mul])
  have const (x : Cube d) : V i x = V i 0 := by
    obtain ⟨a, c, φ, e⟩ := hv i
    have arg : (fun j : Fin 0 => dot (a j) x + c j) = fun j => dot (a j) 0 + c j :=
      funext fun j => j.elim0
    rw [e x, e 0, arg]
  have one : V i 0 = 1 := by
    rcases (hv i).boolean 0 with z | z
    · exact absurd (by rw [z, mul_zero]) ne
    · exact z
  have same : h * V i = h := by
    funext x
    simp [const x, one]
  rw [← same]
  exact sparse i pos

#print axioms approximant_tail
#print axioms rearranged_tail
#print axioms exists_sorting
#print axioms greedy_general
#print axioms peel_tail
#print axioms peel_tail_rearranged
#print axioms width_tail
#print axioms width_tail_rearranged
#print axioms coverage_one
#print axioms width_zero

end
end AffineCoverRank.Peeling
