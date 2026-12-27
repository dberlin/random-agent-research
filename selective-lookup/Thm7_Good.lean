module

public import Good5

/-!
# Theorem 7: the good event with a selector

The final free bits are a sub-selection `sel ω φ X` of the unmarked free bits
`freeOf5` of the kept rows, chosen from information off the flagged bits, with
at least `u` bits in every kept row. Then `exists_badS`: the conclusion of
`exists_bad5` holds for `sel` with the same exceptional probability. This is the
"keep `u₀` bits in each retained row, chosen before revealing any further
values" step of the paper.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

open Good5

variable {b B r : ℕ} {J : Type*} [Fintype J]
variable (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
variable {u v : ℕ} (sel : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b))

/-- The selection consists of unmarked free bits of kept rows. -/
def SelSub (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ) (u v : ℕ)
    (sel : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b)) : Prop :=
  ∀ ω φ X, sel ω φ X ⊆ freeOf5 kills price u v ω φ X

/-- The selection is determined by the values off the flagged bits. -/
def SelCongr (sel : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b)) : Prop :=
  ∀ ω φ X X', SameOff (flagBits φ) X X' → sel ω φ X' = sel ω φ X

/-- Every kept row has at least `u` selected bits. -/
def SelRow (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ) (u v : ℕ)
    (sel : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b)) : Prop :=
  ∀ ω φ X, ∀ i ∈ keptRows kills price u v ω φ X,
    u ≤ (univ.filter fun j : Fin b => (i, j) ∈ sel ω φ X).card

theorem freeRows_sel (hsub : SelSub kills price u v sel) (hrow : SelRow kills price u v sel)
    (hu : 1 ≤ u) (ω : Sel r B) (φ X : Addr b B) :
    freeRows (sel ω φ X) = keptRows kills price u v ω φ X := by
  ext i
  unfold freeRows
  rw [mem_image]
  constructor
  · rintro ⟨ij, hij, rfl⟩
    exact ((mem_freeOf5 kills price).1 (hsub ω φ X hij)).1
  · intro hi
    have hc := hrow ω φ X i hi
    have hpos : 0 < (univ.filter fun j : Fin b => (i, j) ∈ sel ω φ X).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    exact ⟨(i, j), (mem_filter.1 hj).2, rfl⟩

/-- The selection is a consistent rule. -/
theorem freeConsistent_sel (hsub : SelSub kills price u v sel) (hcongr : SelCongr sel)
    (ω : Sel r B) (φ : Addr b B) : FreeConsistent (sel ω φ) := by
  intro X X' h
  exact hcongr ω φ X X' fun i j hij =>
    h i j fun hm => hij (freeOf5_subset_flagBits kills price u v ω φ X (hsub ω φ X hm))

/-- The final pooled law of the selection is far from the first-stage pooled law. -/
def badPS (u v : ℕ) (γ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => μ / 4 ≤ ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) ∧
    Real.sqrt (2 ^ b * ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) / 2 ^ u) +
        γ * ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) ≤
      ∑ a : Word b, |∑ i ∈ keptRows kills price u v p.1.1 p.1.2 p.2,
        (rowLaw (sel p.1.1 p.1.2 p.2) p.2 i a - rowLaw (flagBits p.1.2) p.2 i a)|

/-- The exceptional set with a selector. -/
def badSetS (u v t nd : ℕ) (δ γ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪ badHi b r B μ ∪
    badD kills price r u v t nd δ μ ∪ badU b r B v γ μ ∪ badPS kills price sel u v γ μ

theorem card_badPS_le (hsub : SelSub kills price u v sel) (hcongr : SelCongr sel)
    (hrow : SelRow kills price u v sel) {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ) :
    ((badPS kills price sel u v γ μ).card : ℝ) ≤
      Real.exp (-(γ ^ 2 * μ) / 32) *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_fst _ (fun q : Sel r B × Addr b B => univ.filter fun X : Addr b B =>
      μ / 4 ≤ ((keptRows kills price u v q.1 q.2 X).card : ℝ) ∧
      Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
          γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
        ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
          (rowLaw (sel q.1 q.2 X) X i a -
            rowLaw (flagBits q.2) X i a)|) _
    (fun q X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
    fun q => ?_
  have h := pooled_l1_tail (flagBits q.2) (sel q.1 q.2)
    (keptRows kills price u v q.1 q.2)
    (fun X X' hs => hcongr q.1 q.2 X X' hs)
    (fun _ _ hs => keptRows_congr kills price u v q.1 hs)
    (fun X => (hsub q.1 q.2 X).trans (freeOf5_subset_flagBits kills price u v q.1 q.2 X)) u
    (fun X i hi => hrow q.1 q.2 X i hi) ⌈μ / 4⌉₊ hγ
  rw [div_le_iff₀ card_addr_pos] at h
  have hsub : (univ.filter fun X : Addr b B =>
        μ / 4 ≤ ((keptRows kills price u v q.1 q.2 X).card : ℝ) ∧
        Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
            γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
          ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
            (rowLaw (sel q.1 q.2 X) X i a -
              rowLaw (flagBits q.2) X i a)|) ⊆
      univ.filter fun X : Addr b B =>
        ⌈μ / 4⌉₊ ≤ (keptRows kills price u v q.1 q.2 X).card ∧
        Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
            γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
          ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
            (rowLaw (sel q.1 q.2 X) X i a -
              rowLaw (flagBits q.2) X i a)| := fun X hX =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.ceil_le.2 (Finset.mem_filter.1 hX).2.1,
      (Finset.mem_filter.1 hX).2.2⟩
  refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) card_addr_pos.le))
  have hn : μ / 4 ≤ (⌈μ / 4⌉₊ : ℝ) := Nat.le_ceil _
  nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.2 hn)]

/-- The probability of the exceptional set. -/
theorem card_badSetS_le (hsub : SelSub kills price u v sel) (hcongr : SelCongr sel)
    (hrow : SelRow kills price u v sel) (hp : ∀ e, 0 ≤ price e) (huv : u ≤ v) {δ γ μ : ℝ}
    (hμ : μ = (B : ℝ) / 2 ^ r) (hγ : 0 ≤ γ) (t nd : ℕ)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32) :
    ((badSetS kills price sel u v t nd δ γ μ).card : ℝ) /
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) ≤
      Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t
        + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
        + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
        + 2 * Real.exp (-(γ ^ 2 * μ) / 32) := by
  have hpos : (0 : ℝ) < Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) card_addr_pos
  rw [div_le_iff₀ hpos]
  have h1 := card_badM_le kills price hp r t
  have h2 := card_badF_le b r B v nd
  have h3 := card_badLo_le b (r := r) (B := B) hμ
  have h4 := card_badHi_le b (r := r) (B := B) hμ
  have h5 := card_badD_le kills price r huv hμ t nd hdef
  have h6 := card_badU_le b r B v hγ μ
  have h7 := card_badPS_le kills price sel hsub hcongr hrow hγ μ
  have hU : (badSetS kills price sel u v t nd δ γ μ).card ≤
      (badM kills price r t).card + (badF b r B v nd).card + (badLo b r B μ).card +
        (badHi b r B μ).card + (badD kills price r u v t nd δ μ).card +
        (badU b r B v γ μ).card + (badPS kills price sel u v γ μ).card := by
    unfold badSetS
    have u1 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ ∪ badD kills price r u v t nd δ μ ∪ badU b r B v γ μ)
      (badPS kills price sel u v γ μ)
    have u2 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ ∪ badD kills price r u v t nd δ μ) (badU b r B v γ μ)
    have u3 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ) (badD kills price r u v t nd δ μ)
    have u4 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ)
      (badHi b r B μ)
    have u5 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd) (badLo b r B μ)
    have u6 := Finset.card_union_le (badM kills price r t) (badF b r B v nd)
    omega
  have hU' : ((badSetS kills price sel u v t nd δ γ μ).card : ℝ) ≤
      (badM kills price r t).card + (badF b r B v nd).card + (badLo b r B μ).card +
        (badHi b r B μ).card + (badD kills price r u v t nd δ μ).card +
        (badU b r B v γ μ).card + (badPS kills price sel u v γ μ).card := by
    exact_mod_cast hU
  linarith

/-- Outside the exceptional set the restriction is good. -/
theorem good_of_notMem_badSetS (hsub : SelSub kills price u v sel)
    (hrow : SelRow kills price u v sel) (hu : 1 ≤ u) (huv : u ≤ v) {δ γ μ : ℝ}
    (hμ0 : 0 ≤ μ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (t nd : ℕ)
    (ω : Sel r B) (φ X : Addr b B)
    (h : ((ω, φ), X) ∉ badSetS kills price sel u v t nd δ γ μ) :
    μ / 4 ≤ ((freeRows (sel ω φ X)).card : ℝ) ∧
      ((freeRows (sel ω φ X)).card : ℝ) ≤ 3 * μ ∧
      ∑ a : Word b, |∑ i ∈ freeRows (sel ω φ X),
            rowLaw (sel ω φ X) X i a
          - ((freeRows (sel ω φ X)).card : ℝ) / 2 ^ b| ≤
        (13 * γ + δ) * ((freeRows (sel ω φ X)).card : ℝ)
          + 5 * Real.sqrt (2 ^ b * ((freeRows (sel ω φ X)).card : ℝ) / 2 ^ u)
      := by
  unfold badSetS at h
  simp only [Finset.mem_union, not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h
  have h1 : (marks kills price φ X).card < t :=
    lt_of_not_ge fun hc => g1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h1' : (lowRows v φ).card < nd :=
    lt_of_not_ge fun hc => g2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h2 : μ / 2 < ((selRows ω).card : ℝ) :=
    lt_of_not_ge fun hc => g3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h3 : ((selRows ω).card : ℝ) < 3 * μ :=
    lt_of_not_ge fun hc => g4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h4 : ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) < δ * μ / 8 :=
    lt_of_not_ge fun hc => g5 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h1'⟩, hc⟩)
  have h5 : μ / 4 ≤ ((flagRows v ω φ).card : ℝ) →
      ∑ a : Word b, |∑ i ∈ flagRows v ω φ, (rowLaw (flagBits φ) X i a - 1 / 2 ^ b)| <
        Real.sqrt (2 ^ b * ((flagRows v ω φ).card : ℝ) / 2 ^ v) +
          γ * ((flagRows v ω φ).card : ℝ) := fun hk =>
    lt_of_not_ge fun hc => g6 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hc⟩)
  have h6 : μ / 4 ≤ ((keptRows kills price u v ω φ X).card : ℝ) →
      ∑ a : Word b, |∑ i ∈ keptRows kills price u v ω φ X,
          (rowLaw (sel ω φ X) X i a - rowLaw (flagBits φ) X i a)| <
        Real.sqrt (2 ^ b * ((keptRows kills price u v ω φ X).card : ℝ) / 2 ^ u) +
          γ * ((keptRows kills price u v ω φ X).card : ℝ) := fun hk =>
    lt_of_not_ge fun hc => g7 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hc⟩)
  rw [freeRows_sel kills price sel hsub hrow hu ω φ X]
  -- set relations
  have hKF : keptRows kills price u v ω φ X ⊆ flagRows v ω φ := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hi'.1, hi'.2.1⟩
  have hFS : flagRows v ω φ ⊆ selRows ω := Finset.filter_subset _ _
  have hsplit : ((keptRows kills price u v ω φ X).card : ℝ) +
      ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) = (selRows ω).card := by
    have hun : keptRows kills price u v ω φ X ∪ (selRows ω ∩ defRows kills price u v φ X) =
        selRows ω := by
      ext i
      simp only [keptRows, defRows, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (hh | hh) <;> exact hh.1
      · intro hi
        by_cases hc : v ≤ flagFree φ i ∧ rowMarks kills price φ X i + u ≤ v
        · exact Or.inl ⟨hi, hc⟩
        · refine Or.inr ⟨hi, ?_⟩
          by_contra hn
          rw [not_or, not_lt, not_lt] at hn
          exact hc hn
    have hd : Disjoint (keptRows kills price u v ω φ X)
        (selRows ω ∩ defRows kills price u v φ X) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have a1 := (Finset.mem_filter.1 hi1).2
      have a2 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi2).2).2
      omega
    have hcard := Finset.card_union_of_disjoint hd
    rw [hun] at hcard
    exact_mod_cast hcard.symm
  have hdiff : ((flagRows v ω φ).card : ℝ) - (keptRows kills price u v ω φ X).card ≤
      ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) := by
    have hsd : flagRows v ω φ \ keptRows kills price u v ω φ X ⊆
        selRows ω ∩ defRows kills price u v φ X := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      have hf := Finset.mem_filter.1 hi1
      refine Finset.mem_inter.2 ⟨hf.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      by_contra hn
      rw [not_or, not_lt, not_lt] at hn
      exact hi2 (Finset.mem_filter.2 ⟨hf.1, hn⟩)
    have hc1 := Finset.card_le_card hsd
    have hc2 := Finset.card_sdiff_add_card_eq_card hKF
    have hc1' : ((flagRows v ω φ \ keptRows kills price u v ω φ X).card : ℝ) ≤
        ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) := by exact_mod_cast hc1
    have hc2' : ((flagRows v ω φ \ keptRows kills price u v ω φ X).card : ℝ) +
        (keptRows kills price u v ω φ X).card = (flagRows v ω φ).card := by exact_mod_cast hc2
    linarith
  have hk0n : ((flagRows v ω φ).card : ℝ) ≤ (selRows ω).card := by
    exact_mod_cast Finset.card_le_card hFS
  have hkk0 : ((keptRows kills price u v ω φ X).card : ℝ) ≤ (flagRows v ω φ).card := by
    exact_mod_cast Finset.card_le_card hKF
  have hL := l1_triangle (keptRows kills price u v ω φ X) (flagRows v ω φ) hKF
    (rowLaw (sel ω φ X) X) (rowLaw (flagBits φ) X)
    (fun i a => rowLaw_nonneg _ X i a) (fun i => rowLaw_sum _ X i)
  -- abbreviate the reals
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((keptRows kills price u v ω φ X).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = ((flagRows v ω φ).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℝ, n₀ = ((selRows ω).card : ℝ) := ⟨_, rfl⟩
  rw [← hk] at hsplit hdiff hkk0 hL h6 ⊢
  rw [← hk₀] at hdiff hk0n hkk0 hL h5
  rw [← hm] at hsplit hdiff h4
  rw [← hn₀] at hsplit hk0n h2 h3
  have hk0 : (0 : ℝ) ≤ k := by rw [hk]; exact Nat.cast_nonneg _
  have hδμ : δ * μ ≤ μ := mul_le_of_le_one_left hμ0 hδ1
  have hkμ : μ / 4 ≤ k := by linarith
  have hk3 : k ≤ 3 * μ := by
    have : (0 : ℝ) ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    linarith
  refine ⟨hkμ, hk3, ?_⟩
  have hk₀12 : k₀ ≤ 12 * k := by linarith
  have hd2 : 2 * (k₀ - k) ≤ δ * k := by
    have := mul_le_mul_of_nonneg_left hkμ hδ.le
    linarith
  have ha := h5 (by linarith)
  have hb := h6 hkμ
  have hx0 : (0 : ℝ) ≤ 2 ^ b * k / 2 ^ u := by positivity
  have hs : Real.sqrt (2 ^ b * k₀ / 2 ^ v) ≤ 4 * Real.sqrt (2 ^ b * k / 2 ^ u) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0]
    have hpow : (2 : ℝ) ^ u ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) huv
    have hk00 : (0 : ℝ) ≤ k₀ := hk0.trans hkk0
    calc (2 : ℝ) ^ b * k₀ / 2 ^ v ≤ 2 ^ b * k₀ / 2 ^ u :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ 2 ^ b * (12 * k) / 2 ^ u := by gcongr
      _ ≤ 4 ^ 2 * (2 ^ b * k / 2 ^ u) := by
          have : (2 : ℝ) ^ b * (12 * k) / 2 ^ u = 12 * (2 ^ b * k / 2 ^ u) := by ring
          rw [this]
          nlinarith
  have hγk : γ * k₀ ≤ γ * (12 * k) := mul_le_mul_of_nonneg_left hk₀12 hγ
  nlinarith

end Thm7

open Thm7 Good5 in
/-- **The good event with a selector.** -/
theorem exists_badS {b B : ℕ} {J : Type*} [Fintype J]
    (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (hp : ∀ e, 0 ≤ price e) (r : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (sel : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b))
    (hsub : SelSub kills price u v sel) (hcongr : SelCongr sel) (hrow : SelRow kills price u v sel)
    {δ γ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (t nd : ℕ)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32) :
    ∃ Bad : Finset ((Sel r B × Addr b B) × Addr b B),
      (Bad.card : ℝ) / (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) ≤
          Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t
          + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
          + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
          + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
          + 2 * Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32) ∧
      ∀ (ω : Sel r B) (φ X : Addr b B), ((ω, φ), X) ∉ Bad →
        (B : ℝ) / 2 ^ r / 4 ≤ ((freeRows (sel ω φ X)).card : ℝ) ∧
        ((freeRows (sel ω φ X)).card : ℝ) ≤ 3 * ((B : ℝ) / 2 ^ r) ∧
        ∑ a : Word b, |∑ i ∈ freeRows (sel ω φ X), rowLaw (sel ω φ X) X i a
            - ((freeRows (sel ω φ X)).card : ℝ) / 2 ^ b| ≤
          (13 * γ + δ) * ((freeRows (sel ω φ X)).card : ℝ)
            + 5 * Real.sqrt (2 ^ b * ((freeRows (sel ω φ X)).card : ℝ) / 2 ^ u) :=
  ⟨badSetS kills price sel u v t nd δ γ ((B : ℝ) / 2 ^ r),
    card_badSetS_le kills price sel hsub hcongr hrow hp huv rfl hγ t nd hdef,
    fun ω φ X h => good_of_notMem_badSetS kills price sel hsub hrow hu huv (by positivity) hδ hδ1
      hγ t nd ω φ X h⟩

end

end SelectiveLookup
