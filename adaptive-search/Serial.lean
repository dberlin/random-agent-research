module

public import Basic
public import RevealTheory
public import BatchProfile

@[expose] public section

/-! # Theorem 3, core (serial first requests)

Independent full seeds are run one after another with global caching.  If copy number `a` is
the first to request `j`, its first read of `j` gets the local score times `c j a`. -/

namespace AdaptiveSearch

open Finset

/-! ## The serial score, abstractly -/

section SerialAbstract

variable {σ : Type*} {n : ℕ}

/-- The global score at a point: `E s` says that seed `s` requests the coordinate, `h s` is
its local score; the first requesting copy `a` contributes `c a * h`. -/
noncomputable def serialG (c : ℕ → ℝ) (E : σ → Prop) [DecidablePred E] (h : σ → ℝ)
    (ω : Fin n → σ) : ℝ :=
  ∑ a : Fin n, if (∀ a' < a, ¬ E (ω a')) ∧ E (ω a) then c a * h (ω a) else 0

/-- Weight of the simulation randomness: independent seeds. -/
noncomputable def serialWeight (q : σ → ℝ) (ω : Fin n → σ) : ℝ := ∏ a, q (ω a)

theorem serialG_eq_single (c : ℕ → ℝ) (E : σ → Prop) [DecidablePred E] (h : σ → ℝ)
    (ω : Fin n → σ) (a0 : Fin n) (h1 : E (ω a0)) (h2 : ∀ a < a0, ¬ E (ω a)) :
    serialG c E h ω = c a0 * h (ω a0) := by
  unfold serialG
  rw [Finset.sum_eq_single a0]
  · rw [ite_eq_left ⟨h2, h1⟩]
  · intro a _ hne
    refine ite_eq_right fun hc => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h2 a hlt hc.2
    · exact hc.1 a0 hlt h1
  · intro hc
    exact absurd (mem_univ a0) hc

theorem serialG_eq_zero (c : ℕ → ℝ) (E : σ → Prop) [DecidablePred E] (h : σ → ℝ)
    (ω : Fin n → σ) (h0 : ∀ a, ¬ E (ω a)) : serialG c E h ω = 0 := by
  unfold serialG
  exact Finset.sum_eq_zero fun a _ => ite_eq_right fun hc => h0 a hc.2

theorem serialG_congr (c : ℕ → ℝ) (E E' : σ → Prop) [DecidablePred E] [DecidablePred E']
    (h h' : σ → ℝ) (ω : Fin n → σ) (a0 : Fin n) (h1 : E (ω a0)) (h1' : E' (ω a0))
    (h2 : ∀ a < a0, ¬ E (ω a)) (h2' : ∀ a < a0, ¬ E' (ω a)) (hh : h' (ω a0) = h (ω a0)) :
    serialG c E' h' ω = serialG c E h ω := by
  rw [serialG_eq_single c E h ω a0 h1 h2, serialG_eq_single c E' h' ω a0 h1' h2', hh]

theorem exists_first (E : Fin n → Prop) (h : ∃ a, E a) : ∃ a0, E a0 ∧ ∀ a < a0, ¬ E a := by
  classical
  obtain ⟨a, ha⟩ := h
  have hne : (univ.filter E).Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  refine ⟨(univ.filter E).min' hne, (mem_filter.mp ((univ.filter E).min'_mem hne)).2, ?_⟩
  intro a' ha' hE
  exact absurd ((univ.filter E).min'_le a' (mem_filter.mpr ⟨mem_univ a', hE⟩)) (not_le.mpr ha')

theorem serialG_sq (c : ℕ → ℝ) (E : σ → Prop) [DecidablePred E] (h : σ → ℝ) (ω : Fin n → σ) :
    serialG c E h ω ^ 2 = serialG (fun a => c a ^ 2) E (fun s => h s ^ 2) ω := by
  by_cases hex : ∃ a, E (ω a)
  · obtain ⟨a0, h1, h2⟩ := exists_first (fun a => E (ω a)) hex
    rw [serialG_eq_single c E h ω a0 h1 h2, serialG_eq_single _ E _ ω a0 h1 h2, mul_pow]
  · push Not at hex
    rw [serialG_eq_zero c E h ω hex, serialG_eq_zero _ E _ ω hex]
    norm_num

theorem prod_fin_first (a : Fin n) (u v : ℝ) :
    ∏ a' : Fin n, (if a' < a then u else if a' = a then v else 1) = u ^ (a : ℕ) * v := by
  have e : ∀ a' : Fin n, (if a' < a then u else if a' = a then v else 1) =
      (if (a' : ℕ) < (a : ℕ) then u else 1) * (if a' = a then v else 1) := by
    intro a'
    rcases lt_trichotomy a' a with h | h | h
    · have h' : (a' : ℕ) < (a : ℕ) := h
      simp [h, h', ne_of_lt h]
    · subst h
      simp
    · have h' : ¬ (a' : ℕ) < (a : ℕ) := not_lt.mpr (le_of_lt h)
      simp [not_lt.mpr (le_of_lt h), h', ne_of_gt h]
  rw [Finset.prod_congr rfl fun a' _ => e a', Finset.prod_mul_distrib, Finset.prod_ite_eq' univ a,
    ite_eq_left (mem_univ a), Fin.prod_univ_eq_prod_range (fun i => if i < (a : ℕ) then u else 1) n,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hc : (range n).filter (fun i => i < (a : ℕ)) = range a := by
    ext i
    have := a.2
    simp only [mem_filter, mem_range]
    omega
  rw [hc, card_range]

theorem serialWeight_nonneg {q : σ → ℝ} (hq : ∀ s, 0 ≤ q s) (ω : Fin n → σ) :
    0 ≤ serialWeight q ω :=
  Finset.prod_nonneg fun a _ => hq (ω a)

variable [Fintype σ]

theorem serialWeight_sum {q : σ → ℝ} (hq1 : ∑ s, q s = 1) :
    ∑ ω : Fin n → σ, serialWeight q ω = 1 := by
  classical
  unfold serialWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : σ) => q s)]
  simp [hq1]

/-- The first `a` seeds all miss with probability `(1 - p)^a`, independently of copy `a`. -/
theorem serialG_moment {q : σ → ℝ} (hq1 : ∑ s, q s = 1) (c : ℕ → ℝ) (E : σ → Prop)
    [DecidablePred E] (h : σ → ℝ) :
    ∑ ω : Fin n → σ, serialWeight q ω * serialG c E h ω =
      (∑ a ∈ range n, c a * (1 - ∑ s, if E s then q s else 0) ^ a) *
        ∑ s, (if E s then q s else 0) * h s := by
  classical
  set p := ∑ s, if E s then q s else 0 with hp
  set M := ∑ s, (if E s then q s else 0) * h s with hM
  have hnot : ∑ s, (if E s then 0 else q s) = 1 - p := by
    rw [← hq1, hp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have key : ∀ a : Fin n, ∑ ω : Fin n → σ, serialWeight q ω *
      (if (∀ a' < a, ¬ E (ω a')) ∧ E (ω a) then c a * h (ω a) else 0) =
        c a * (1 - p) ^ (a : ℕ) * M := by
    intro a
    set φ : Fin n → σ → ℝ := fun a' s =>
      if a' < a then (if E s then 0 else q s)
      else if a' = a then (if E s then q s * (c a * h s) else 0) else q s with hφ
    have e1 : ∀ ω : Fin n → σ, serialWeight q ω *
        (if (∀ a' < a, ¬ E (ω a')) ∧ E (ω a) then c a * h (ω a) else 0) =
          ∏ a', φ a' (ω a') := by
      intro ω
      by_cases hc : (∀ a' < a, ¬ E (ω a')) ∧ E (ω a)
      · rw [ite_eq_left hc]
        have e : ∀ a', φ a' (ω a') = q (ω a') * (if a' = a then c a * h (ω a) else 1) := by
          intro a'
          rcases lt_trichotomy a' a with h' | h' | h'
          · simp [hφ, h', ne_of_lt h', hc.1 a' h']
          · subst h'
            simp [hφ, hc.2]
          · simp [hφ, not_lt.mpr (le_of_lt h'), ne_of_gt h']
        rw [Finset.prod_congr rfl fun a' _ => e a', Finset.prod_mul_distrib,
          Finset.prod_ite_eq' univ a, ite_eq_left (mem_univ a)]
        rfl
      · rw [ite_eq_right hc, mul_zero]
        symm
        by_cases h1 : ∀ a' < a, ¬ E (ω a')
        · have h2 : ¬ E (ω a) := fun h2 => hc ⟨h1, h2⟩
          refine Finset.prod_eq_zero (mem_univ a) ?_
          simp [hφ, h2]
        · push Not at h1
          obtain ⟨a', ha', hE⟩ := h1
          refine Finset.prod_eq_zero (mem_univ a') ?_
          simp [hφ, ha', hE]
    have e2 : ∀ a', ∑ s, φ a' s = if a' < a then 1 - p else if a' = a then c a * M else 1 := by
      intro a'
      rcases lt_trichotomy a' a with h' | h' | h'
      · simp only [hφ, h', ite_true]
        exact hnot
      · subst h'
        simp only [hφ, lt_irrefl, ite_false, ite_true]
        rw [hM, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
      · simp only [hφ, not_lt.mpr (le_of_lt h'), ne_of_gt h', ite_false]
        exact hq1
    rw [Finset.sum_congr rfl fun ω _ => e1 ω, ← Fintype.prod_sum,
      Finset.prod_congr rfl fun a' _ => e2 a', prod_fin_first]
    ring
  unfold serialG
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => key a,
    Fin.sum_univ_eq_sum_range (fun a => c a * (1 - p) ^ a * M) n, ← Finset.sum_mul]

end SerialAbstract

/-! ## The serial simulation as a batch algorithm -/

section SerialAlg

variable {ι A O : Type*} [DecidableEq ι] {d n : ℕ}

/-- Requests of the serial simulation: batch `a * d + ρ` is batch `ρ` of copy `a`. -/
def serialQuery (T : Fin n → BatchAlg ι A O d) (r : ℕ) (x : ι → A) : Finset ι :=
  if h : r / d < n ∧ r % d < d then (T ⟨r / d, h.1⟩).query (r % d) x else ∅

omit [DecidableEq ι] in
theorem mem_serialQuery (T : Fin n → BatchAlg ι A O d) (r : ℕ) (x : ι → A) (i : ι) :
    i ∈ serialQuery T r x ↔
      ∃ a : Fin n, ∃ ρ < d, r = a * d + ρ ∧ i ∈ (T a).query ρ x := by
  unfold serialQuery
  constructor
  · intro hi
    by_cases h : r / d < n ∧ r % d < d
    · rw [dite_eq_left h] at hi
      have e := Nat.div_add_mod r d
      rw [Nat.mul_comm] at e
      exact ⟨⟨r / d, h.1⟩, r % d, h.2, e.symm, hi⟩
    · rw [dite_eq_right h] at hi
      simp at hi
  · rintro ⟨a, ρ, hρ, rfl, hi⟩
    have hd : 0 < d := by omega
    have e1 : (a * d + ρ) / d = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hρ, add_zero]
    have e2 : (a * d + ρ) % d = ρ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
    have h : (a * d + ρ) / d < n ∧ (a * d + ρ) % d < d := by
      rw [e1, e2]
      exact ⟨a.2, hρ⟩
    rw [dite_eq_left h]
    have e3 : (⟨(a * d + ρ) / d, h.1⟩ : Fin n) = a := Fin.ext e1
    rw [e3, e2]
    exact hi

/-- The serial simulation as a deterministic `n * d`-batch algorithm. -/
def serialAlg (T : Fin n → BatchAlg ι A O d) : BatchAlg ι A Unit (n * d) where
  query := serialQuery T
  out _ := ()
  query_consistent := by
    intro r x y h
    ext i
    rw [mem_serialQuery, mem_serialQuery]
    refine exists_congr fun a => exists_congr fun ρ => and_congr_right fun hρ =>
      and_congr_right fun hr => ?_
    rw [(T a).query_consistent ρ x y fun ρ' hρ' j hj => h (a * d + ρ') (by omega) j
      ((mem_serialQuery T _ x j).mpr ⟨a, ρ', hρ'.trans hρ, rfl, hj⟩)]
  out_consistent := fun _ _ _ => rfl

theorem serial_batchOf_le (T : Fin n → BatchAlg ι A O d) (a : Fin n) {i : ι} {x : ι → A}
    (hi : i ∈ (T a).asked x) :
    (serialAlg T).batchOf i x ≤ a * d + (T a).batchOf i x := by
  have hlt := ((T a).mem_asked_iff i x).mp hi
  exact (serialAlg T).batchOf_le_of_mem
    ((mem_serialQuery T _ x i).mpr ⟨a, _, hlt, rfl, (T a).mem_query_batchOf hlt⟩)

/-- The first copy requesting `j`, and the global batch of `j`. -/
theorem serial_decode (T : Fin n → BatchAlg ι A O d) {j : ι} {x : ι → A}
    (hj : j ∈ (serialAlg T).asked x) :
    ∃ a0 : Fin n, j ∈ (T a0).asked x ∧ (∀ a < a0, j ∉ (T a).asked x) ∧
      (serialAlg T).batchOf j x = a0 * d + (T a0).batchOf j x := by
  have hlt := ((serialAlg T).mem_asked_iff j x).mp hj
  obtain ⟨a0, ρ, hρ, hr, hmem⟩ := (mem_serialQuery T _ x j).mp ((serialAlg T).mem_query_batchOf hlt)
  have hle := (T a0).batchOf_le_of_mem hmem
  have hask : j ∈ (T a0).asked x := ((T a0).mem_asked_iff j x).mpr (by omega)
  have h1 := serial_batchOf_le T a0 hask
  refine ⟨a0, hask, ?_, by omega⟩
  intro a ha hja
  have b1 := serial_batchOf_le T a hja
  have b2 := ((T a).mem_asked_iff j x).mp hja
  have b3 : ((a : ℕ) + 1) * d ≤ a0 * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, one_mul] at b3
  omega

theorem mem_serial_asked (T : Fin n → BatchAlg ι A O d) (j : ι) (x : ι → A) :
    j ∈ (serialAlg T).asked x ↔ ∃ a, j ∈ (T a).asked x := by
  constructor
  · intro hj
    obtain ⟨a0, h1, -, -⟩ := serial_decode T hj
    exact ⟨a0, h1⟩
  · rintro ⟨a, ha⟩
    rw [BatchAlg.mem_asked_iff]
    have b1 := serial_batchOf_le T a ha
    have b2 := ((T a).mem_asked_iff j x).mp ha
    have b3 : ((a : ℕ) + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.2
    rw [Nat.add_mul, one_mul] at b3
    omega

variable [Fintype ι] [LinearOrder ι]

/-- Before the global reveal of `j` the first requesting copy and its local pre-history are
determined. -/
theorem serial_first_agree (T : Fin n → BatchAlg ι A O d) {j : ι} {x x' : ι → A}
    (hj : j ∈ (serialAlg T).toReveal.S x)
    (h : ∀ i ∈ (serialAlg T).toReveal.pre j x, x' i = x i) :
    ∃ a0 : Fin n, j ∈ (T a0).asked x ∧ j ∈ (T a0).asked x' ∧ (∀ a < a0, j ∉ (T a).asked x) ∧
      (∀ a < a0, j ∉ (T a).asked x') ∧ ∀ i ∈ (T a0).toReveal.pre j x, x' i = x i := by
  obtain ⟨a0, h1, h2, h3⟩ := serial_decode T hj
  have hpre : ∀ i, i ∈ (serialAlg T).toReveal.pre j x ↔
      (serialAlg T).batchOf i x < (serialAlg T).batchOf j x ∨
        ((serialAlg T).batchOf i x = (serialAlg T).batchOf j x ∧ i < j) :=
    fun i => (serialAlg T).mem_toReveal_pre i j x
  have hjd := ((T a0).mem_asked_iff j x).mp h1
  have hearly : ∀ a < a0, j ∉ (T a).asked x' := by
    intro a ha
    have hS : (T a).asked x' = (T a).asked x := by
      refine (T a).toReveal.S_consistent (x := x) (y := x') fun i hi =>
        h i ((hpre i).mpr (Or.inl ?_))
      have hi' : i ∈ (T a).asked x := hi
      have b1 := serial_batchOf_le T a hi'
      have b2 := ((T a).mem_asked_iff i x).mp hi'
      have b3 : ((a : ℕ) + 1) * d ≤ a0 * d := Nat.mul_le_mul_right d ha
      rw [Nat.add_mul, one_mul] at b3
      omega
    rw [hS]
    exact h2 a ha
  have hpre0 : ∀ i ∈ (T a0).toReveal.pre j x, x' i = x i := by
    intro i hi
    rw [BatchAlg.mem_toReveal_pre] at hi
    have hia : i ∈ (T a0).asked x := ((T a0).mem_asked_iff i x).mpr (by omega)
    have b1 := serial_batchOf_le T a0 hia
    refine h i ((hpre i).mpr ?_)
    rcases hi with c1 | ⟨c1, c2⟩
    · exact Or.inl (by omega)
    · by_cases hlt : (serialAlg T).batchOf i x < (serialAlg T).batchOf j x
      · exact Or.inl hlt
      · exact Or.inr ⟨by omega, c2⟩
  exact ⟨a0, h1, ((T a0).toReveal.consistent (j := j) (x := x) (y := x') h1 hpre0).1, h2, hearly,
    hpre0⟩

end SerialAlg

/-! ## The serial global score -/

section SerialScore

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d n : ℕ}

/-- The serial simulation as a reveal system. -/
def serialReveal (𝒜 : RandAlg σ ι A O d) (ω : Fin n → σ) : Reveal ι A :=
  (serialAlg fun a => 𝒜.tree (ω a)).toReveal

/-- The global score of the serial simulation `ω` for the coordinate `j` on input `x`. -/
noncomputable def serialScore (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (c : ι → ℕ → ℝ) (ω : Fin n → σ) (j : ι) (x : ι → A) (t : ℝ) (y : A) : ℝ :=
  serialG (c j) (fun s => j ∈ (𝒜.tree s).asked x)
    (fun s => (𝒜.tree s).toReveal.score μ P j x t y) ω

omit [Fintype A] [DecidableEq A] in
theorem serialReveal_mem_S (𝒜 : RandAlg σ ι A O d) (ω : Fin n → σ) (j : ι) (x : ι → A) :
    j ∈ (serialReveal 𝒜 ω).S x ↔ ∃ a, j ∈ (𝒜.tree (ω a)).asked x :=
  mem_serial_asked (fun a => 𝒜.tree (ω a)) j x

theorem serialScore_eq_zero (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (c : ι → ℕ → ℝ) (ω : Fin n → σ) {j : ι} {x : ι → A} (hj : j ∉ (serialReveal 𝒜 ω).S x)
    (t : ℝ) (y : A) : serialScore 𝒜 μ P c ω j x t y = 0 :=
  serialG_eq_zero _ _ _ ω fun a ha => hj ((serialReveal_mem_S 𝒜 ω j x).mpr ⟨a, ha⟩)

theorem continuousOn_serialScore (𝒜 : RandAlg σ ι A O d) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) {lo hi : ℝ} (hlo : 0 < lo) (c : ι → ℕ → ℝ)
    (ω : Fin n → σ) (j : ι) (x : ι → A) (y : A) :
    ContinuousOn (fun t => serialScore 𝒜 μ P c ω j x t y) (Set.Icc lo hi) := by
  unfold serialScore serialG
  refine continuousOn_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuousOn_const.mul ((𝒜.tree (ω a)).toReveal.continuousOn_score hP hμ hlo j x y)
  · exact continuousOn_const

/-- The global score is known before the reveal. -/
theorem predictable_serialScore (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (c : ι → ℕ → ℝ) (ω : Fin n → σ) :
    (serialReveal 𝒜 ω).Predictable (serialScore 𝒜 μ P c ω) := by
  intro j x x' hj h
  funext t y
  obtain ⟨a0, h1, h1', h2, h2', hpre⟩ := serial_first_agree (fun a => 𝒜.tree (ω a)) hj h
  have hsc := congrFun (congrFun
    ((𝒜.tree (ω a0)).toReveal.predictable_score μ P j x x' h1 hpre) t) y
  exact serialG_congr (c j) (fun s => j ∈ (𝒜.tree s).asked x)
    (fun s => j ∈ (𝒜.tree s).asked x') (fun s => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun s => (𝒜.tree s).toReveal.score μ P j x' t y) ω a0 h1 h1' h2 h2' hsc

end SerialScore

/-! ## Conditioning on all other coordinates -/

section CondLast

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

/-- Conditional law of `X_j` given all other coordinates `X_{-j}`. -/
noncomputable def condLast (μ : (ι → A) → ℝ) (j : ι) (x : ι → A) (y : A) : ℝ :=
  μ (Function.update x j y) / ∑ y', μ (Function.update x j y')

/-- `D_* = ∑_j 𝔼_μ D(μ_{j | X_{-j}} ∥ P_j)`. -/
noncomputable def Dstar (μ : (ι → A) → ℝ) (P : ι → A → ℝ) : ℝ :=
  ∑ j, ∑ x, μ x * klDiv (condLast μ j x) (P j)

/-- Summing over the inputs that agree with `x` off `j`. -/
theorem sum_fiber (j : ι) (x : ι → A) (g : (ι → A) → ℝ) :
    ∑ z, (if ∀ i, i ≠ j → z i = x i then g z else 0) = ∑ y, g (Function.update x j y) := by
  have e : ∀ z, (if ∀ i, i ≠ j → z i = x i then g z else 0) =
      ∑ y, if z = Function.update x j y then g z else 0 := by
    intro z
    by_cases hz : ∀ i, i ≠ j → z i = x i
    · rw [ite_eq_left hz, Finset.sum_eq_single (z j)]
      · rw [ite_eq_left]
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Function.update_of_ne hi]
          exact hz i hi
      · intro y _ hy
        refine ite_eq_right fun h => hy ?_
        rw [h]
        simp
      · intro h
        exact absurd (mem_univ _) h
    · rw [ite_eq_right hz]
      symm
      refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hz ?_
      intro i hi
      rw [h, Function.update_of_ne hi]
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq' univ (Function.update x j y) g, ite_eq_left (mem_univ _)]

/-- Tower property over `X_{-j}`. -/
theorem tower_last (hμ : ∀ x, 0 ≤ μ x) (j : ι) (Φ : (ι → A) → A → ℝ)
    (hΦ : ∀ x y, Φ (Function.update x j y) = Φ x) :
    ∑ x, μ x * Φ x (x j) = ∑ x, μ x * ∑ y, condLast μ j x y * Φ x y := by
  have h := tower_abs hμ (fun x z : ι → A => ∀ i, i ≠ j → z i = x i)
    (fun x z hxz i hi => (hxz i hi).symm) (fun x z w h1 h2 i hi => (h2 i hi).trans (h1 i hi))
    (fun z => Φ z (z j))
  calc ∑ x, μ x * Φ x (x j)
      = ∑ x, μ x * (if (∀ i, i ≠ j → x i = x i) then Φ x (x j) else 0) := by simp
    _ = _ := h
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [sum_fiber j x (fun z => μ z * Φ z (z j)), sum_fiber j x μ]
        unfold condLast
        congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hΦ, Function.update_self]
        ring

omit [Fintype ι] [DecidableEq A] in
theorem isLaw_condLast (hμ : ∀ x, 0 ≤ μ x) (j : ι) {x : ι → A} (hx : 0 < μ x) :
    IsLaw (condLast μ j x) := by
  have hZ : 0 < ∑ y', μ (Function.update x j y') := by
    have := Finset.single_le_sum (f := fun y' => μ (Function.update x j y')) (fun y _ => hμ _)
      (mem_univ (x j))
    rw [Function.update_eq_self] at this
    exact lt_of_lt_of_le hx this
  refine ⟨fun y => div_nonneg (hμ _) hZ.le, ?_⟩
  unfold condLast
  rw [← Finset.sum_div, div_self hZ.ne']

omit [DecidableEq A] in
theorem absCont_condLast (hP : ∀ j, IsLaw (P j)) (hμ : ∀ x, 0 ≤ μ x)
    (hac : AbsCont μ (prodLaw P)) (j : ι) (x : ι → A) : AbsCont (condLast μ j x) (P j) := by
  intro y hy
  have hpos : 0 < μ (Function.update x j y) := by
    by_contra hcon
    have h0 : μ (Function.update x j y) = 0 := le_antisymm (not_lt.mp hcon) (hμ _)
    unfold condLast at hy
    rw [h0, zero_div] at hy
    exact lt_irrefl _ hy
  have hp := hac _ hpos
  refine lt_of_le_of_ne ((hP j).1 y) fun h => hp.ne' ?_
  unfold prodLaw
  exact Finset.prod_eq_zero (mem_univ j) (by rw [Function.update_self]; exact h.symm)

omit [DecidableEq A] in
theorem Dstar_nonneg (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) :
    0 ≤ Dstar μ P := by
  unfold Dstar
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonneg h0.le (klDiv_nonneg (isLaw_condLast hμ.1 j h0) (hP j)
      (absCont_condLast hP hμ.1 hac j x))

/-- The two-batch algorithm reading all coordinates, `j` last. -/
def lastAlg (j : ι) : BatchAlg ι A Unit 2 where
  query r _ := if r = 0 then univ.erase j else {j}
  out _ := ()
  query_consistent := fun _ _ _ _ => rfl
  out_consistent := fun _ _ _ => rfl

omit [Fintype A] [DecidableEq A] in
theorem lastAlg_batchOf_self (j : ι) (x : ι → A) : (lastAlg j).batchOf j x = 1 := by
  apply le_antisymm
  · exact (lastAlg j).batchOf_le_of_mem (r := 1) (by simp [lastAlg])
  · rw [BatchAlg.le_batchOf_iff]
    intro m hm
    have : m = 0 := by omega
    subst this
    exact ⟨by norm_num, by simp [lastAlg]⟩

omit [Fintype A] [DecidableEq A] in
theorem lastAlg_batchOf_ne {i j : ι} (hi : i ≠ j) (x : ι → A) : (lastAlg j).batchOf i x = 0 :=
  Nat.le_zero.mp ((lastAlg j).batchOf_le_of_mem (r := 0) (by simp [lastAlg, hi]))

variable [LinearOrder ι]

omit [Fintype A] [DecidableEq A] in
theorem lastAlg_pre (j : ι) (x : ι → A) : (lastAlg j).toReveal.pre j x = univ.erase j := by
  ext i
  rw [BatchAlg.mem_toReveal_pre, lastAlg_batchOf_self]
  by_cases hi : i = j
  · subst hi
    simp [lastAlg_batchOf_self]
  · simp [lastAlg_batchOf_ne hi, hi]

theorem lastAlg_cond (μ : (ι → A) → ℝ) (j : ι) (x : ι → A) :
    (lastAlg j).toReveal.cond μ j x = condLast μ j x := by
  funext y
  unfold Reveal.cond cyl condLast
  rw [lastAlg_pre]
  congr 1
  · rw [Finset.sum_eq_single (Function.update x j y)]
    · rw [ite_eq_left]
      refine ⟨fun i hi => ?_, by simp⟩
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
    · intro z _ hz
      refine ite_eq_right fun hc => hz ?_
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hc.2]
      · rw [Function.update_of_ne hi]
        exact hc.1 i (mem_erase.mpr ⟨hi, mem_univ i⟩)
    · intro h
      exact absurd (mem_univ _) h
  · rw [← sum_fiber j x μ]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact if_congr (by simp [mem_erase]) rfl rfl

/-- `D_* ≤ W D` (put each coordinate last in the chain rule). -/
theorem Dstar_le (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) :
    Dstar μ P ≤ (Fintype.card ι : ℝ) * klDiv μ (prodLaw P) := by
  have key : ∀ j, ∑ x, μ x * klDiv (condLast μ j x) (P j) ≤ klDiv μ (prodLaw P) := by
    intro j
    have h1 := (lastAlg (A := A) j).toReveal.div_le_klDiv hμ (isLaw_prodLaw hP) hac
    rw [(lastAlg (A := A) j).toReveal.div_eq_sum_kl hP hμ hac] at h1
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) h1
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h0.le
      have hjS : j ∈ (lastAlg (A := A) j).toReveal.S x :=
        ((lastAlg j).mem_asked_iff j x).mpr (by rw [lastAlg_batchOf_self]; norm_num)
      have h2 := Finset.single_le_sum
        (f := fun i => klDiv ((lastAlg (A := A) j).toReveal.cond μ i x) (P i))
        (fun i _ => klDiv_nonneg ((lastAlg (A := A) j).toReveal.isLaw_cond hμ.1 i h0) (hP i)
          ((lastAlg (A := A) j).toReveal.absCont_cond hP hμ.1 hac i x)) hjS
      rw [lastAlg_cond] at h2
      exact h2
  unfold Dstar
  calc ∑ j, ∑ x, μ x * klDiv (condLast μ j x) (P j)
      ≤ ∑ _j : ι, klDiv μ (prodLaw P) := Finset.sum_le_sum fun j _ => key j
    _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]

end CondLast

/-! ## Moments of the serial global score -/

section SerialAssembly

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

/-- Seed weight of `s` if its tree requests `j` on `x`, zero otherwise. -/
noncomputable def askW (𝒜 : RandAlg σ ι A O d) (s : σ) (j : ι) (x : ι → A) : ℝ :=
  if j ∈ (𝒜.tree s).asked x then 𝒜.q s else 0

/-- The linear expression of the local score of the tree `s` at `j`. -/
noncomputable def locLin (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (lo hi : ℝ)
    (s : σ) (j : ι) (x : ι → A) : ℝ :=
  linInt P lo hi j x ((𝒜.tree s).toReveal.score μ P j x)

/-- The quadratic cost of the local score of the tree `s` at `j`. -/
noncomputable def locQuad (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (lo hi : ℝ) (s : σ) (j : ι) (x : ι → A) : ℝ :=
  quadInt P lo hi j x ((𝒜.tree s).toReveal.score μ P j x)

/-- `F_j(1 - p_j(x))` for the truncated series with coefficients `c j`. -/
noncomputable def serF (𝒜 : RandAlg σ ι A O d) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) : ℝ :=
  ∑ a ∈ range n, c j a * (1 - 𝒜.load j x) ^ a

/-- The truncated `𝓛`. -/
noncomputable def truncL (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (lo hi : ℝ) : ℝ :=
  ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P lo hi

/-- Mixed linear expectation of the global scores. -/
noncomputable def serA (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (lo hi : ℝ)
    (n : ℕ) (c : ι → ℕ → ℝ) : ℝ :=
  ∑ ω : Fin n → σ, serialWeight 𝒜.q ω * ∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
    linInt P lo hi j x (serialScore 𝒜 μ P c ω j x)

/-- Mixed quadratic cost of the global scores. -/
noncomputable def serJ (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (lo hi : ℝ)
    (n : ℕ) (c : ι → ℕ → ℝ) : ℝ :=
  ∑ ω : Fin n → σ, serialWeight 𝒜.q ω * ∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
    quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x)

/-- The missing contribution. -/
noncomputable def serMiss (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (lo hi : ℝ) (n : ℕ) (c : ι → ℕ → ℝ) : ℝ :=
  ∑ x, μ x * ∑ j, ∑ s, ((1 - serF 𝒜 n c j x) * askW 𝒜 s j x) * locLin 𝒜 μ P lo hi s j x

/-- The missing score `(1 - F_j(1 - p_j)) h̄_j`. -/
noncomputable def missScore (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (n : ℕ)
    (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) (t : ℝ) (y : A) : ℝ :=
  (1 - serF 𝒜 n c j x) * ∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem askW_nonneg (𝒜 : RandAlg σ ι A O d) (s : σ) (j : ι) (x : ι → A) : 0 ≤ askW 𝒜 s j x := by
  unfold askW
  split_ifs
  · exact 𝒜.q_nonneg s
  · exact le_rfl

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem load_nonneg' (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) : 0 ≤ 𝒜.load j x :=
  Finset.sum_nonneg fun s _ => askW_nonneg 𝒜 s j x

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem load_le_one' (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) : 𝒜.load j x ≤ 1 := by
  rw [← 𝒜.q_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs
  · exact le_rfl
  · exact 𝒜.q_nonneg s

theorem truncL_eq_lin (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) :
    truncL 𝒜 μ P lo hi = ∑ x, μ x * ∑ j, ∑ s, askW 𝒜 s j x * locLin 𝒜 μ P lo hi s j x := by
  calc truncL 𝒜 μ P lo hi
      = ∑ s, 𝒜.q s * ∑ x, μ x * ∑ j ∈ (𝒜.tree s).toReveal.S x, locLin 𝒜 μ P lo hi s j x :=
        Finset.sum_congr rfl fun s _ => by
          rw [(𝒜.tree s).toReveal.divTrunc_eq_linear hP hμ hlo hab]
          rfl
    _ = _ := sum_mix_reveal 𝒜.q μ (fun s => (𝒜.tree s).toReveal.S)
        (fun s j x => locLin 𝒜 μ P lo hi s j x)

theorem truncL_eq_quad (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) :
    truncL 𝒜 μ P lo hi = ∑ x, μ x * ∑ j, ∑ s, askW 𝒜 s j x * locQuad 𝒜 μ P lo hi s j x := by
  calc truncL 𝒜 μ P lo hi
      = ∑ s, 𝒜.q s * ∑ x, μ x * ∑ j ∈ (𝒜.tree s).toReveal.S x, locQuad 𝒜 μ P lo hi s j x :=
        Finset.sum_congr rfl fun s _ => by
          rw [(𝒜.tree s).toReveal.divTrunc_eq_quadratic hP hμ hac hlo hab]
          rfl
    _ = _ := sum_mix_reveal 𝒜.q μ (fun s => (𝒜.tree s).toReveal.S)
        (fun s j x => locQuad 𝒜 μ P lo hi s j x)

theorem truncL_nonneg (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) :
    0 ≤ truncL 𝒜 μ P lo hi :=
  Finset.sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s)
    ((𝒜.tree s).toReveal.divTrunc_nonneg hP hμ hac hlo hab)

/-- First moment: the expected global score is `F_j(1 - p_j) h̄_j`. -/
theorem serA_eq (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ) (c : ι → ℕ → ℝ) :
    serA 𝒜 μ P lo hi n c =
      ∑ x, μ x * ∑ j, ∑ s, (serF 𝒜 n c j x * askW 𝒜 s j x) * locLin 𝒜 μ P lo hi s j x := by
  unfold serA
  rw [sum_mix_reveal]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e3 : ∀ ω : Fin n → σ,
      (if j ∈ (serialReveal 𝒜 ω).S x then serialWeight 𝒜.q ω else 0) *
          linInt P lo hi j x (serialScore 𝒜 μ P c ω j x) =
        serialWeight 𝒜.q ω * linInt P lo hi j x (serialScore 𝒜 μ P c ω j x) := by
    intro ω
    by_cases hj : j ∈ (serialReveal 𝒜 ω).S x
    · rw [ite_eq_left hj]
    · have : linInt P lo hi j x (serialScore 𝒜 μ P c ω j x) = 0 := by
        unfold linInt
        simp [serialScore_eq_zero 𝒜 μ P c ω hj]
      rw [this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => e3 ω]
  unfold locLin linInt
  refine lin_mix_eq hlo hab _ _ (φ := fun ω t y => serialScore 𝒜 μ P c ω j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun ω y => continuousOn_serialScore 𝒜 hP hμ hlo c ω j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ hlo j x y) (P j) (x j) ?_
  intro t _ y
  refine (serialG_moment 𝒜.q_sum (c j) (fun s => j ∈ (𝒜.tree s).asked x)
    (fun s => (𝒜.tree s).toReveal.score μ P j x t y)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-- Second moment: the mixed quadratic cost is at most `A₀` times the truncated `𝓛`. -/
theorem serJ_le (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ)
    (c : ι → ℕ → ℝ) {A₀ : ℝ}
    (hA₀ : ∀ x, 0 < μ x → ∀ j, ∑ a ∈ range n, c j a ^ 2 * (1 - 𝒜.load j x) ^ a ≤ A₀) :
    serJ 𝒜 μ P lo hi n c ≤ A₀ * truncL 𝒜 μ P lo hi := by
  unfold serJ
  rw [truncL_eq_quad 𝒜 hP hμ hac hlo hab, sum_mix_reveal, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul, mul_zero]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e3 : ∀ ω : Fin n → σ,
      (if j ∈ (serialReveal 𝒜 ω).S x then serialWeight 𝒜.q ω else 0) *
          quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x) =
        serialWeight 𝒜.q ω * quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x) := by
    intro ω
    by_cases hj : j ∈ (serialReveal 𝒜 ω).S x
    · rw [ite_eq_left hj]
    · have : quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x) = 0 := by
        unfold quadInt
        simp [serialScore_eq_zero 𝒜 μ P c ω hj]
      rw [this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => e3 ω, Finset.mul_sum]
  have hPx : 0 < P j (x j) := by
    have hpos := hac x h0
    refine lt_of_le_of_ne ((hP j).1 _) fun h => hpos.ne' ?_
    exact Finset.prod_eq_zero (mem_univ j) h.symm
  have key := quad_mix_le hlo hab (fun ω : Fin n → σ => serialWeight 𝒜.q ω)
    (fun s => A₀ * askW 𝒜 s j x)
    (φ := fun ω t y => serialScore 𝒜 μ P c ω j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun ω y => continuousOn_serialScore 𝒜 hP hμ hlo c ω j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ hlo j x y) (hP j).1 hPx (by
      intro t _ y _
      have e : ∀ ω : Fin n → σ, serialWeight 𝒜.q ω * serialScore 𝒜 μ P c ω j x t y ^ 2 =
          serialWeight 𝒜.q ω * serialG (fun a => c j a ^ 2) (fun s => j ∈ (𝒜.tree s).asked x)
            (fun s => (𝒜.tree s).toReveal.score μ P j x t y ^ 2) ω := fun ω => by
        rw [← serialG_sq]
        rfl
      rw [Finset.sum_congr rfl fun ω _ => e ω, serialG_moment 𝒜.q_sum]
      have hsum := hA₀ x h0 j
      have hM : 0 ≤ ∑ s, (if j ∈ (𝒜.tree s).asked x then 𝒜.q s else 0) *
          (𝒜.tree s).toReveal.score μ P j x t y ^ 2 :=
        Finset.sum_nonneg fun s _ => mul_nonneg (askW_nonneg 𝒜 s j x) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right hsum hM).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm)
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  unfold locQuad quadInt
  ring

/-- The global score inequality, mixed over the simulation randomness. -/
theorem serA_sq_le (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ)
    (c : ι → ℕ → ℝ) :
    serA 𝒜 μ P lo hi n c ^ 2 ≤ klDiv μ (prodLaw P) * serJ 𝒜 μ P lo hi n c := by
  have hπ : ∀ ω : Fin n → σ, 0 ≤ serialWeight 𝒜.q ω := serialWeight_nonneg 𝒜.q_nonneg
  have hD : ∀ ω : Fin n → σ, 0 ≤ (serialReveal 𝒜 ω).div μ (prodLaw P) :=
    fun ω => (serialReveal 𝒜 ω).div_nonneg hμ (isLaw_prodLaw hP) hac
  have hJ : ∀ ω : Fin n → σ, 0 ≤ ∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
      quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x) := by
    intro ω
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (Finset.sum_nonneg fun j _ => ?_)
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    have ht0 : 0 ≤ t := hlo.le.trans ht.1
    exact mul_nonneg (scoreWeight_nonneg ht0) (add_nonneg (sq_nonneg _)
      (mul_nonneg ht0 (Finset.sum_nonneg fun y _ => mul_nonneg ((hP j).1 y) (sq_nonneg _))))
  have hsc : ∀ ω : Fin n → σ,
      (∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
          linInt P lo hi j x (serialScore 𝒜 μ P c ω j x)) ^ 2 ≤
        (serialReveal 𝒜 ω).div μ (prodLaw P) * ∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
          quadInt P lo hi j x (serialScore 𝒜 μ P c ω j x) :=
    fun ω => (serialReveal 𝒜 ω).score_inequality hP hμ hac hlo hab
      (predictable_serialScore 𝒜 μ P c ω)
      (fun j x y => continuousOn_serialScore 𝒜 hP hμ hlo c ω j x y)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (univ : Finset (Fin n → σ))
    (fun ω _ => mul_nonneg (hπ ω) (hD ω)) (fun ω _ => mul_nonneg (hπ ω) (hJ ω))
    (r := fun ω => serialWeight 𝒜.q ω * ∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
      linInt P lo hi j x (serialScore 𝒜 μ P c ω j x))
    (fun ω _ => by
      have h1 := mul_le_mul_of_nonneg_left (hsc ω) (sq_nonneg (serialWeight 𝒜.q ω))
      calc _ = serialWeight 𝒜.q ω ^ 2 * (∑ x, μ x * ∑ j ∈ (serialReveal 𝒜 ω).S x,
            linInt P lo hi j x (serialScore 𝒜 μ P c ω j x)) ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring)
  have hDB : ∑ ω : Fin n → σ, serialWeight 𝒜.q ω * (serialReveal 𝒜 ω).div μ (prodLaw P) ≤
      klDiv μ (prodLaw P) :=
    calc ∑ ω : Fin n → σ, serialWeight 𝒜.q ω * (serialReveal 𝒜 ω).div μ (prodLaw P)
        ≤ ∑ ω : Fin n → σ, serialWeight 𝒜.q ω * klDiv μ (prodLaw P) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            ((serialReveal 𝒜 ω).div_le_klDiv hμ (isLaw_prodLaw hP) hac) (hπ ω)
      _ = klDiv μ (prodLaw P) := by
          rw [← Finset.sum_mul, serialWeight_sum 𝒜.q_sum, one_mul]
  have hJ0 : 0 ≤ serJ 𝒜 μ P lo hi n c :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hπ ω) (hJ ω)
  exact hcs.trans (mul_le_mul_of_nonneg_right hDB hJ0)

theorem truncL_eq_add (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ) (c : ι → ℕ → ℝ) :
    truncL 𝒜 μ P lo hi = serA 𝒜 μ P lo hi n c + serMiss 𝒜 μ P lo hi n c := by
  rw [serA_eq 𝒜 hP hμ hlo hab, truncL_eq_lin 𝒜 hP hμ hlo hab]
  unfold serMiss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

end SerialAssembly

/-! ## The missing contribution -/

section SerialMiss

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

omit [Fintype A] [DecidableEq A] in
/-- Whether a tree ever requests `j` depends only on the other letters. -/
theorem asked_update (T : BatchAlg ι A O d) (j : ι) (x : ι → A) (y : A) :
    j ∈ T.asked (Function.update x j y) ↔ j ∈ T.asked x := by
  have key : ∀ (x : ι → A) (y : A), j ∈ T.asked x → j ∈ T.asked (Function.update x j y) := by
    intro x y h
    exact (T.toReveal.consistent (j := j) (x := x) (y := Function.update x j y) h
      fun i hi => Function.update_of_ne (fun e : i = j => T.toReveal.not_mem_pre j x (e ▸ hi)) _ _).1
  refine ⟨fun h => ?_, key x y⟩
  have := key (Function.update x j y) (x j) h
  rwa [Function.update_idem, Function.update_eq_self] at this

/-- The history of a tree before its request of `j` depends only on the other letters. -/
theorem score_update (T : BatchAlg ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (j : ι)
    (x : ι → A) (y : A) (h : j ∈ T.asked x) :
    T.toReveal.score μ P j (Function.update x j y) = T.toReveal.score μ P j x :=
  T.toReveal.predictable_score μ P j x _ h
    fun i hi => Function.update_of_ne (fun e : i = j => T.toReveal.not_mem_pre j x (e ▸ hi)) _ _

omit [Fintype A] [DecidableEq A] in
theorem askW_update (𝒜 : RandAlg σ ι A O d) (s : σ) (j : ι) (x : ι → A) (y : A) :
    askW 𝒜 s j (Function.update x j y) = askW 𝒜 s j x :=
  if_congr (asked_update (𝒜.tree s) j x y) rfl rfl

omit [Fintype A] [DecidableEq A] in
theorem load_update (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) (y : A) :
    𝒜.load j (Function.update x j y) = 𝒜.load j x :=
  Finset.sum_congr rfl fun s _ => askW_update 𝒜 s j x y

omit [Fintype A] [DecidableEq A] in
theorem serF_update (𝒜 : RandAlg σ ι A O d) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) (y : A) :
    serF 𝒜 n c j (Function.update x j y) = serF 𝒜 n c j x := by
  unfold serF
  rw [load_update]

/-- The missing score is fixed under conditioning on `X_{-j}`. -/
theorem missScore_update (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (n : ℕ)
    (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) (y' : A) :
    missScore 𝒜 μ P n c j (Function.update x j y') = missScore 𝒜 μ P n c j x := by
  funext t y
  unfold missScore
  rw [serF_update]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [askW_update]
  by_cases h : j ∈ (𝒜.tree s).asked x
  · rw [score_update _ μ P j x y' h]
  · unfold askW
    rw [ite_eq_right h, zero_mul, zero_mul]

theorem continuousOn_missScore (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) (y : A) :
    ContinuousOn (fun t => missScore 𝒜 μ P n c j x t y) (Set.Icc lo hi) := by
  unfold missScore
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun s _ =>
    continuousOn_const.mul ((𝒜.tree s).toReveal.continuousOn_score hP hμ hlo j x y))

theorem miss_lin (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) (x : ι → A) :
    ∑ s, ((1 - serF 𝒜 n c j x) * askW 𝒜 s j x) * locLin 𝒜 μ P lo hi s j x =
      linInt P lo hi j x (missScore 𝒜 μ P n c j x) := by
  unfold locLin linInt
  have h := lin_mix_eq hlo hab (fun _ : Unit => (1 : ℝ))
    (fun s => (1 - serF 𝒜 n c j x) * askW 𝒜 s j x)
    (φ := fun _ t y => missScore 𝒜 μ P n c j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun _ y => continuousOn_missScore 𝒜 hP hμ hlo n c j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ hlo j x y) (P j) (x j) (by
      intro t _ y
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      unfold missScore
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm)
  refine h.symm.trans ?_
  simp

/-- The square of the missing score is at most `η² p_j 𝔼_I h_{I j}²`. -/
theorem miss_pointwise (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (n : ℕ) (c : ι → ℕ → ℝ) {η b : ℝ} (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b)
    {x : ι → A} (hx : 0 < μ x) (j : ι) (t : ℝ) {y : A} (hy : 0 < P j y) :
    missScore 𝒜 μ P n c j x t y ^ 2 ≤
      ∑ s, (η ^ 2 * b * askW 𝒜 s j x) * (𝒜.tree s).toReveal.score μ P j x t y ^ 2 := by
  have hQ2 : 0 ≤ ∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (askW_nonneg 𝒜 s j x) (sq_nonneg _)
  have hR : ∑ s, (η ^ 2 * b * askW 𝒜 s j x) * (𝒜.tree s).toReveal.score μ P j x t y ^ 2 =
      η ^ 2 * (b * ∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hR]
  unfold missScore
  rw [mul_pow]
  by_cases hst : Stochastic P j
  · have hcs : (∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y) ^ 2 ≤
        𝒜.load j x * ∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun s => askW 𝒜 s j x)
        (fun s _ => askW_nonneg 𝒜 s j x)
        (fun s _ => mul_nonneg (askW_nonneg 𝒜 s j x) (sq_nonneg _))
        (fun s _ => le_of_eq (by ring))
    by_cases hp : 0 < 𝒜.load j x
    · have h1 := hη x hx j hst hp
      have h2 := hb x hx j hst
      have hF : (1 - serF 𝒜 n c j x) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (1 - serF 𝒜 n c j x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul hF (hcs.trans (mul_le_mul_of_nonneg_right h2 hQ2)) (sq_nonneg _)
        (sq_nonneg _)
    · have hp0 : 𝒜.load j x = 0 := le_antisymm (not_lt.mp hp) (load_nonneg' 𝒜 j x)
      rw [hp0, zero_mul] at hcs
      have h0 : (∑ s, askW 𝒜 s j x * (𝒜.tree s).toReveal.score μ P j x t y) ^ 2 = 0 :=
        le_antisymm hcs (sq_nonneg _)
      rw [h0, mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hb0 hQ2)
  · have hz : ∀ s, (𝒜.tree s).toReveal.score μ P j x t y = 0 := fun s =>
      (𝒜.tree s).toReveal.score_eq_zero_of_not_stochastic hP hμ hac hx hst hy t
    simp [hz]

theorem miss_quad (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ)
    (c : ι → ℕ → ℝ) {η b : ℝ} (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b)
    {x : ι → A} (hx : 0 < μ x) (j : ι) :
    quadInt P lo hi j x (missScore 𝒜 μ P n c j x) ≤
      ∑ s, (η ^ 2 * b * askW 𝒜 s j x) * locQuad 𝒜 μ P lo hi s j x := by
  have hPx : 0 < P j (x j) := by
    have hpos := hac x hx
    refine lt_of_le_of_ne ((hP j).1 _) fun h => hpos.ne' ?_
    exact Finset.prod_eq_zero (mem_univ j) h.symm
  have key := quad_mix_le hlo hab (fun _ : Unit => (1 : ℝ))
    (fun s => η ^ 2 * b * askW 𝒜 s j x)
    (φ := fun _ t y => missScore 𝒜 μ P n c j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun _ y => continuousOn_missScore 𝒜 hP hμ hlo n c j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ hlo j x y) (hP j).1 hPx (by
      intro t _ y hy
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      exact miss_pointwise 𝒜 hP hμ hac n c hb0 hη hb hx j t hy)
  have e : quadInt P lo hi j x (missScore 𝒜 μ P n c j x) =
      ∑ _u : Unit, (1 : ℝ) * quadInt P lo hi j x (missScore 𝒜 μ P n c j x) := by simp
  rw [e]
  exact key

theorem miss_tower_lin (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) :
    ∑ x, μ x * linInt P lo hi j x (missScore 𝒜 μ P n c j x) =
      ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
        ∑ y, (condLast μ j x y - P j y) * missScore 𝒜 μ P n c j x t y := by
  have h := tower_last hμ.1 j (fun x y0 => ∫ t in lo..hi, scoreWeight t *
    (missScore 𝒜 μ P n c j x t y0 - ∑ y, P j y * missScore 𝒜 μ P n c j x t y))
    (fun x y => by simp only [missScore_update])
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    refine (mix_integral hab (condLast μ j x) (F := fun y0 t => scoreWeight t *
      (missScore 𝒜 μ P n c j x t y0 - ∑ y, P j y * missScore 𝒜 μ P n c j x t y))
      fun y0 => continuousOn_linInt hlo
        (fun y => continuousOn_missScore 𝒜 hP hμ hlo n c j x y) (P j) y0).trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact sum_lin_aux (condLast μ j x) (P j) (fun y => missScore 𝒜 μ P n c j x t y)
      (scoreWeight t) (isLaw_condLast hμ.1 j h0).2

theorem miss_tower_quad (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ) (c : ι → ℕ → ℝ) (j : ι) :
    ∑ x, μ x * quadInt P lo hi j x (missScore 𝒜 μ P n c j x) =
      ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
        ∑ y, (condLast μ j x y + t * P j y) * missScore 𝒜 μ P n c j x t y ^ 2 := by
  have h := tower_last hμ.1 j (fun x y0 => ∫ t in lo..hi, scoreWeight t *
    (missScore 𝒜 μ P n c j x t y0 ^ 2 + t * ∑ y, P j y * missScore 𝒜 μ P n c j x t y ^ 2))
    (fun x y => by simp only [missScore_update])
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    refine (mix_integral hab (condLast μ j x) (F := fun y0 t => scoreWeight t *
      (missScore 𝒜 μ P n c j x t y0 ^ 2 + t * ∑ y, P j y * missScore 𝒜 μ P n c j x t y ^ 2))
      fun y0 => continuousOn_quadInt hlo
        (fun y => continuousOn_missScore 𝒜 hP hμ hlo n c j x y) (P j) y0).trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact sum_quad_aux (condLast μ j x) (P j) (fun y => missScore 𝒜 μ P n c j x t y)
      (scoreWeight t) t (isLaw_condLast hμ.1 j h0).2

/-- The missing contribution is at most `η sqrt(b D_* 𝓛)`. -/
theorem serMiss_sq_le (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) (n : ℕ)
    (c : ι → ℕ → ℝ) {η b : ℝ} (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    serMiss 𝒜 μ P lo hi n c ^ 2 ≤ Dstar μ P * (η ^ 2 * b * truncL 𝒜 μ P lo hi) := by
  have e1 : serMiss 𝒜 μ P lo hi n c = ∑ j, ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y - P j y) * missScore 𝒜 μ P n c j x t y := by
    unfold serMiss
    simp only [miss_lin 𝒜 hP hμ hlo hab n c]
    calc ∑ x, μ x * ∑ j, linInt P lo hi j x (missScore 𝒜 μ P n c j x)
        = ∑ x, ∑ j, μ x * linInt P lo hi j x (missScore 𝒜 μ P n c j x) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ j, ∑ x, μ x * linInt P lo hi j x (missScore 𝒜 μ P n c j x) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => miss_tower_lin 𝒜 hP hμ hlo hab n c j
  have e2 : ∑ j, ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y + t * P j y) * missScore 𝒜 μ P n c j x t y ^ 2 =
      ∑ j, ∑ x, μ x * quadInt P lo hi j x (missScore 𝒜 μ P n c j x) :=
    Finset.sum_congr rfl fun j _ => (miss_tower_quad 𝒜 hP hμ hlo hab n c j).symm
  have hV : ∑ j, ∑ x, μ x * quadInt P lo hi j x (missScore 𝒜 μ P n c j x) ≤
      η ^ 2 * b * truncL 𝒜 μ P lo hi := by
    rw [truncL_eq_quad 𝒜 hP hμ hac hlo hab, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · calc μ x * quadInt P lo hi j x (missScore 𝒜 μ P n c j x)
          ≤ μ x * ∑ s, (η ^ 2 * b * askW 𝒜 s j x) * locQuad 𝒜 μ P lo hi s j x :=
            mul_le_mul_of_nonneg_left (miss_quad 𝒜 hP hμ hac hlo hab n c hb0 hη hb h0 j) h0.le
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
  have hK : ∀ (j : ι) (x : ι → A), 0 ≤ μ x * klDiv (condLast μ j x) (P j) := by
    intro j x
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (klDiv_nonneg (isLaw_condLast hμ.1 j h0) (hP j)
        (absCont_condLast hP hμ.1 hac j x))
  have hVn : ∀ (j : ι) (x : ι → A), 0 ≤ μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y + t * P j y) * missScore 𝒜 μ P n c j x t y ^ 2 := by
    intro j x
    refine mul_nonneg (hμ.1 x) (intervalIntegral.integral_nonneg hab fun t ht => ?_)
    have ht0 : 0 ≤ t := hlo.le.trans ht.1
    exact mul_nonneg (scoreWeight_nonneg ht0) (Finset.sum_nonneg fun y _ => mul_nonneg
      (add_nonneg (div_nonneg (hμ.1 _) (Finset.sum_nonneg fun _ _ => hμ.1 _))
        (mul_nonneg ht0 ((hP j).1 y))) (sq_nonneg _))
  have hin : ∀ j, (∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y - P j y) * missScore 𝒜 μ P n c j x t y) ^ 2 ≤
      (∑ x, μ x * klDiv (condLast μ j x) (P j)) * ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
        ∑ y, (condLast μ j x y + t * P j y) * missScore 𝒜 μ P n c j x t y ^ 2 := by
    intro j
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => hK j x)
      (fun x _ => hVn j x) (fun x _ => ?_)
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have h1 := localScore_cs (isLaw_condLast hμ.1 j h0) (hP j)
        (absCont_condLast hP hμ.1 hac j x) hlo hab
        (fun t y => missScore 𝒜 μ P n c j x t y)
        (fun y => continuousOn_missScore 𝒜 hP hμ hlo n c j x y)
      calc _ = μ x ^ 2 * (∫ t in lo..hi, scoreWeight t *
            ∑ y, (condLast μ j x y - P j y) * missScore 𝒜 μ P n c j x t y) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by ring
  have hout := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset ι)
    (f := fun j => ∑ x, μ x * klDiv (condLast μ j x) (P j))
    (g := fun j => ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y + t * P j y) * missScore 𝒜 μ P n c j x t y ^ 2)
    (r := fun j => ∑ x, μ x * ∫ t in lo..hi, scoreWeight t *
      ∑ y, (condLast μ j x y - P j y) * missScore 𝒜 μ P n c j x t y)
    (fun j _ => Finset.sum_nonneg fun x _ => hK j x)
    (fun j _ => Finset.sum_nonneg fun x _ => hVn j x) (fun j _ => hin j)
  rw [e1]
  refine hout.trans ?_
  rw [e2]
  exact mul_le_mul_of_nonneg_left hV (Dstar_nonneg hP hμ hac)

/-- The estimate with the integrals restricted to `[lo, hi]`. -/
theorem serial_trunc (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (n : ℕ) (c : ι → ℕ → ℝ) {A₀ η b : ℝ}
    (hA₀ : ∀ x, 0 < μ x → ∀ j, ∑ a ∈ range n, c j a ^ 2 * (1 - 𝒜.load j x) ^ a ≤ A₀)
    (hη0 : 0 ≤ η) (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b)
    {lo hi : ℝ} (hlo : 0 < lo) (hab : lo ≤ hi) :
    Real.sqrt (truncL 𝒜 μ P lo hi) ≤
      Real.sqrt (A₀ * klDiv μ (prodLaw P)) + η * Real.sqrt (b * Dstar μ P) := by
  have hL0 := truncL_nonneg 𝒜 hP hμ hac hlo hab
  have hD0 := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  have hDs := Dstar_nonneg hP hμ hac
  have hR0 : 0 ≤ Real.sqrt (A₀ * klDiv μ (prodLaw P)) + η * Real.sqrt (b * Dstar μ P) :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hη0 (Real.sqrt_nonneg _))
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero]
    exact hR0
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    have hz : ∀ s, (𝒜.tree s).toReveal.divTrunc μ P lo hi = 0 := by
      intro s
      unfold Reveal.divTrunc
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.eq_empty_of_isEmpty ((𝒜.tree s).toReveal.S x), Finset.sum_empty, mul_zero]
    have : truncL 𝒜 μ P lo hi = 0 := by
      unfold truncL
      simp [hz]
    exact h0.ne' this
  obtain ⟨x, -, hx⟩ := (sum_pos_iff_of_nonneg (fun x _ => hμ.1 x)).mp
    (show 0 < ∑ x, μ x by rw [hμ.2]; exact one_pos)
  have hA0 : 0 ≤ A₀ := (sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr (load_le_one' 𝒜 _ x)) a)).trans
      (hA₀ x hx (Classical.arbitrary ι))
  have h1 := serA_sq_le 𝒜 hP hμ hac hlo hab n c
  have h2 := serJ_le 𝒜 hP hμ hac hlo hab n c hA₀
  have h3 := truncL_eq_add 𝒜 hP hμ hlo hab n c
  have h4 := serMiss_sq_le 𝒜 hP hμ hac hlo hab n c hb0 hη hb
  have hA : serA 𝒜 μ P lo hi n c ≤
      Real.sqrt (A₀ * klDiv μ (prodLaw P)) * Real.sqrt (truncL 𝒜 μ P lo hi) := by
    have h5 : serA 𝒜 μ P lo hi n c ^ 2 ≤ A₀ * klDiv μ (prodLaw P) * truncL 𝒜 μ P lo hi := by
      have := mul_le_mul_of_nonneg_left h2 hD0
      calc _ ≤ _ := h1
        _ ≤ _ := this
        _ = _ := by ring
    calc serA 𝒜 μ P lo hi n c ≤ |serA 𝒜 μ P lo hi n c| := le_abs_self _
      _ = Real.sqrt (serA 𝒜 μ P lo hi n c ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (A₀ * klDiv μ (prodLaw P) * truncL 𝒜 μ P lo hi) := Real.sqrt_le_sqrt h5
      _ = _ := Real.sqrt_mul (mul_nonneg hA0 hD0) _
  have hM : serMiss 𝒜 μ P lo hi n c ≤
      η * Real.sqrt (b * Dstar μ P) * Real.sqrt (truncL 𝒜 μ P lo hi) := by
    have h5 : serMiss 𝒜 μ P lo hi n c ^ 2 ≤
        η ^ 2 * (b * Dstar μ P * truncL 𝒜 μ P lo hi) := by
      calc _ ≤ _ := h4
        _ = _ := by ring
    calc serMiss 𝒜 μ P lo hi n c ≤ |serMiss 𝒜 μ P lo hi n c| := le_abs_self _
      _ = Real.sqrt (serMiss 𝒜 μ P lo hi n c ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (η ^ 2 * (b * Dstar μ P * truncL 𝒜 μ P lo hi)) := Real.sqrt_le_sqrt h5
      _ = _ := by
          rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0,
            Real.sqrt_mul (mul_nonneg hb0 hDs), mul_assoc]
  have hs : 0 < Real.sqrt (truncL 𝒜 μ P lo hi) := Real.sqrt_pos.mpr h0
  refine le_of_mul_le_mul_right ?_ hs
  calc Real.sqrt (truncL 𝒜 μ P lo hi) * Real.sqrt (truncL 𝒜 μ P lo hi)
      = truncL 𝒜 μ P lo hi := Real.mul_self_sqrt hL0
    _ = serA 𝒜 μ P lo hi n c + serMiss 𝒜 μ P lo hi n c := h3
    _ ≤ _ := add_le_add hA hM
    _ = _ := by ring

/-- Core of Theorem 3: `n` independent full seeds run one after another with global caching;
if copy number `a` (counted from 0) is the first to request `j`, its first read of `j` gets
the local score times `c j a`. -/
theorem serial_core_weighted (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (n : ℕ) (c : ι → ℕ → ℝ) {A₀ η b : ℝ}
    (hA₀ : ∀ x, 0 < μ x → ∀ j, ∑ a ∈ range n, c j a ^ 2 * (1 - 𝒜.load j x) ^ a ≤ A₀)
    (hη0 : 0 ≤ η) (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (A₀ * klDiv μ (prodLaw P)) + η * Real.sqrt (b * Dstar μ P) := by
  rw [𝒜.transcriptDiv_eq]
  have ht : Filter.Tendsto (fun N : ℕ => Real.sqrt
      (truncL 𝒜 μ P (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1))) Filter.atTop
      (nhds (Real.sqrt (∑ s, 𝒜.q s * (𝒜.tree s).toReveal.div μ (prodLaw P)))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun s _ =>
      ((𝒜.tree s).toReveal.tendsto_divTrunc hP hμ hac).const_mul (𝒜.q s))
  refine le_of_tendsto' ht fun N => ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [hN]
  exact serial_trunc 𝒜 hP hμ hac n c hA₀ hη0 hb0 hη hb (by positivity)
    (((div_le_one (by linarith only [h1])).mpr h1).trans h1)

/-- Uniform square-sum version: dropping the geometric weights is valid for all loads. -/
theorem serial_core (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (n : ℕ) (c : ι → ℕ → ℝ) {A₀ η b : ℝ}
    (hA₀ : ∀ j, ∑ a ∈ Finset.range n, c j a ^ 2 ≤ A₀) (hη0 : 0 ≤ η) (hb0 : 0 ≤ b)
    (hη : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 0 < 𝒜.load j x →
      |1 - ∑ a ∈ Finset.range n, c j a * (1 - 𝒜.load j x) ^ a| ≤ η)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (A₀ * klDiv μ (prodLaw P)) + η * Real.sqrt (b * Dstar μ P) := by
  refine serial_core_weighted 𝒜 hP hμ hac n c (fun x _ j => ?_) hη0 hb0 hη hb
  exact le_trans (sum_le_sum fun a _ => mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr (load_le_one' 𝒜 j x))
      (sub_le_self _ (load_nonneg' 𝒜 j x)))) (hA₀ j)

end SerialMiss

end AdaptiveSearch
