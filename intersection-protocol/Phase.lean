import Basic

/-!
# One phase of the protocol

Throughout a phase the set `P` of possible answers of the starting rectangle and its size `d` are
frozen. `B` is any number with `|P| ≤ 2 ^ B` (so an element of `P` can be named with `B` bits),
and the hypothesis `H` says that every rectangle with at most `7d/8` possible answers can be
finished with `c` bits.

* `many_subsets`: if some `U ∈ P` contains at least `d/2` members of `P` (and `d ≥ 3`), both
  players announce their traces on `U` (`B` bits each), and every resulting rectangle has at most
  `7d/8` possible answers.
* Few subsets. `NA Z S` (resp. `NB Z S`) is the set of answers of the box `Z` produced by a pair
  whose Alice (resp. Bob) component contains `S`. `silentA`, `silentB` are the inputs for which no
  `S ∈ P` contained in the input has `8 |N| ≤ 7 d`; `next` is the box after a silent stage.
  - `stages`: if `m` silent stages empty the box, the box costs `c + B + 2 m` bits.
  - `inter_large`, `crossed`: the two halves of the crossed-witness step.
  - `V`, `V_step`, `V_lower`, `V_upper`: the tuple count, phrased with the weights
    `V j S = ∑_{U ∈ P, S ⊆ U} |{T ∈ P : T ⊆ U}| ^ j`.
  - `iterate_empty`: after `2 B` silent stages the box is empty.
* `phase`: for `4 ≤ d ≤ 2 ^ B`, the rectangle costs at most `c + 5 B` bits.
-/

namespace IntersectionProtocol

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Many subsets -/

theorem many_subsets (X Y : Finset (Finset α)) (B c : ℕ)
    (hd3 : 3 ≤ (patterns X Y).card) (hPB : (patterns X Y).card ≤ 2 ^ B)
    (U : Finset α) (hU : U ∈ patterns X Y)
    (hmany : (patterns X Y).card ≤ 2 * ((patterns X Y).filter (· ⊆ U)).card)
    (H : ∀ X' Y' : Finset (Finset α), 8 * (patterns X' Y').card ≤ 7 * (patterns X Y).card →
      Solvable c X' Y') :
    Solvable (c + B + B) X Y := by
  set P := patterns X Y with hP
  obtain ⟨x₀, hx₀, y₀, hy₀, hU0⟩ := mem_patterns.1 hU
  set M := P.image (· ∩ U) with hM
  have hMcard : M.card ≤ 2 ^ B := (Finset.card_image_le).trans hPB
  -- the cut: in a rectangle of fixed traces at most one answer lies below `U`
  have cut : ∀ τ σ : Finset α, 8 * (patterns (X.filter (· ∩ U = τ))
      (Y.filter (· ∩ U = σ))).card ≤ 7 * P.card := by
    intro τ σ
    have hsub : patterns (X.filter (· ∩ U = τ)) (Y.filter (· ∩ U = σ)) ⊆
        (P \ P.filter (· ⊆ U)) ∪ {τ ∩ σ} := by
      intro T hT
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hT
      rw [Finset.mem_filter] at hx hy
      by_cases hTU : x ∩ y ⊆ U
      · apply Finset.mem_union_right
        rw [Finset.mem_singleton, ← hx.2, ← hy.2]
        ext a
        simp only [Finset.mem_inter]
        constructor
        · intro h
          have := hTU (Finset.mem_inter.2 h)
          exact ⟨⟨h.1, this⟩, ⟨h.2, this⟩⟩
        · intro h
          exact ⟨h.1.1, h.2.1⟩
      · apply Finset.mem_union_left
        refine Finset.mem_sdiff.2 ⟨inter_mem_patterns hx.1 hy.1, ?_⟩
        intro h
        exact hTU (Finset.mem_filter.1 h).2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (P \ P.filter (· ⊆ U)) {τ ∩ σ}
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· ⊆ U) P)
    rw [Finset.card_singleton] at h2
    omega
  have trace_mem_X : ∀ x ∈ X, x ∩ U ∈ M := by
    intro x hx
    refine Finset.mem_image.2 ⟨x ∩ y₀, inter_mem_patterns hx hy₀, ?_⟩
    rw [← hU0]
    ext a
    simp only [Finset.mem_inter]
    tauto
  have trace_mem_Y : ∀ y ∈ Y, y ∩ U ∈ M := by
    intro y hy
    refine Finset.mem_image.2 ⟨x₀ ∩ y, inter_mem_patterns hx₀ hy, ?_⟩
    rw [← hU0]
    ext a
    simp only [Finset.mem_inter]
    tauto
  have hbob : ∀ τ ∈ M, Solvable (c + B) (X.filter (· ∩ U = τ)) Y := by
    intro τ _
    refine Solvable.multiway_bob B M (fun σ => Y.filter (· ∩ U = σ)) _ Y c hMcard ?_
      (fun σ _ => H _ _ (cut τ σ))
    intro y hy
    exact Finset.mem_biUnion.2 ⟨y ∩ U, trace_mem_Y y hy, Finset.mem_filter.2 ⟨hy, rfl⟩⟩
  refine Solvable.multiway B M (fun τ => X.filter (· ∩ U = τ)) X Y (c + B) hMcard ?_ hbob
  intro x hx
  exact Finset.mem_biUnion.2 ⟨x ∩ U, trace_mem_X x hx, Finset.mem_filter.2 ⟨hx, rfl⟩⟩

/-! ## Few subsets: silent stages -/

/-- Answers of the box `Z` produced by a pair whose Alice component contains `S`. -/
def NA (Z : Finset (Finset α) × Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  patterns (Z.1.filter (S ⊆ ·)) Z.2

/-- Answers of the box `Z` produced by a pair whose Bob component contains `S`. -/
def NB (Z : Finset (Finset α) × Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  patterns Z.1 (Z.2.filter (S ⊆ ·))

/-- Alice's inputs that stay silent in a stage on the box `Z`. -/
def silentA (P : Finset (Finset α)) (d : ℕ) (Z : Finset (Finset α) × Finset (Finset α)) :
    Finset (Finset α) :=
  Z.1.filter (fun x => ∀ S ∈ P, S ⊆ x → 7 * d < 8 * (NA Z S).card)

/-- Bob's inputs that stay silent in a stage on the box `Z`. -/
def silentB (P : Finset (Finset α)) (d : ℕ) (Z : Finset (Finset α) × Finset (Finset α)) :
    Finset (Finset α) :=
  Z.2.filter (fun y => ∀ S ∈ P, S ⊆ y → 7 * d < 8 * (NB Z S).card)

/-- The box after a stage in which both players are silent. -/
def next (P : Finset (Finset α)) (d : ℕ) (Z : Finset (Finset α) × Finset (Finset α)) :
    Finset (Finset α) × Finset (Finset α) :=
  (silentA P d Z, silentB P d Z)

/-- If `m` silent stages lead to a box without answers, the box costs `c + B + 2 m` bits: in each
stage Alice sends one bit (silent or not) and, if not silent, the name of an `S ∈ P` contained in
her input with `|NA Z S| ≤ 7d/8` (`B` bits); then Bob does the same. -/
theorem stages (P : Finset (Finset α)) (d B c : ℕ) (hPB : P.card ≤ 2 ^ B)
    (H : ∀ X' Y' : Finset (Finset α), 8 * (patterns X' Y').card ≤ 7 * d → Solvable c X' Y') :
    ∀ (m : ℕ) (Z : Finset (Finset α) × Finset (Finset α)),
      patterns ((next P d)^[m] Z).1 ((next P d)^[m] Z).2 = ∅ →
      Solvable (c + B + 2 * m) Z.1 Z.2 := by
  intro m
  induction m with
  | zero =>
    intro Z h
    exact .leaf (by simp only [Function.iterate_zero, id] at h; simp [h])
  | succ m ih =>
    intro Z h
    rw [Function.iterate_succ_apply] at h
    have hnext := ih (next P d Z) h
    -- Alice speaks
    have hA : Solvable (c + B) (Z.1 \ silentA P d Z) Z.2 := by
      refine Solvable.multiway B (P.filter (fun S => 8 * (NA Z S).card ≤ 7 * d))
        (fun S => Z.1.filter (S ⊆ ·)) _ Z.2 c
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hPB) ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff, silentA, Finset.mem_filter] at hx
        have : ∃ S ∈ P, S ⊆ x ∧ 8 * (NA Z S).card ≤ 7 * d := by
          by_contra hne
          push Not at hne
          exact hx.2 ⟨hx.1, fun S hS hSx => hne S hS hSx⟩
        obtain ⟨S, hS, hSx, hsmall⟩ := this
        exact Finset.mem_biUnion.2
          ⟨S, Finset.mem_filter.2 ⟨hS, hsmall⟩, Finset.mem_filter.2 ⟨hx.1, hSx⟩⟩
      · intro S hS
        exact H _ _ (Finset.mem_filter.1 hS).2
    -- Bob speaks (Alice was silent)
    have hB : Solvable (c + B) (silentA P d Z) (Z.2 \ silentB P d Z) := by
      refine Solvable.multiway_bob B (P.filter (fun S => 8 * (NB Z S).card ≤ 7 * d))
        (fun S => Z.2.filter (S ⊆ ·)) _ _ c
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hPB) ?_ ?_
      · intro y hy
        rw [Finset.mem_sdiff, silentB, Finset.mem_filter] at hy
        have : ∃ S ∈ P, S ⊆ y ∧ 8 * (NB Z S).card ≤ 7 * d := by
          by_contra hne
          push Not at hne
          exact hy.2 ⟨hy.1, fun S hS hSy => hne S hS hSy⟩
        obtain ⟨S, hS, hSy, hsmall⟩ := this
        exact Finset.mem_biUnion.2
          ⟨S, Finset.mem_filter.2 ⟨hS, hsmall⟩, Finset.mem_filter.2 ⟨hy.1, hSy⟩⟩
      · intro S hS
        exact (H _ _ (Finset.mem_filter.1 hS).2).mono (Finset.filter_subset _ _) subset_rfl
    have hBob : Solvable (c + B + 2 * m + 1) (silentA P d Z) Z.2 := by
      refine .bob (Z.2 \ silentB P d Z) (silentB P d Z) ?_ (hB.mono_cost (by omega)) hnext
      intro y hy
      by_cases h' : y ∈ silentB P d Z
      · exact Finset.mem_union_right _ h'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hy, h'⟩)
    have hAlice : Solvable (c + B + 2 * m + 1 + 1) Z.1 Z.2 := by
      refine .alice (Z.1 \ silentA P d Z) (silentA P d Z) ?_ (hA.mono_cost (by omega)) hBob
      intro x hx
      by_cases h' : x ∈ silentA P d Z
      · exact Finset.mem_union_right _ h'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, h'⟩)
    exact hAlice.mono_cost (by omega)

/-! ## Few subsets: the count -/

lemma iterate_sub (P : Finset (Finset α)) (d : ℕ) (X Y : Finset (Finset α)) :
    ∀ j, ((next P d)^[j] (X, Y)).1 ⊆ X ∧ ((next P d)^[j] (X, Y)).2 ⊆ Y := by
  intro j
  induction j with
  | zero => exact ⟨subset_rfl, subset_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(Finset.filter_subset _ _).trans ih.1, (Finset.filter_subset _ _).trans ih.2⟩

/-- An answer that survives a silent stage has a large set of partners `T`: more than `3d/4`
answers of the pre-stage box occur both in `NA` and in `NB`. -/
lemma inter_large (P : Finset (Finset α)) (Z : Finset (Finset α) × Finset (Finset α))
    (hZ : patterns Z.1 Z.2 ⊆ P) (S : Finset α)
    (hS : S ∈ patterns (next P P.card Z).1 (next P P.card Z).2) :
    3 * P.card + 1 ≤ 4 * (NA Z S ∩ NB Z S).card := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hS
  simp only [next, silentA, silentB, Finset.mem_filter] at hx hy
  have hSP : x ∩ y ∈ P := hZ (inter_mem_patterns hx.1 hy.1)
  have hA := hx.2 _ hSP Finset.inter_subset_left
  have hB := hy.2 _ hSP Finset.inter_subset_right
  have hNA : NA Z (x ∩ y) ⊆ P := (patterns_mono (Finset.filter_subset _ _) subset_rfl).trans hZ
  have hNB : NB Z (x ∩ y) ⊆ P := (patterns_mono subset_rfl (Finset.filter_subset _ _)).trans hZ
  have hu := Finset.card_le_card (Finset.union_subset hNA hNB)
  have hi := Finset.card_union_add_card_inter (NA Z (x ∩ y)) (NB Z (x ∩ y))
  omega

/-- The crossed witness: for `T` in both sets, Alice's component of one witness and Bob's
component of the other form a pair of the box whose answer contains `S ∪ T`. -/
lemma crossed (Z : Finset (Finset α) × Finset (Finset α)) (S T : Finset α)
    (hT : T ∈ NA Z S ∩ NB Z S) : ∃ W ∈ patterns Z.1 Z.2, S ⊆ W ∧ T ⊆ W := by
  rw [Finset.mem_inter, NA, NB] at hT
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_patterns.1 hT.1
  obtain ⟨x', hx', y', hy', hxy'⟩ := mem_patterns.1 hT.2
  rw [Finset.mem_filter] at hx hy'
  refine ⟨x ∩ y', inter_mem_patterns hx.1 hy'.1, Finset.subset_inter hx.2 hy'.2,
    Finset.subset_inter ?_ ?_⟩
  · rw [← hxy]; exact Finset.inter_subset_left
  · rw [← hxy']; exact Finset.inter_subset_right

/-- The weights counting tuples: `V j S = ∑_{U ∈ P, S ⊆ U} |{T ∈ P : T ⊆ U}| ^ j`. -/
def V (P : Finset (Finset α)) (j : ℕ) (S : Finset α) : ℕ :=
  ∑ U ∈ P.filter (S ⊆ ·), (P.filter (· ⊆ U)).card ^ j

lemma V_step (P I : Finset (Finset α)) (hI : I ⊆ P) (S : Finset α) (j a k : ℕ)
    (hW : ∀ T ∈ I, ∃ W, S ⊆ W ∧ T ⊆ W ∧ a ≤ k * V P j W) :
    I.card * a ≤ k * V P (j + 1) S := by
  choose! W hW using hW
  have h1 : I.card * a ≤ k * ∑ T ∈ I, V P j (W T) := by
    rw [Finset.mul_sum]
    have := Finset.card_nsmul_le_sum I (fun T => k * V P j (W T)) a (fun T hT => (hW T hT).2.2)
    simpa [smul_eq_mul] using this
  refine h1.trans (Nat.mul_le_mul_left k ?_)
  calc ∑ T ∈ I, V P j (W T)
      ≤ ∑ T ∈ I, ∑ U ∈ P.filter (S ⊆ ·),
          (if T ⊆ U then (P.filter (· ⊆ U)).card ^ j else 0) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [← Finset.sum_filter, V]
        refine Finset.sum_le_sum_of_subset fun U hU => ?_
        rw [Finset.mem_filter] at hU
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hU.1, (hW T hT).1.trans hU.2⟩,
          (hW T hT).2.1.trans hU.2⟩
    _ = ∑ U ∈ P.filter (S ⊆ ·), ∑ T ∈ I,
          (if T ⊆ U then (P.filter (· ⊆ U)).card ^ j else 0) := Finset.sum_comm
    _ ≤ ∑ U ∈ P.filter (S ⊆ ·), (P.filter (· ⊆ U)).card ^ (j + 1) := by
        refine Finset.sum_le_sum fun U _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, pow_succ]
        rw [mul_comm ((P.filter (· ⊆ U)).card ^ j)]
        exact Nat.mul_le_mul_right _
          (Finset.card_le_card (Finset.filter_subset_filter _ hI))

/-- The lower bound of the count: every answer of the box after `j` silent stages has
`(3d+1)^j ≤ 4^j V j S`. -/
lemma V_lower (X Y : Finset (Finset α)) :
    ∀ j, ∀ S ∈ patterns ((next (patterns X Y) (patterns X Y).card)^[j] (X, Y)).1
      ((next (patterns X Y) (patterns X Y).card)^[j] (X, Y)).2,
      (3 * (patterns X Y).card + 1) ^ j ≤ 4 ^ j * V (patterns X Y) j S := by
  set P := patterns X Y with hP
  intro j
  induction j with
  | zero =>
    intro S hS
    simp only [Function.iterate_zero, id] at hS
    simp only [pow_zero, one_mul, V, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_pos.2 ⟨S, Finset.mem_filter.2 ⟨hS, subset_rfl⟩⟩
  | succ j ih =>
    intro S hS
    set Z := (next P P.card)^[j] (X, Y) with hZdef
    rw [Function.iterate_succ_apply'] at hS
    have hZ : patterns Z.1 Z.2 ⊆ P :=
      patterns_mono (iterate_sub P P.card X Y j).1 (iterate_sub P P.card X Y j).2
    have hI := inter_large P Z hZ S hS
    have hIP : NA Z S ∩ NB Z S ⊆ P :=
      (Finset.inter_subset_left).trans
        ((patterns_mono (Finset.filter_subset _ _) subset_rfl).trans hZ)
    have step := V_step P (NA Z S ∩ NB Z S) hIP S j ((3 * P.card + 1) ^ j) (4 ^ j)
      (fun T hT => by
        obtain ⟨W, hW, hSW, hTW⟩ := crossed Z S T hT
        exact ⟨W, hSW, hTW, ih W hW⟩)
    calc (3 * P.card + 1) ^ (j + 1) = (3 * P.card + 1) ^ j * (3 * P.card + 1) := pow_succ _ _
      _ ≤ (3 * P.card + 1) ^ j * (4 * (NA Z S ∩ NB Z S).card) := Nat.mul_le_mul_left _ hI
      _ = 4 * ((NA Z S ∩ NB Z S).card * (3 * P.card + 1) ^ j) := by ring
      _ ≤ 4 * (4 ^ j * V P (j + 1) S) := Nat.mul_le_mul_left _ step
      _ = 4 ^ (j + 1) * V P (j + 1) S := by ring

/-- The upper bound of the count, when every member of `P` contains fewer than `d/2` members. -/
lemma V_upper (P : Finset (Finset α)) (d k : ℕ) (hd : P.card = d)
    (hfew : ∀ U ∈ P, 2 * (P.filter (· ⊆ U)).card < d) (S : Finset α) :
    2 ^ k * V P k S ≤ d * (d - 1) ^ k := by
  rw [V, Finset.mul_sum]
  calc ∑ U ∈ P.filter (S ⊆ ·), 2 ^ k * (P.filter (· ⊆ U)).card ^ k
      ≤ ∑ U ∈ P.filter (S ⊆ ·), (d - 1) ^ k := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [← mul_pow]
        have := hfew U (Finset.mem_filter.1 hU).1
        exact Nat.pow_le_pow_left (by omega) k
    _ ≤ ∑ U ∈ P, (d - 1) ^ k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = d * (d - 1) ^ k := by rw [Finset.sum_const, smul_eq_mul, hd]

lemma count_contra (d B V : ℕ) (hB : 1 ≤ B) (hdB : d ≤ 2 ^ B)
    (hlow : (3 * d + 1) ^ (2 * B) ≤ 4 ^ (2 * B) * V) (hup : 2 ^ (2 * B) * V ≤ d * (d - 1) ^ (2 * B)) :
    False := by
  have e4 : (4 : ℕ) ^ (2 * B) = 2 ^ (2 * B) * 2 ^ (2 * B) := by
    rw [← mul_pow]; norm_num
  have h1 : (3 * d + 1) ^ (2 * B) ≤ 2 ^ (2 * B) * (2 ^ B * (d - 1) ^ (2 * B)) := by
    calc (3 * d + 1) ^ (2 * B) ≤ 4 ^ (2 * B) * V := hlow
      _ = 2 ^ (2 * B) * (2 ^ (2 * B) * V) := by rw [e4, mul_assoc]
      _ ≤ 2 ^ (2 * B) * (d * (d - 1) ^ (2 * B)) := Nat.mul_le_mul_left _ hup
      _ ≤ 2 ^ (2 * B) * (2 ^ B * (d - 1) ^ (2 * B)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdB)
  have e8 : 2 ^ (2 * B) * (2 ^ B * (d - 1) ^ (2 * B)) = (8 * (d - 1) ^ 2) ^ B := by
    rw [mul_pow, pow_mul (d - 1), ← mul_assoc, ← pow_add, show 2 * B + B = 3 * B by ring,
      pow_mul]
    norm_num
  have e3 : (3 * d + 1) ^ (2 * B) = ((3 * d + 1) ^ 2) ^ B := by rw [pow_mul]
  have hlt : 8 * (d - 1) ^ 2 < (3 * d + 1) ^ 2 := by
    rcases d with _ | d
    · norm_num
    · simp only [Nat.add_sub_cancel]
      nlinarith
  have h2 : (8 * (d - 1) ^ 2) ^ B < ((3 * d + 1) ^ 2) ^ B :=
    Nat.pow_lt_pow_left hlt (by omega)
  rw [e8, e3] at h1
  omega

/-- In the few-subsets case, `2 B` silent stages leave a box without answers. -/
theorem iterate_empty (X Y : Finset (Finset α)) (B : ℕ) (hB : 1 ≤ B)
    (hPB : (patterns X Y).card ≤ 2 ^ B)
    (hfew : ∀ U ∈ patterns X Y, 2 * ((patterns X Y).filter (· ⊆ U)).card < (patterns X Y).card) :
    patterns ((next (patterns X Y) (patterns X Y).card)^[2 * B] (X, Y)).1
      ((next (patterns X Y) (patterns X Y).card)^[2 * B] (X, Y)).2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  exact count_contra _ B _ hB hPB (V_lower X Y (2 * B) S hS)
    (V_upper (patterns X Y) _ (2 * B) rfl hfew S)

/-! ## A phase -/

/-- One phase: if `4 ≤ d ≤ 2 ^ B` and every rectangle with at most `7d/8` answers costs `c` bits,
the rectangle costs at most `c + 5 B` bits. -/
theorem phase (X Y : Finset (Finset α)) (B c : ℕ)
    (hd4 : 4 ≤ (patterns X Y).card) (hPB : (patterns X Y).card ≤ 2 ^ B)
    (H : ∀ X' Y' : Finset (Finset α), 8 * (patterns X' Y').card ≤ 7 * (patterns X Y).card →
      Solvable c X' Y') :
    Solvable (c + 5 * B) X Y := by
  have hB : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hPB; simp at hPB; omega
    · exact h
  by_cases hmany : ∃ U ∈ patterns X Y,
      (patterns X Y).card ≤ 2 * ((patterns X Y).filter (· ⊆ U)).card
  · obtain ⟨U, hU, hm⟩ := hmany
    exact (many_subsets X Y B c (by omega) hPB U hU hm H).mono_cost (by omega)
  · push Not at hmany
    have hempty := iterate_empty X Y B hB hPB hmany
    have := stages (patterns X Y) (patterns X Y).card B c hPB H (2 * B) (X, Y) hempty
    exact this.mono_cost (by omega)

end IntersectionProtocol
