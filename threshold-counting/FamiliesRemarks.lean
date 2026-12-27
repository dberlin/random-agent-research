module

public import FamiliesTables
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Remarks after Theorem 5: a list with the per-family guarantee meets every
set of words that admits a positive score ("finding an answering tape"), and
the two lower bounds on the length ("necessity at constant error"). -/


namespace ThresholdCounting.Families
open Finset ProductPanel

section Score

lemma mix_score {T J : Type} [Fintype T] [Fintype J] (ρ : T → ℝ) (hρ : ∑ t, ρ t = 1) (c : ℝ)
    (wt : J → ℝ) (g : J → T → ℝ) :
    ∑ t, ρ t * (c + ∑ j, wt j * g j t) = c + ∑ j, wt j * ∑ t, ρ t * g j t := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hρ, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  ring

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] {F : Type} {Ω : F → Type}

omit [(i : I) → DecidableEq (A i)] in
/-- **Finding an answering tape.** Let a nonempty list have the guarantee of
Theorem 5 for the families `out`. Let `S` be any set of words and
`score x = c + ∑ j, wt j * 1{ev j (out (fam j) x)}` a real combination of
indicators of events, each of one family, with `score ≤ 0` off `S` and mean
greater than `ε ∑ j, |wt j|`. Then some word of the list lies in `S`. -/
theorem meets {m : ℕ} (hm : 0 < m) (xs : Fin m → Word A) {w : ∀ i, A i → ℚ}
    (total : ∀ i, ∑ a, w i a = 1) (out : ∀ i, Word A → Ω i) {ε : ℚ}
    (close : ∀ (i : F) (event : Ω i → Bool),
      |eventFrequency xs (event ∘ out i) - eventMass w (event ∘ out i)| ≤ ε)
    (S : Set (Word A)) {J : Type} [Fintype J] (c : ℝ) (wt : J → ℝ) (fam : J → F)
    (ev : ∀ j, Ω (fam j) → Bool)
    (off : ∀ x, x ∉ S → c + ∑ j, wt j * (if ev j (out (fam j) x) then 1 else 0) ≤ 0)
    (pos : (ε : ℝ) * ∑ j, |wt j| <
      ∑ x, (wordMass w x : ℝ) * (c + ∑ j, wt j * (if ev j (out (fam j) x) then 1 else 0))) :
    ∃ k, xs k ∈ S := by
  by_contra h
  have none : ∀ k, xs k ∉ S := fun k hk => h ⟨k, hk⟩
  let fr : J → ℝ := fun j => (eventFrequency xs (ev j ∘ out (fam j)) : ℚ)
  let pr : J → ℝ := fun j => (eventMass w (ev j ∘ out (fam j)) : ℚ)
  have hpr (j : J) : pr j =
      ∑ x, (wordMass w x : ℝ) * (if ev j (out (fam j) x) then 1 else 0) := by
    simp only [pr, eventMass, Rat.cast_sum, Function.comp_apply]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  have hfr (j : J) : fr j =
      ∑ k, (m : ℝ)⁻¹ * (if ev j (out (fam j) (xs k)) then 1 else 0) := by
    simp only [fr, eventFrequency, Rat.cast_sum, Function.comp_apply]
    refine sum_congr rfl fun k _ => ?_
    split <;> simp
  have mass : ∑ x, (wordMass w x : ℝ) = 1 := by exact_mod_cast total_mass total
  have unif : ∑ _k : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ (by positivity : (m : ℝ) ≠ 0)]
  have E := mix_score (fun x => (wordMass w x : ℝ)) mass c wt
    fun j x => if ev j (out (fam j) x) then 1 else 0
  have M := mix_score (fun _ : Fin m => (m : ℝ)⁻¹) unif c wt
    fun j k => if ev j (out (fam j) (xs k)) then 1 else 0
  simp only [← hpr] at E
  simp only [← hfr] at M
  have neg : ∑ k, (m : ℝ)⁻¹ * (c + ∑ j, wt j * (if ev j (out (fam j) (xs k)) then 1 else 0)) ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) (off _ (none k))
  have each (j : J) : wt j * pr j - |wt j| * ε ≤ wt j * fr j := by
    have h : |fr j - pr j| ≤ (ε : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr (close (fam j) (ev j))
      simpa [fr, pr] using this
    have b := abs_le.mp ((abs_mul (wt j) (fr j - pr j)).le.trans
      (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
    linarith [b.1]
  have sum := sum_le_sum fun j (_ : j ∈ univ) => each j
  rw [sum_sub_distrib, ← sum_mul] at sum
  rw [E] at pos
  rw [M] at neg
  linarith [mul_comm (ε : ℝ) (∑ j, |wt j|)]

end Score

section TableScore
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

/-- The list of Theorem 5 meets every set of words admitting such a score. The
score, its events, weights and families are not inputs of the list. -/
theorem family_meets [Nonempty F] (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)
    (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1) (h1 : ε ≤ 1)
    (S : Set (Word A)) {T : Type} [Fintype T] (c : ℝ) (wt : T → ℝ) (fam : T → F)
    (ev : ∀ j, (K (fam j) → Bool) → Bool)
    (off : ∀ x, x ∉ S → c + ∑ j, wt j * (if ev j (answers f a (fam j) x) then 1 else 0) ≤ 0)
    (pos : (ε : ℝ) * ∑ j, |wt j| <
      ∑ x, (wordMass w x : ℝ) *
        (c + ∑ j, wt j * (if ev j (answers f a (fam j) x) then 1 else 0))) :
    ∃ k, tableList w letters io ko js f a he k ∈ S := by
  obtain ⟨i⟩ := ‹Nonempty F›
  have hm : 0 < listLength (patterns K) (Fintype.card F) ε :=
    listLength_pos he (lt_of_lt_of_le (by positivity : 0 < 2 ^ Fintype.card (K i))
      (le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i)))
  exact meets hm _ total (answers f a) (family_list w letters io ko js f a he hw total h1).2
    S c wt fam ev off pos

end TableScore

/-! ### Necessity at constant error -/

section Necessity

/-- **Missing mass.** If the answers of one family are uniform on a set `Ω`
of patterns and a list of `m` words has error at most `ε` on every event of
that family, then `m ≥ (1 - ε) |Ω|`. -/
theorem necessity_patterns {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] {Ω : Type} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (xs : Fin m → Word A) (w : ∀ i, A i → ℚ) (out : Word A → Ω) {ε : ℚ}
    (uniform : ∀ S : Finset Ω,
      eventMass w (fun y => decide (out y ∈ S)) = (S.card : ℚ) / Fintype.card Ω)
    (close : ∀ event : Ω → Bool,
      |eventFrequency xs (event ∘ out) - eventMass w (event ∘ out)| ≤ ε) :
    (1 - ε) * Fintype.card Ω ≤ m := by
  let seen : Finset Ω := univ.image fun j => out (xs j)
  let S : Finset Ω := univ \ seen
  have zero : eventFrequency xs ((fun o => decide (o ∈ S)) ∘ out) = 0 := by
    unfold eventFrequency
    refine sum_eq_zero fun j _ => ?_
    have : out (xs j) ∉ S := by simp [S, seen]
    simp [this]
  have h := (abs_le.mp (close fun o => decide (o ∈ S))).1
  rw [zero] at h
  have u := uniform S
  change eventMass w ((fun o => decide (o ∈ S)) ∘ out) = _ at u
  rw [u] at h
  have cardS : S.card + seen.card = Fintype.card Ω := by
    rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ seen)]
  have small : seen.card ≤ m := card_image_le.trans_eq (by simp)
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with z | pos
  · rw [z]
    simp
  have posq : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast pos
  have hS : (S.card : ℚ) ≤ ε * Fintype.card Ω := by
    rw [← div_le_iff₀ posq]
    linarith
  have c1 : (S.card : ℚ) + seen.card = Fintype.card Ω := by exact_mod_cast cardS
  have c2 : (seen.card : ℚ) ≤ m := by exact_mod_cast small
  linarith

/-- **Parities.** Every nonempty list of at most `v` points of `𝔽₂^v` lies
in an affine hyperplane: some nonzero parity `a` takes one value `b` on the
whole list, although exactly half of all points have that value. So for the
`2^v - 1` families "nonzero parity", one binary answer each, a list with
error below `1/2` in every family needs more than `v` words. -/
theorem necessity_families {n v : ℕ} (hn : n < v) (xs : Fin (n + 1) → Fin v → ZMod 2) :
    ∃ a : Fin v → ZMod 2, a ≠ 0 ∧ ∃ b : ZMod 2, (∀ j, ∑ i, a i * xs j i = b) ∧
      2 * (univ.filter fun x : Fin v → ZMod 2 => ∑ i, a i * x i = b).card = 2 ^ v := by
  let M : Matrix (Fin n) (Fin v) (ZMod 2) := fun j i => xs j.succ i - xs 0 i
  have ker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨a, ha, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have za (j : Fin n) : ∑ i, a i * (xs j.succ i - xs 0 i) = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp ha) j
    simp only [M, Pi.zero_apply] at h
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨a, ne, ∑ i, a i * xs 0 i, fun j => ?_, ?_⟩
  · refine Fin.cases rfl (fun j => ?_) j
    have h := za j
    simp only [mul_sub, sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp ne
    have one : a i0 = 1 := by
      have key : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
      exact key _ hi0
    set b := ∑ i, a i * xs 0 i
    let p : (Fin v → ZMod 2) → Prop := fun x => ∑ i, a i * x i = b
    have flip (x : Fin v → ZMod 2) :
        ∑ i, a i * (x + Pi.single i0 (1 : ZMod 2) : Fin v → ZMod 2) i = ∑ i, a i * x i + 1 := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single i0 (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp [one]
    have swap : (univ.filter fun x => ¬ p x).card = (univ.filter p).card := by
      refine card_bij' (fun x _ => x + Pi.single i0 1) (fun x _ => x + Pi.single i0 1)
        ?_ ?_ ?_ ?_
      · intro x hx
        have key : ∀ y c : ZMod 2, y ≠ c → y + 1 = c := by decide
        simp only [mem_filter, mem_univ, true_and, p] at hx ⊢
        rw [flip]
        exact key _ _ hx
      · intro x hx
        have key : ∀ y c : ZMod 2, y = c → y + 1 ≠ c := by decide
        simp only [mem_filter, mem_univ, true_and, p] at hx ⊢
        rw [flip]
        exact key _ _ hx
      · intro x _
        have two : (Pi.single i0 1 : Fin v → ZMod 2) + Pi.single i0 1 = 0 := by
          funext i
          have key : ∀ y : ZMod 2, y + y = 0 := by decide
          exact key _
        rw [add_assoc, two, add_zero]
      · intro x _
        have two : (Pi.single i0 1 : Fin v → ZMod 2) + Pi.single i0 1 = 0 := by
          funext i
          have key : ∀ y : ZMod 2, y + y = 0 := by decide
          exact key _
        rw [add_assoc, two, add_zero]
    have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin v → ZMod 2))) p
    rw [swap, card_univ] at all
    have card : Fintype.card (Fin v → ZMod 2) = 2 ^ v := by simp [ZMod.card]
    change 2 * (univ.filter p).card = 2 ^ v
    omega

end Necessity
end ThresholdCounting.Families
