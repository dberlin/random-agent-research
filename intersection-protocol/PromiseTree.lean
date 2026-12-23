import Tree
import Promise

/-! A tree for the coloured promise, including all branches and the stopping rule. -/
namespace IntersectionProtocol
open Finset

namespace Pool
variable {α : Type*} [DecidableEq α]
variable (Q : Finset (Finset α)) (col : Finset α → Bool)

def count (c : Bool) := (Q.filter (fun A => col A = c)).card

def potential : ℝ := (count Q col false : ℝ) * count Q col true

def wt (A : Finset α) : ℚ := 1 / (2 * count Q col (col A))

omit [DecidableEq α] in
theorem wt_color (R : Finset (Finset α)) (c : Bool) :
    ∑ A ∈ R.filter (fun A => col A = c), wt Q col A =
      (count R col c : ℚ) / (2 * count Q col c) := by
  calc _ = ∑ _A ∈ R.filter (fun A => col A = c), (1 : ℚ) / (2 * count Q col c) := by
          apply sum_congr rfl
          intro A ha
          rw [wt, (mem_filter.mp ha).2]
    _ = _ := by simp [count, div_eq_mul_inv]

omit [DecidableEq α] in
theorem split_sum {R : Type*} [AddCommMonoid R] (f : Finset α → R) :
    ∑ A ∈ Q, f A = ∑ A ∈ Q.filter (fun A => col A = false), f A +
      ∑ A ∈ Q.filter (fun A => col A = true), f A := by
  simpa using (sum_filter_add_sum_filter_not Q (fun A => col A = false) f).symm

omit [DecidableEq α] in
theorem step (R : Finset (Finset α)) (sub : R ⊆ Q) (pos : ∀ c, 0 < count Q col c)
    (B : ℕ) (h : ∑ A ∈ R, wt Q col A ≤ 1 - 1 / (4 * ((B : ℚ) + 1))) :
    potential R col ≤ (1 - 1 / (4 * ((B : ℝ) + 1))) * potential Q col := by
  have hc (c) : count R col c ≤ count Q col c := card_le_card (filter_subset_filter _ sub)
  refine potential_step _ _ _ _ (pos false) (pos true) (hc false) (hc true) _ ?_
  rw [split_sum R col, wt_color, wt_color] at h
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap] at h'
  linarith

variable (P : Finset (Finset α)) (B : ℕ)

/-- The two containment flags, the exceptional coordinate names, and the heavy
pattern flag plus two names. Names may always be taken from the original pool. -/
theorem phase_tree (sub : Q ⊆ P) (pos : ∀ c, 0 < count Q col c)
    (no : ∀ T l, ¬ IsWitness P col T (B+1) l) (c L : ℕ) (size : P.card ≤ 2^L)
    (next : ∀ R ⊆ Q, potential R col ≤ (1 - 1 / (4 * ((B : ℝ) + 1))) * potential Q col →
      Can c (fun x y => x ∩ y ∈ R) (fun x y => col (x ∩ y))) :
    Can (c + (2*L+3)) (fun x y => x ∩ y ∈ Q) (fun x y => col (x ∩ y)) := by
  classical
  let w := wt Q col
  let a := 1 / (4 * ((B : ℚ) + 1))
  have ha : a ≤ 1/2 := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℚ) B]
  have hw (A) : 0 ≤ w A := by unfold w wt; positivity
  have half (i) : ∑ A ∈ Q.filter (fun A => col A = i), w A = 1/2 := by
    rw [show w = wt Q col from rfl, wt_color]
    have hp : (0 : ℚ) < count Q col i := by exact_mod_cast pos i
    field_simp
  have total : ∑ A ∈ Q, w A = 1 := by rw [split_sum Q col, half, half]; norm_num
  have cont (R : Finset (Finset α)) (s : R ⊆ Q) (loss : ∑ A ∈ R, w A ≤ 1-a) :=
    next R s (step Q col R s pos B loss)
  have smaller {R S : Finset (Finset α)} (s : R ⊆ S) : ∑ A ∈ R, w A ≤ ∑ A ∈ S, w A :=
    sum_le_sum_of_subset_of_nonneg s fun A _ _ => hw A
  let T := (Q.biUnion id).filter (fun e => 1-a < ∑ A ∈ Q.filter (e ∈ ·), w A)
  let miss := Q.filter (fun A => ¬T ⊆ A)
  have rep : ∀ A ∈ miss, ∃ e ∈ T, e ∉ A := by
    intro A hA
    exact not_subset.mp (mem_filter.mp hA).2
  let M := miss.attach
  let r := fun A : ↥miss => (rep A A.property).choose
  let ok := fun x : Finset α => ∀ A : ↥miss, r A ∈ x
  let D := fun x y : Finset α => x ∩ y ∈ Q
  let F := fun x y : Finset α => col (x ∩ y)
  have fail (bob : Bool) : Can (c+L) (fun x y => D x y ∧ ¬ok (Can.side bob x y)) F := by
    refine Can.send bob L M (fun A z => r A ∉ z) ?_ ?_ ?_
    · simpa [M] using ((card_filter_le Q _).trans ((card_le_card sub).trans size) : miss.card ≤ 2^L)
    · intro x y h
      obtain ⟨A, hA⟩ := not_forall.mp h.2
      exact ⟨A, mem_attach _ _, hA⟩
    · intro A _
      have ht : r A ∈ T := (rep A A.property).choose_spec.1
      have heavy := (mem_filter.mp ht).2
      refine (cont (Q.filter (r A ∉ ·)) (filter_subset _ _) ?_).mono le_rfl ?_
      · have split := sum_filter_add_sum_filter_not Q (fun S => r A ∈ S) w
        linarith
      · intro x y h
        refine mem_filter.mpr ⟨h.1.1, fun he => h.2 ?_⟩
        cases bob
        · exact (mem_inter.mp he).1
        · exact (mem_inter.mp he).2
  let U := Q.filter (T ⊆ ·)
  have us : U ⊆ Q := filter_subset _ _
  have ul : U.card ≤ 2^L := (card_le_card (us.trans sub)).trans size
  let N := fun S : Finset α => U.filter (fun A => ¬Disjoint (A \ T) (S \ T))
  let heavy := fun S => a ≤ ∑ A ∈ N S, w A
  have trace (S : Finset α) (hs : heavy S) (I : Finset α) :
      ∑ A ∈ U.filter (fun A => A ∩ S = I ∩ S), w A ≤ 1-a := by
    by_cases ht : I ∩ S ⊆ T
    · have s : U.filter (fun A => A ∩ S = I ∩ S) ⊆ Q \ N S := by
        intro A h
        obtain ⟨hu, he⟩ := mem_filter.mp h
        refine mem_sdiff.mpr ⟨us hu, fun hn => (mem_filter.mp hn).2 ?_⟩
        exact Finset.disjoint_left.mpr fun e ha hb => (mem_sdiff.mp ha).2
          (ht (he ▸ mem_inter.mpr ⟨(mem_sdiff.mp ha).1, (mem_sdiff.mp hb).1⟩))
      have hn : N S ⊆ Q := (filter_subset _ _).trans us
      have eq := sum_sdiff hn (f := w)
      change a ≤ ∑ A ∈ N S, w A at hs
      linarith [smaller s]
    obtain ⟨e, he, ht⟩ := not_subset.mp ht
    have s : U.filter (fun A => A ∩ S = I ∩ S) ⊆ Q.filter (e ∈ ·) := by
      intro A h
      obtain ⟨hu, eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨us hu, (mem_inter.mp (eq.symm ▸ he : e ∈ A ∩ S)).1⟩
    refine (smaller s).trans (le_of_not_gt fun h => ht (mem_filter.mpr ⟨?_, h⟩))
    by_contra hne
    have empty : Q.filter (e ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA =>
      hne (mem_biUnion.mpr ⟨A, (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩)
    rw [empty, sum_empty] at h
    linarith
  have second : Can (c+L+L+1) (fun x y => x ∩ y ∈ U) F := by
    refine Can.ask false (fun x => ∃ S ∈ U, heavy S ∧ S ⊆ x) ?_ ?_
    · refine Can.send false L U (fun S x => heavy S ∧ S ⊆ x) ul (fun _ _ h => h.2) ?_
      intro S _
      refine Can.send true L U (fun I y => y ∩ S = I ∩ S) ul ?_ ?_
      · intro x y h
        refine ⟨x ∩ y, h.1.1, ?_⟩
        change y ∩ S = x ∩ y ∩ S
        rw [inter_comm x, inter_assoc, inter_eq_right.mpr (show S ⊆ x from h.2.2)]
      · intro I _
        by_cases hs : heavy S
        · refine (cont _ ((filter_subset _ _).trans us) (trace S hs I)).mono le_rfl ?_
          intro x y h
          refine mem_filter.mpr ⟨h.1.1.1, ?_⟩
          rw [inter_comm x, inter_assoc, inter_eq_right.mpr (show S ⊆ x from h.1.2.2)]
          exact h.2
        · exact Can.constant false fun _ _ h => absurd h.1.2.1 hs
    · have loss := light_loss P Q col T B w (fun A _ => hw A) sub half no
      refine (cont _ ((filter_subset _ _).trans us) loss).mono (by omega) ?_
      intro x y h
      exact mem_filter.mpr ⟨h.1, lt_of_not_ge fun hs => h.2 ⟨x ∩ y, h.1, hs, inter_subset_left⟩⟩
  rw [show c + (2*L+3) = c+L+L+1+1+1 by omega]
  refine Can.ask false ok (Can.ask true ok ?_ ?_) ((fail false).mono (by omega) fun _ _ => id)
  · refine second.mono le_rfl ?_
    intro x y h
    refine mem_filter.mpr ⟨h.1.1, ?_⟩
    by_contra hn
    let A : ↥miss := ⟨x ∩ y, mem_filter.mpr ⟨h.1.1, hn⟩⟩
    exact (rep A A.property).choose_spec.2 (mem_inter.mpr ⟨h.1.2 A, h.2 A⟩)
  · exact (fail true).mono (by omega) fun _ _ h => ⟨h.1.1, h.2⟩

/-- Run phases only while both colours remain. The envelope is indexed by
the number of phases already taken, not by the remaining depth of a branch. -/
theorem upper (no : ∀ T l, ¬ IsWitness P col T (B+1) l) (hd : 2 ≤ P.card) :
    ∃ t : Tree (Finset α) (Finset α) Bool,
      (t.depth : ℝ) ≤ (8 * ((B : ℝ)+1) * Real.log ((P.card : ℝ)/2) + 1) *
        (2 * (Nat.clog 2 P.card : ℝ) + 3) ∧
      ∀ x y, x ∩ y ∈ P → t.eval x y = col (x ∩ y) := by
  let L := Nat.clog 2 P.card
  let a := 1 / (4 * ((B : ℝ) + 1))
  let Φ := fun k : ℕ => (1-a)^k * (P.card : ℝ)^2 / 4
  let R := 8 * ((B : ℝ)+1) * Real.log ((P.card : ℝ)/2)
  let N := ⌊R⌋₊ + 1
  have nonneg : 0 ≤ R := by
    have h : 2 ≤ (P.card : ℝ) := by exact_mod_cast hd
    have := Real.log_nonneg (show 1 ≤ (P.card : ℝ)/2 by linarith)
    unfold R
    positivity
  have ha : 0 ≤ 1-a := by
    unfold a
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) B]
  have init : Φ 0 ≤ (P.card : ℝ)^2 / 4 := by simp [Φ]
  have stepΦ (j) : Φ (j+1) = (1-a) * Φ j := by unfold Φ; ring
  have run (n k : ℕ) (hn : k+n = N) (U : Finset (Finset α)) (hu : U ⊆ P)
      (bd : potential U col ≤ Φ k) :
      Can (n * (2*L+3)) (fun x y => x ∩ y ∈ U) (fun x y => col (x ∩ y)) := by
    induction n generalizing k U
    all_goals
      by_cases hp : ∀ c, 0 < count U col c
      case neg =>
        obtain ⟨i, hi⟩ := not_forall.mp hp
        refine Can.constant (!i) fun x y h => ?_
        have hne : col (x ∩ y) ≠ i := fun he => hi (card_pos.mpr ⟨_, mem_filter.mpr ⟨h, he⟩⟩)
        cases i <;> cases he : col (x ∩ y) <;> simp_all only [ne_eq, not_true_eq_false, Bool.not_true, Bool.not_false]
    · have lo : 1 ≤ potential U col := by
        have hf : (1 : ℝ) ≤ count U col false := by exact_mod_cast hp false
        have ht : (1 : ℝ) ≤ count U col true := by exact_mod_cast hp true
        exact one_le_mul_of_one_le_of_one_le hf ht
      have hc : (k : ℝ) ≤ R := phases_le_packing B P.card Φ init (fun j => (stepΦ j).le) k (lo.trans bd)
      have he : k = ⌊R⌋₊ + 1 := hn
      rw [he, Nat.cast_add, Nat.cast_one] at hc
      exact absurd hc (not_le.mpr (Nat.lt_floor_add_one R))
    · rename_i n ih
      rw [Nat.succ_mul]
      refine phase_tree U col P B hu hp no _ L (Nat.le_pow_clog one_lt_two _) ?_
      intro V hv hs
      exact ih (k+1) (by omega) V (hv.trans hu) (by rw [stepΦ]; exact hs.trans (mul_le_mul_of_nonneg_left bd ha))
  have start : potential P col ≤ Φ 0 := by
    simp only [Φ, pow_zero, one_mul]
    refine potential_init _ _ _ ?_
    simpa [count] using (split_sum P col (fun _ => (1 : ℕ))).symm
  obtain ⟨t, ht, he⟩ := run N 0 (by omega) P subset_rfl start
  refine ⟨t, ?_, he⟩
  have bound : (t.depth : ℝ) ≤ (N : ℝ) * (2 * (L : ℝ) + 3) := by exact_mod_cast ht
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa only [N, Nat.cast_add, Nat.cast_one] using add_le_add_left (Nat.floor_le nonneg) (1 : ℝ)

end Pool
end IntersectionProtocol
