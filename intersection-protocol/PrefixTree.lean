import Compose
import Sketch
import Light

/-! Lemma 14, including the floor, shortcut, finite sketch, and checked list of
whole labels. Correctness is needed on the light inputs only. -/
namespace IntersectionProtocol.Layer
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def inputs (k : ℕ) (A : Finset (Finset α)) (x y : Finset α) :=
  x.card = k ∧ y.card = k ∧ x ∩ y ∈ A

def prefixBits (H L : ℕ) := 1 + 8*H*(L+1) + Buckets.bits (10*H+1) L + 1 + (L+3)

theorem prefix_tree (A I : Finset (Finset α)) (w : Finset α → α → ℝ) (k g s H L : ℕ)
    (hg : Fintype.card α = 2*k+g) (size : I.card ≤ 2^L)
    (lo : ∀ S ∈ I, s ≤ S.card) (hi : ∀ Z ∈ A, Z ∉ I → Z.card ≤ s)
    (nn : ∀ S ∈ I, ∀ x, 0 ≤ w S x) (tot : ∀ S ∈ I, mass (w S) univ = 1)
    (supp : ∀ S ∈ I, mass (w S) S = 1)
    (pos : ∀ Z ∈ A, ∑ S ∈ I, mass (w S) Z ≤ 4*(H : ℝ))
    (neg : ∀ U : Finset α, U.card ≤ g+s → ∑ S ∈ I, mass (w S) U ≤ 2*(H : ℝ)) :
    Can (prefixBits H L) (inputs k A) (fun x y => decide (x ∩ y ∈ I)) := by
  classical
  let a := fun x : Finset α => fun S => mass (w S) x
  let b := fun y : Finset α => fun S => 1 - mass (w S) y
  let val := fun x => ⌊4 * ∑ S ∈ I, a x S⌋
  let low := fun (n : ℤ) y => (n : ℝ)/4 - ∑ S ∈ I, b y S
  have rangeA (x S) (hs : S ∈ I) : 0 ≤ a x S ∧ a x S ≤ 1 := by
    refine ⟨sum_nonneg (fun z _ => nn S hs z), ?_⟩
    rw [← tot S hs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => nn S hs z
  have test (x y) (h : inputs k A x y) := prefix_test I w x y k g s (4*H) (2*H)
    h.1 h.2.1 hg lo (hi _ h.2.2) nn tot supp (pos _ h.2.2) neg
  let M := Icc (0 : ℤ) (4*I.card)
  have hm : M.card ≤ 2^(L+3) := by
    have card : M.card = 4*I.card+1 := by
      unfold M
      rw [Int.card_Icc]
      omega
    rw [card, pow_add]
    have := Nat.one_le_two_pow (n := L)
    omega
  obtain ⟨msg, est, correct⟩ := Buckets.sketch I (10*H+1) L (Nat.succ_pos _) size
  unfold prefixBits
  refine Can.send false (L+3) M (fun n x => val x = n) hm ?_ ?_
  · intro x y _
    refine ⟨val x, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (sum_nonneg fun S hs => (rangeA x S hs).1))
    · have hs : ∑ S ∈ I, a x S ≤ (I.card : ℝ) := by
        simpa using sum_le_sum (s := I) (f := a x) (g := fun _ => (1 : ℝ)) (fun S h => (rangeA x S h).2)
      have ht : (val x : ℝ) ≤ 4 * (I.card : ℝ) := (Int.floor_le _).trans (by linarith)
      exact_mod_cast ht
  intro n _
  refine Can.ask true (fun y => low n y < -(2*H) - 1/4) ?_ ?_
  · refine Can.constant true fun x y h => Eq.symm (decide_eq_true ?_)
    apply (test x y h.1.1).1
    change low (val x) y < _
    rw [show val x = n from h.1.2]
    exact h.2
  · refine Can.send false (Buckets.bits (10*H+1) L) univ (fun m x => msg (a x) = m)
      (by rw [card_univ, Buckets.alphabet]) (fun x _ _ => ⟨msg (a x), mem_univ _, rfl⟩) ?_
    intro m _
    let list := fun y => names I (est m (b y)) y
    have decode (x y) (hd : inputs k A x y) (hn : val x = n)
        (hl : ¬low n y < -(2*H) - 1/4) (he : msg (a x) = m) :
        (list y).card ≤ 8*H ∧ ((∃ S ∈ list y, S ⊆ x) ↔ x ∩ y ∈ I) := by
      have hlow : -(2*(H : ℝ)) - 1/4 ≤ lower I w x y := by
        change _ ≤ low (val x) y
        rw [hn]
        exact le_of_not_gt hl
      obtain ⟨hs, hest⟩ := (test x y hd).2 hlow
      have hv : Buckets.valid I (10*H+1) (a x) (b y) := by
        refine ⟨rangeA x, ?_⟩
        change ∑ S ∈ I, |score (w S) x y| ≤ _
        push_cast
        linarith
      have err := correct (a x) (b y) hv
      rw [he] at err
      obtain ⟨hc, iff⟩ := hest _ err
      refine ⟨?_, iff⟩
      have h : ((list y).card : ℝ) ≤ 8*H := by unfold list; linarith
      exact_mod_cast h
    refine Can.report L (8*H) I size list ?_ ?_
    · intro x y h
      exact ⟨filter_subset _ _, (decode x y h.1.1.1 h.1.1.2 h.1.2 h.2).1⟩
    intro S
    have iff (x y) (hd : inputs k A x y) (hn : val x = n) (hl : ¬low n y < -(2*H) - 1/4)
        (he : msg (a x) = m) (hs : list y = S) : (∃ R ∈ S, R ⊆ x) ↔ x ∩ y ∈ I := by
      rw [← hs]; exact (decode x y hd hn hl he).2
    refine Can.ask false (fun x => ∃ R ∈ S, R ⊆ x) (Can.constant true ?_) (Can.constant false ?_)
    · intro x y h
      obtain ⟨⟨⟨⟨⟨hd, hn⟩, hl⟩, he⟩, hs⟩, hp⟩ := h
      exact (decide_eq_true ((iff x y hd hn hl he hs).mp hp)).symm
    · intro x y h
      obtain ⟨⟨⟨⟨⟨hd, hn⟩, hl⟩, he⟩, hs⟩, hp⟩ := h
      exact (decide_eq_false (mt (iff x y hd hn hl he hs).mpr hp)).symm
end IntersectionProtocol.Layer
