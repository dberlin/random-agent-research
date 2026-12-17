module
public import RepairCone
@[expose] public section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Weights (I : Type) := Finset I → ℝ

def dimension (n : ℕ) := 1 + n + n.choose 2

def tests (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  insert ∅ ((univ ×ˢ univ).image (fun p : I × I => {p.1,p.2}))

abbrev Mon (I : Type) [Fintype I] [DecidableEq I] := ↥(tests I)

@[simp] theorem mem_tests (S : Finset I) : S ∈ tests I ↔ S.card ≤ 2 := by
  constructor
  · intro h; rcases mem_insert.mp h with h|h
    · subst S; simp
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    exact (card_insert_le _ _).trans (by simp)
  · intro h
    rcases show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega with h|h|h
    · rw [card_eq_zero.mp h]; exact mem_insert_self _ _
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,i),by simp,by simp⟩)
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,j),by simp,rfl⟩)

theorem card_tests (I : Type) [Fintype I] [DecidableEq I] : (tests I).card = dimension (Fintype.card I) := by
  let f := fun k => (univ : Finset I).powersetCard k
  have h : tests I = (f 0 ∪ f 1) ∪ f 2 := by
    ext S; simp only [mem_tests,mem_union,f,mem_powersetCard,subset_univ,true_and]; omega
  have h1 : Disjoint (f 0) (f 1) := by rw [disjoint_left]; simp [f]
  have h2 : Disjoint (f 0 ∪ f 1) (f 2) := by rw [disjoint_left]; simp [f]; intros; omega
  rw [h,card_union_of_disjoint h2,card_union_of_disjoint h1]
  simp [dimension,f]

theorem card_mon (I : Type) [Fintype I] [DecidableEq I] : Fintype.card (Mon I) = dimension (Fintype.card I) := by
  rw [Fintype.card_coe,card_tests]

theorem tests_bound (I : Type) [Fintype I] [DecidableEq I] :
    (tests I).card ≤ 1 + Fintype.card I * Fintype.card I := by
  unfold tests
  apply (card_insert_le _ _).trans
  rw [Nat.add_comm 1]; exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

def entry (x : Finset I) (j : Mon I) : ℤ := if j.val ⊆ x then 1 else 0

noncomputable section

def feature (x : Finset I) (j : Mon I) : ℝ := entry x j

def moment (p : Weights I) (s : Finset I) := ∑ x, if s ⊆ x then p x else 0

def same (p q : Weights I) := Finite.image feature p = Finite.image feature q

def improve (p q : Weights I) := same p q ∧ negative q < negative p

def repairable (p : Weights I) := ∃ q, same p q ∧ ∀ x, 0 ≤ q x

def probability (p : Weights I) := (∑ x, p x) = 1 ∧ ∀ x, 0 ≤ p x

def oneNegative (p : Weights I) (z : Finset I) := p z < 0 ∧ ∀ x, x ≠ z → 0 ≤ p x

def changed (p q : Weights I) := univ.filter (fun x => p x ≠ q x)

@[simp] theorem feature_eq (x : Finset I) (j : Mon I) : feature x j = if j.val ⊆ x then 1 else 0 := by
  simp [feature,entry]

theorem eval_moment (p : Weights I) (j : Mon I) : Finite.image feature p j = moment p j.val := by
  simp [Finite.image,dot,feature_eq,moment]

theorem same_iff {p q : Weights I} : same p q ↔ ∀ s : Finset I, s.card ≤ 2 → moment p s = moment q s := by
  constructor
  · intro h s hs; simpa only [eval_moment] using congrFun h ⟨s,(mem_tests _).mpr hs⟩
  · intro h; funext j; rw [eval_moment,eval_moment]; exact h _ ((mem_tests _).mp j.property)

@[simp] theorem moment_empty (p : Weights I) : moment p ∅ = ∑ x, p x := by simp [moment]

theorem same.mass {p q : Weights I} (h : same p q) : (∑ x, p x) = ∑ x, q x := by
  simpa using same_iff.mp h ∅ (by simp)

theorem same_of_zero {p q : Weights I} : same p q ↔ Finite.image feature (q-p) = 0 := by
  unfold same; rw [← sub_eq_zero,← neg_eq_zero,neg_sub]
  have h : Finite.image feature (q-p) = Finite.image feature q - Finite.image feature p := by
    funext i; simp only [Finite.image,dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [h]
end
end SignedRepair.Cube
