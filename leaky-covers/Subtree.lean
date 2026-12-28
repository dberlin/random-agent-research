module

public import Assembly

@[expose] public section

/-! Disjoint leaf names, including unreachable leaves.  The tested path may even
contain opposite literals; the parity check treats them as separate positions. -/
namespace LeakyCovers.Locate
open Finset
open scoped Classical
noncomputable section

variable {I G : Type*} {J : Type} [Fintype J]

def agrees (S : Finset (I × Bool)) (x : Input I) : Prop :=
  ∀ j ∈ S, x j.1 = j.2

def mass (w : J → ℝ) (p : J → Bool) := ∑ i, if p i then w i else 0

/-- The witness `p` is a membership prediction on leaf *names*, not labels. -/
structure Catalog (f : Input I → G) (J : Type) [Fintype J] where
  name : Input I → J
  label : J → G
  exact : ∀ x, label (name x) = f x
  cut : ∀ (w : J → ℝ) (b : ℝ), b ≤ ∑ i, w i →
    ∃ (S : Finset (I × Bool)) (p : J → Bool),
      (∀ x, p (name x) = true ↔ agrees S x) ∧ b ≤ mass w p ∧
      (mass w p ≤ 2*b ∨ ∀ i j, p i = true → p j = true → i = j)

private def branch {K : Type} [Fintype K] {f g : Input I → G} (i : I)
    (l : Catalog f J) (r : Catalog g K) :
    Catalog (fun x => if x i then f x else g x) (J ⊕ K) where
  name x := if x i then .inl (l.name x) else .inr (r.name x)
  label := Sum.elim l.label r.label
  exact x := by cases x i <;> simp [l.exact, r.exact]
  cut w b hb := by
    by_cases small : (∑ j, w j) ≤ 2*b
    · exact ⟨∅, fun _ => true, by simp [agrees], by simpa [mass] using hb,
        Or.inl (by simpa [mass] using small)⟩
    rw [Fintype.sum_sum_type] at small
    by_cases hl : b ≤ ∑ j, w (.inl j)
    · obtain ⟨S, p, member, lo, hi⟩ := l.cut _ b hl
      refine ⟨insert (i,true) S, Sum.elim p (fun _ => false), ?_, ?_, ?_⟩
      · intro x
        cases h : x i <;> simp [h, member, agrees]
      · simpa [mass, Fintype.sum_sum_type] using! lo
      · rcases hi with hi | hi
        · exact Or.inl (by simpa [mass, Fintype.sum_sum_type] using! hi)
        · right
          rintro (a | a) (c | c) ha hc <;> simp_all only [Sum.elim_inl, Sum.elim_inr,
            Bool.false_eq_true, Sum.inl.injEq]
          exact hi a c ha hc
    · have hr : b ≤ ∑ j, w (.inr j) := by linarith
      obtain ⟨S, p, member, lo, hi⟩ := r.cut _ b hr
      refine ⟨insert (i,false) S, Sum.elim (fun _ => false) p, ?_, ?_, ?_⟩
      · intro x
        cases h : x i <;> simp [h, member, agrees]
      · simpa [mass, Fintype.sum_sum_type] using! lo
      · rcases hi with hi | hi
        · exact Or.inl (by simpa [mass, Fintype.sum_sum_type] using! hi)
        · right
          rintro (a | a) (c | c) ha hc <;> simp_all only [Sum.elim_inl, Sum.elim_inr,
            Bool.false_eq_true, Sum.inr.injEq]
          exact hi a c ha hc

theorem catalog (t : Tree I G) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = t.leaves ∧ Nonempty (Catalog t.run J) := by
  induction t with
  | leaf d =>
    refine ⟨Unit, inferInstance, by simp [Tree.leaves],
      ⟨⟨fun _ => (), fun _ => d, fun _ => rfl, ?_⟩⟩⟩
    intro w b hb
    exact ⟨∅, fun _ => true, by simp [agrees], by simpa [mass] using hb,
      Or.inr (fun _ _ _ _ => Subsingleton.elim _ _)⟩
  | query i l r ih ir =>
    obtain ⟨J, fj, hj, ⟨L⟩⟩ := ih
    obtain ⟨K, fk, hk, ⟨R⟩⟩ := ir
    exact ⟨J ⊕ K, inferInstance, by simp [hj, hk, Tree.leaves], ⟨branch i L R⟩⟩

/-- For the true leaf `j`, measure the mass with the opposite prediction. -/
def opposite (w : J → ℝ) (p : J → Bool) (j : J) :=
  ∑ i, if p i = p j then 0 else w i

lemma separate {f : Input I → G} (C : Catalog f J) (w : J → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (S : Finset (I × Bool)) (p : J → Bool),
      (∀ x, p (C.name x) = true ↔ agrees S x) ∧
      ∀ j, (∑ i, w i) - w j ≤ 3 * opposite w p j := by
  let W := ∑ i, w i
  have pos : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
  obtain ⟨S, p, test, lo, hi⟩ := C.cut w (W/3) (by change W/3 ≤ W; linarith)
  refine ⟨S, p, test, fun j => ?_⟩
  change W - w j ≤ _
  cases hj : p j with
  | false =>
    have h : opposite w p j = mass w p := by
      unfold opposite mass
      exact sum_congr rfl fun i _ => by cases p i <;> simp [hj]
    rw [h]; linarith [hw j]
  | true =>
    have h : opposite w p j + mass w p = W := by
      unfold opposite mass W
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by cases p i <;> simp [hj]
    rcases hi with hi | hi
    · linarith [hw j]
    · have one : mass w p = w j := by
        unfold mass
        rw [sum_eq_single j, ite_eq_left hj]
        · exact fun i _ hij => ite_eq_right (fun hp => hij (hi i j hp hj))
        · simp
      have nonneg : 0 ≤ opposite w p j := sum_nonneg fun i _ => by
        split <;> first | exact le_rfl | exact (hw i).le
      linarith

end
end LeakyCovers.Locate
