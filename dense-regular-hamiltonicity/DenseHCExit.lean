module

public import DenseHCReach
public import DenseHCLight

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] {Q : DGraph V}

omit [Fintype V] in
theorem Partial.tally_rows (h : Partial Q) (P : V → V → Prop) :
    tally Q P = size (fun i => ∃ j, Q i j ∧ P i j) := by
  let X := {e : V × V // Q e.1 e.2 ∧ P e.1 e.2}
  let Y := {i : V // ∃ j, Q i j ∧ P i j}
  let f : X → Y := fun e => ⟨e.val.1,e.val.2,e.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      have eq : a.val.1 = b.val.1 := congrArg Subtype.val he
      apply Subtype.ext
      exact Prod.ext eq (h.row (eq ▸ a.2.1) b.2.1)
    · rintro ⟨i,j,e⟩; exact ⟨⟨(i,j),e⟩,rfl⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (Equiv.ofBijective f bij))

theorem Partial.image_bound (h : Partial Q) (X : V → Prop) :
    size (fun j => ∃ i, X i ∧ Q i j) ≤ size X := by
  let Y := {j // ∃ i, X i ∧ Q i j}
  have ex : ∀ j : Y, ∃ i, X i ∧ Q i j.val := fun j => j.2
  choose f hf using ex
  let g : Y → Subtype X := fun j => ⟨f j,(hf j).1⟩
  have inj : Function.Injective g := by
    intro a b eq
    have he : f a = f b := congrArg Subtype.val eq
    exact Subtype.ext (h.row (he ▸ (hf a).2) (hf b).2)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g inj)

theorem size_mem (B : Finset V) : size (fun i => i ∈ B) = B.card := by
  rw [size_nat,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [show (univ.filter fun i => i ∈ B) = B by ext; simp]

namespace Phase
variable {d : Phase V I} {p : I} {r : ℕ}

def Out (d : Phase V I) (Q : DGraph V) (S : I → Prop) (i : V) :=
  S (d.child.row i) ∧ ∃ j, Q i j ∧ ¬ S (d.child.col j)

noncomputable def exposed (d : Phase V I) (Q : DGraph V) (p : I) (S : I → Prop) (r : ℕ) :=
  size (fun i => d.Out Q S i ∧ d.Ready Q p r i)

noncomputable def outgoing (d : Phase V I) (S : I → Prop) :=
  Flow.rect d.W (fun i => S (d.child.row i)) (fun j => ¬ S (d.child.col j))

noncomputable def incoming (d : Phase V I) (S : I → Prop) :=
  Flow.rect d.W (fun i => ¬ S (d.child.row i)) (fun j => S (d.child.col j))

noncomputable def inside (d : Phase V I) (S : I → Prop) :=
  Flow.total d.W (fun i j => S (d.child.row i) ∧ ¬ S (d.child.col j) ∧
    d.parent (d.child.row i) = d.parent (d.child.col j))

/-- It is unnecessary to guess in advance which parent splits. Any union of
entire parents has deficit zero. All inter-parent mass is discarded. -/
theorem inside_lower {C L : ℝ} {B : Finset V} (u : Flow.Uniform d.W C)
    (h : Partial Q) {S : I → Prop} (hd : 0 < deficit d.child Q S)
    (heavy : L ≤ d.outgoing S ∨ L ≤ d.incoming S)
    (rev : ∀ i j, Q i j → ¬ S (d.child.row i) → S (d.child.col j) → i ∈ B) :
    max (size (d.Out Q S)) L ≤ d.inside S + B.card +
      Flow.crossing d.W (d.child.map d.parent) := by
  have cut := u.cut (fun i => S (d.child.row i)) (fun j => S (d.child.col j))
  change _ = d.outgoing S - d.incoming S at cut
  rw [deficit_cut h,cut,h.tally_rows,h.tally_rows] at hd
  have out : size (fun i => ∃ j, Q i j ∧ S (d.child.row i) ∧ ¬ S (d.child.col j)) =
      size (d.Out Q S) := by
    apply size_eq
    intro i
    exact ⟨fun ⟨j,e,si,sj⟩ => ⟨si,j,e,sj⟩,fun ⟨si,j,e,sj⟩ => ⟨j,e,si,sj⟩⟩
  rw [out] at hd
  have back : size (fun i => ∃ j, Q i j ∧ ¬ S (d.child.row i) ∧ S (d.child.col j)) ≤ B.card := by
    rw [← size_mem B]
    exact size_mono fun i ⟨j,e,hi,hj⟩ => rev i j e hi hj
  have split : d.outgoing S ≤ d.inside S + Flow.crossing d.W (d.child.map d.parent) := by
    apply Flow.total_union u.nonneg
    intro i j hij
    exact or_iff_not_imp_right.mpr fun he => ⟨hij.1,hij.2,Classical.byContradiction he⟩
  have nn : 0 ≤ d.incoming S := Flow.total_nonneg u.nonneg _
  have nb := size_nonneg (d.Out Q S)
  have nnB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  apply max_le
  · linarith
  · rcases heavy with h1|h2 <;> linarith

/-- Per-row histories cost only two lists of length r. When the row lies
outside the support of Q its chosen history starts there. For all other rows
we may discard the support square at once. -/
theorem exception_lists (S : I → Prop) (closed : ∀ v, d.Reach Q p (r + 2) v → S v)
    (loops : ∀ i, ¬ 0 < d.W i i) :
    ∃ Z : V → Finset V, (∀ i, (Z i).card ≤ 2 * r) ∧
      ∀ i j, d.Ready Q p r i → d.New i j → ¬ S (d.child.col j) → j ∉ Z i →
      (Isolate Q i ∨ Isolate Q j) →
      ∃ a, (d.Out Q S a ∧ d.Ready Q p (r + 2) a) ∧ Q a j := by
  have ex : ∀ i, ∃ B : Finset V, B.card ≤ 2 * r ∧
      (d.Ready Q p r i → ∀ j, d.New i j → ¬ S (d.child.col j) → j ∉ B →
      (Isolate Q i ∨ Isolate Q j) → ∃ a, (d.Out Q S a ∧ d.Ready Q p (r + 2) a) ∧ Q a j) := by
    intro i
    by_cases ready : d.Ready Q p r i
    · obtain ⟨W,w,free,iso⟩ := ready
      obtain ⟨A,B,ha,hb,eq⟩ := w.near.edits
      refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),?_⟩
      intro _ j new miss good single
      simp only [mem_union,not_or] at good
      have safe : StartCol W i ∨ EndRow W j :=
        single.imp iso fun hj k e => hj.1 _ ((eq j k (Or.inl good.1)).mp e)
      have ne : i ≠ j := fun e => loops j (e ▸ new.2.2.1)
      obtain ⟨a,e,ready'⟩ := usable w free new ne safe
        (fun k => eq k j (Or.inr good.2)) (fun reach => miss (closed _ reach))
      exact ⟨a,⟨⟨closed _ ready'.free.reach,j,e,miss⟩,ready'⟩,e⟩
    · exact ⟨∅,by simp,fun h => (ready h).elim⟩
  choose Z hz using ex
  exact ⟨Z,fun i => (hz i).1,fun i j hi => (hz i).2 hi j⟩

end Phase
end DenseHC.Factor
