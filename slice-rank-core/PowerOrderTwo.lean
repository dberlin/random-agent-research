module

public import PowerIterationGraph
public import PowerOrderTwoMatrix

/-! The sharper order-two clause of Theorem 32, for the actual maximum on
valid boxes and minimum over completions. No nonemptiness of either side is needed. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I L F : Type} [Field F] {X : I → Type}

namespace OrderTwo

variable {i j : I} (axes : ∀ k : I, k = i ∨ k = j)

private def pair (x : X i) (y : X j) (k : I) : X k :=
  if h : k = i then h.symm ▸ x else ((axes k).resolve_left h).symm ▸ y

private theorem left (x : X i) (y : X j) : pair axes x y i = x := by
  simp [pair]

private theorem right (ne : i ≠ j) (x : X i) (y : X j) : pair axes x y j = y := by
  simp [pair,ne.symm]

private theorem recover (ne : i ≠ j) (x : ∀ k, X k) : pair axes (x i) (x j) = x := by
  funext k
  rcases axes k with h|h
  · subst k; exact left axes _ _
  · subst k; exact right axes ne _ _

variable [Fintype I] [Nonempty I] [∀ k, Fintype (X k)]

include axes in
/-- Pulling back a decomposition along a rectangular array gives a matrix
factorization with one product for each slice, whichever axis the slice uses. -/
private theorem minor_le (T : (∀ k, X k) → F) {J : Type} [Fintype J] [DecidableEq J]
    (u : J → J → ∀ k, X k) (row : ∀ a b d, u a b i = u a d i)
    (col : ∀ a b d, u a b j = u d b j)
    (nz : (Matrix.of fun a b => T (u a b)).det ≠ 0) : Fintype.card J ≤ Rect.rank T := by
  obtain empty | nonempty := isEmpty_or_nonempty J
  · rw [Fintype.card_eq_zero_iff.mpr empty]; exact Nat.zero_le _
  obtain ⟨d⟩ := nonempty
  obtain ⟨D⟩ := (Rect.has_rank T).1
  have term (t : Fin (Rect.rank T)) : ∃ p q : J → F, ∀ a b,
      D.factor t (u a b (D.slot t)) * D.rest t (u a b) = p a * q b := by
    rcases axes (D.slot t) with h|h
    · refine ⟨fun a => D.factor t (u a d (D.slot t)),fun b => D.rest t (u d b),?_⟩
      intro a b
      exact congrArg₂ (· * ·) (congrArg (D.factor t) (by rw [h]; exact row a b d))
        (D.away t _ _ fun k hk => by
          rw [(axes k).resolve_left (fun e => hk (e.trans h.symm))]; exact col a b d)
    · refine ⟨fun a => D.rest t (u a d),fun b => D.factor t (u d b (D.slot t)),?_⟩
      intro a b
      rw [mul_comm]
      exact congrArg₂ (· * ·) (D.away t _ _ fun k hk => by
          rw [(axes k).resolve_right (fun e => hk (e.trans h.symm))]; exact row a b d)
        (congrArg (D.factor t) (by rw [h]; exact col a b d))
  choose p q eq using term
  let P := Matrix.of fun a t => p t a
  let Q := Matrix.of q
  have prod : (Matrix.of fun a b => T (u a b)) = P * Q := by
    ext a b
    rw [Matrix.of_apply,D.eq_sum,Matrix.mul_apply]
    exact sum_congr rfl fun t _ => eq t a b
  rw [← Matrix.rank_of_det_ne_zero nz,prod]
  exact (Matrix.rank_mul_le_left _ _).trans (P.rank_le_card_width.trans_eq (Fintype.card_fin _))

private theorem box_bound (G : SimpleGraph I) (ne : i ≠ j) (label : ∀ k, X k → L)
    (T : (∀ k, X k) → F) (J : Type) [Fintype J] [DecidableEq J] (r : J → X i) (c : J → X j)
    (sep : ∀ a b, label i (r a) ≠ label j (c b))
    (nz : (Matrix.of fun a b => T (pair axes (r a) (c b))).det ≠ 0) :
    Fintype.card J ≤ testRank G.Adj label T := by
  let S (k : I) := univ.image fun a => pair axes (r a) (c a) k
  have ok : ValidBox G.Adj label S := by
    intro z k l h
    have cross : label i (z i).val ≠ label j (z j).val := by
      obtain ⟨a,_,ha⟩ := mem_image.mp (z i).property
      obtain ⟨b,_,hb⟩ := mem_image.mp (z j).property
      rw [← ha,← hb,left,right axes ne]
      exact sep a b
    rcases axes k with e|e <;> rcases axes l with e'|e' <;> subst k <;> subst l
    · exact (h.ne rfl).elim
    · exact cross
    · exact cross.symm
    · exact (h.ne rfl).elim
  have mem (a b : J) (k : I) : pair axes (r a) (c b) k ∈ S k := by
    rcases axes k with e|e
    · subst k; exact mem_image.mpr ⟨a,mem_univ _,by simp only [left]⟩
    · subst k; exact mem_image.mpr ⟨b,mem_univ _,by simp only [right axes ne]⟩
  let u (a b : J) (k : I) : S k := ⟨_,mem a b k⟩
  refine le_trans (minor_le axes (box T S ()) u ?_ ?_ nz)
    ((testRank_greatest G.Adj label T).2 ⟨S,ok,rfl⟩)
  · intro a b d; apply Subtype.ext; simp only [u,left]
  · intro a b d; apply Subtype.ext; simp only [u,right axes ne]

include axes in
private theorem edge (G : SimpleGraph I) (adj : G.Adj i j) (label : ∀ k, X k → L)
    (inj : ∀ k, Function.Injective (label k)) (T : (∀ k, X k) → F) :
    completionRank G.Adj label T ≤ 3 * testRank G.Adj label T := by
  let M : Matrix (X i) (X j) F := Matrix.of fun x y => T (pair axes x y)
  obtain ⟨K,_,P,Q,size,agree⟩ := matrix_completion M (label i) (label j) (inj i) (inj j)
    (testRank G.Adj label T) (box_bound axes G adj.ne label T)
  let W (x : ∀ k, X k) := ∑ t, P (x i) t * Q t (x j)
  have good (x : ∀ k, X k) (h : Valid G.Adj label x) : W x = T x := by
    exact (agree _ _ (h i j adj)).trans (congrArg T (recover axes adj.ne x))
  refine ((completionRank_least G.Adj label T).2 ⟨W,good,rfl⟩).trans (le_trans ?_ size)
  let e := (Fintype.equivFin K).symm
  refine (Rect.has_rank W).2 _ ⟨⟨fun _ => i,fun t x => P x (e t),fun t x => Q (e t) (x j),
    fun t _ _ h => congrArg (Q (e t)) (h j adj.ne.symm),?_⟩⟩
  exact fun x => (e.sum_comp (fun t => P (x i) t * Q t (x j))).symm

end OrderTwo

variable [Fintype I] [Nonempty I] [∀ k, Fintype (X k)]

/-- Without an edge the full box is valid, in any positive order. -/
theorem theorem32_no_edges (G : SimpleGraph I) (none : ∀ i j, ¬ G.Adj i j)
    (label : ∀ k, X k → L) (T : (∀ k, X k) → F) :
    completionRank G.Adj label T = testRank G.Adj label T := by
  refine le_antisymm ?_ (testRank_le_completionRank G.Adj label T)
  let S (k : I) : Finset (X k) := univ
  have ok : ValidBox G.Adj label S := fun _ i j h => (none i j h).elim
  refine ((completionRank_least G.Adj label T).2 ⟨T,fun _ _ => rfl,rfl⟩).trans
    (le_trans ?_ ((testRank_greatest G.Adj label T).2 ⟨S,ok,rfl⟩))
  obtain ⟨D⟩ := (Rect.has_rank (box T S ())).1
  let lift (k : I) (v : X k) : S k := ⟨v,mem_univ _⟩
  refine (Rect.has_rank T).2 _ ⟨⟨D.slot,fun t v => D.factor t (lift _ v),
    fun t x => D.rest t (fun k => lift k (x k)),?_,fun x => D.eq_sum (fun k => lift k (x k))⟩⟩
  exact fun t _ _ h => D.away t _ _ fun k hk => congrArg (lift k) (h k hk)

/-- The sharper order-two factor holds over every field, with arbitrary
within-axis injective labels and no restriction on the sizes of the sides. -/
theorem theorem32_order_two (G : SimpleGraph I) (hd : Fintype.card I = 2)
    (label : ∀ k, X k → L) (inj : ∀ k, Function.Injective (label k)) (T : (∀ k, X k) → F) :
    completionRank G.Adj label T ≤ 3 * testRank G.Adj label T := by
  by_cases he : ∃ i j, G.Adj i j
  · obtain ⟨i,j,adj⟩ := he
    have all : ({i,j} : Finset I) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [hd,adj.ne]
    have axes (k : I) : k = i ∨ k = j := by
      have hk : k ∈ ({i,j} : Finset I) := all.symm ▸ mem_univ k
      simpa only [mem_insert,mem_singleton] using hk
    exact OrderTwo.edge axes G adj label inj T
  rw [theorem32_no_edges G (fun i j h => he ⟨i,j,h⟩) label T]
  omega

#check theorem32_no_edges
#print axioms theorem32_no_edges
#check theorem32_order_two
#print axioms theorem32_order_two
end SliceCore.TensorTransport.Power
