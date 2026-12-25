module
public import FixedRead

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

/-- Use the first `m` slots per old occurrence at the last expansion. -/
def InRows (N m : ℕ) : List ℕ → ℕ → Prop
  | [], _ => False
  | t :: l, i => ∃ (s : Fin (weight (bits N) l)) (j : Group N) (z : Letter t),
    s.val < m * groups N ^ l.length ∧ i = (flatten N t _ ((s,()),j,z)).val

private theorem guard_rows {N t r n : ℕ} (cap : 2 * (groups N * alphabet t * r) ≤ N)
    (zero : Group N) :
    ∃ S : Finset (Fin N), S.card ≤ N / (2 * groups N) + n * (groups N * alphabet t) ∧
      ∀ (s : Fin r) (j : Group N) (z : Letter t), j = zero ∨ s.val < n →
        ∃ i ∈ S, (flatten N t r ((s,()),j,z)).val = i.val := by
  have fit : r * (groups N * alphabet t) ≤ N := by
    rw [mul_comm]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans cap
  let addr (s : Fin r) (j : Group N) (a : Letter t) : Fin N :=
    Fin.castLE fit (flatten N t r ((s, ()), j, a))
  let first := univ.image fun z : Fin r × Letter t => addr z.1 zero z.2
  let active := univ.image fun z : Fin (min n r) × Group N × Letter t =>
    addr (Fin.castLE (min_le_right n r) z.1) z.2.1 z.2.2
  refine ⟨first ∪ active, ?_, fun s j z h => ⟨addr s j z,?_,rfl⟩⟩
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · apply card_image_le.trans
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.le_div_iff_mul_le (by unfold groups; positivity)]
      rw [show r * alphabet t * (2 * groups N) = 2 * (groups N * alphabet t * r) by ring]
      exact cap
    · apply card_image_le.trans
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (min_le_left n r)
  · rcases h with rfl | hs
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨(s,z),mem_univ _,rfl⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(⟨s.val,lt_min hs s.isLt⟩,j,z),mem_univ _,rfl⟩))

/-- Guard group zero in every slot and all groups in the designated slots.
    If every guarded one lies in the prefix, a matching term stays inside it. -/
theorem row_guard {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (m : ℕ) {l : List ℕ}
    (head : l.head? = some 4) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t))
    (total : l.length * bits N + l.sum = budget N) :
    ∃ S : Finset (Fin N), S.card ≤ N / (2 * groups N) + m * alphabet 4 * groups N ^ l.length ∧
      (∀ i : Fin N, InRows N m l i.val → i ∈ S) ∧
      ∀ b : Choices N l, (∀ p, ∀ i : Fin N, keyAt v l b p = i.val →
        i ∈ S → InRows N m l i.val) →
      ∀ p, ∀ i : Fin N, keyAt v l b p = i.val → i ∈ S := by
  cases l with
  | nil => contradiction
  | cons t l =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst t
    have cap := (final_bounds large chain total).1
    let zero : Group N := ⟨0, by unfold groups; positivity⟩
    obtain ⟨S,size,mem⟩ := guard_rows (n:=m * groups N ^ l.length) cap zero
    have covered (i : Fin N) (hi : InRows N m (4 :: l) i.val) : i ∈ S := by
      obtain ⟨s,j,z,hs,h⟩ := hi
      obtain ⟨u,hu,e⟩ := mem s j z (.inr hs)
      exact (Fin.ext (h.trans e) : i = u).symm ▸ hu
    refine ⟨S,size.trans_eq ?_,covered,?_⟩
    · rw [List.length_cons, pow_succ]; ring
    intro b hit
    rintro ⟨p,j⟩ i hi
    let a := symbol v 4 (keyAt v l b.1 p) (b.2 p).2
    obtain ⟨u,hu,e⟩ := mem (b.2 p).1 zero (a zero) (.inl rfl)
    obtain ⟨s,g,z,hs,h⟩ := hit (p,zero) u e hu
    have parts : (((b.2 p).1,()),zero,a zero) = ((s,()),g,z) :=
      (flatten N 4 (weight (bits N) l)).injective (Fin.ext (e.trans h))
    have eq : (b.2 p).1 = s := congrArg (fun z => z.1.1) parts
    exact covered i ⟨(b.2 p).1,j,a j,eq.symm ▸ hs,hi.symm⟩

theorem guard_exists {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) :
    ∃ S : Finset (Fin N),
      S.card ≤ N / (2 * groups N) + alphabet 4 * groups N ^ (plan N).length ∧
      ∀ c : Choices N (plan N), Fixed N (plan N) c →
        (∀ i : Fin N, supportInput v c i = true → i ∈ S) ∧
        ∀ x : Cube (Fin N), (∀ i ∈ S, x i = supportInput v c i) →
        ∀ b : Choices N (plan N),
          (∀ p, ∃ i : Fin N, keyAt v (plan N) b p = i.val ∧ x i = true) →
          ∀ p, ∃ q, keyAt v (plan N) b p = keyAt v (plan N) c q := by
  obtain ⟨_,_,hd,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,size,cover,capture⟩ := row_guard large v 1 hd chain total
  refine ⟨S,by simpa using size,fun c hc => ?_⟩
  have inside (i : Fin N) (h : supportInput v c i = true) : InRows N 1 (plan N) i.val := by
    obtain ⟨p,hp⟩ := (supportInput_true ..).mp h
    have head := (plan_spec large).2.2.1
    generalize plan N = l at c p hc hp head ⊢
    cases l with
    | nil => contradiction
    | cons t l =>
      refine ⟨(c.2 p.1).1,p.2,symbol v t (keyAt v l c.1 p.1) (c.2 p.1).2 p.2,?_,hp.symm⟩
      rw [hc.2, one_mul]
      exact ((position N l).symm p.1).isLt
  refine ⟨fun i h => cover i (inside i h),?_⟩
  intro x agree b hit
  have guarded := capture b (fun p i hi mem => by
    obtain ⟨j,hj,hx⟩ := hit p
    have eq : j = i := Fin.ext (hj.symm.trans hi)
    subst j
    exact inside i ((agree i mem).symm.trans hx))
  intro p
  obtain ⟨i,hi,hx⟩ := hit p
  obtain ⟨q,hq⟩ := (supportInput_true ..).mp ((agree i (guarded p i hi)).symm.trans hx)
  exact ⟨q,hi.trans hq.symm⟩

#check row_guard
#print axioms row_guard
#check guard_exists
#print axioms guard_exists
end PartialComposition.Secret.Linear
