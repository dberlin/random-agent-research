module

public import Bands
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace MonoidRestrictions.RankScale
open Finset Separators

/-- Encode only consecutive gaps; the final occurrence contributes zero. -/
def jump (A : Finset ℕ) (p : ℕ) : ℕ :=
  if h : (A.filter (p < ·)).Nonempty then (A.filter (p < ·)).min' h - p else 0

def distances (A : Finset ℕ) := A.image (jump A)

/-- An overestimate of the expanded span in any one parent of length L.
    Both outside margins include an entire neighbouring child. -/
def padded (A : Finset ℕ) (D L : ℕ) : Set ℕ :=
  {z | ∃ p ∈ A, ∃ q ∈ A, p ≤ q ∧ q ≤ p + L ∧ p ≤ z + 2*D ∧ z ≤ q + 2*D}

theorem near_read {A : Finset ℕ} {D L z : ℕ}
    (gap : ∀ u ∈ distances A, u ≤ D ∨ L < u) (hz : z ∈ padded A D L) :
    ∃ p ∈ A, p ≤ z + 2*D ∧ z ≤ p + 2*D := by
  obtain ⟨p,hp,q,hq,_,span,lo,hi⟩ := hz
  by_cases h : z ≤ p + 2*D
  · exact ⟨p,hp,lo,h⟩
  by_cases k : q ≤ z + 2*D
  · exact ⟨q,hq,k,hi⟩
  let B := A.filter (· ≤ z)
  have pb : p ∈ B := mem_filter.mpr ⟨hp,by omega⟩
  have hb : B.Nonempty := ⟨p,pb⟩
  let a := B.max' hb
  obtain ⟨ha,az⟩ := mem_filter.mp (B.max'_mem hb)
  have pa : p ≤ a := le_max' _ _ pb
  have aq : q ∈ A.filter (a < ·) := mem_filter.mpr ⟨hq,by unfold a; omega⟩
  have ne : (A.filter (a < ·)).Nonempty := ⟨q,aq⟩
  have upper := min'_le _ _ aq
  have small := gap (jump A a) (mem_image_of_mem _ ha)
  rw [jump,dite_eq_left ne] at small
  obtain ⟨hm,am⟩ := mem_filter.mp (min'_mem _ ne)
  have zm : z < (A.filter (a < ·)).min' ne := by
    by_contra! bad
    exact am.not_ge (le_max' B _ (mem_filter.mpr ⟨hm,bad⟩))
  refine ⟨a,ha,?_,?_⟩ <;> omega

variable {I : Type} [DecidableEq I] {t D L : ℕ}

private def around (readAt : ℕ → I) (A : Finset ℕ) (D : ℕ) : Finset I :=
  A.biUnion fun p => (Icc (p-4*D) (p+4*D)).image readAt

private theorem around_size (readAt : ℕ → I) (A : Finset ℕ) (light : A.card ≤ t) (D : ℕ) :
    (around readAt A D).card ≤ t * (8*D+1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ A, (8*D+1) := by
      apply sum_le_sum
      intro p _
      apply card_image_le.trans
      rw [Nat.card_Icc]
      omega
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ light

/-- Charge the union of windows about the actual reads, not a window of
    length tD about each first read. This saves a factor t. -/
theorem sparse (readAt : ℕ → I) (loc : I → Finset ℕ)
    (owned : ∀ i, ∀ p ∈ loc i, readAt p = i) (light : ∀ i, (loc i).card ≤ t)
    (ht : 0 < t) (hd : 0 < D) (S : Finset I)
    (gap : ∀ i ∈ S, ∀ u ∈ distances (loc i), u ≤ D ∨ L < u) :
    ∃ T ⊆ S, S.card ≤ 9*t*D*T.card ∧
      ∀ i ∈ T, ∀ k ∈ T, i ≠ k → Disjoint (padded (loc i) D L) (padded (loc k) D L) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S; exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    let E := insert i (around readAt (loc i) D)
    have cost : E.card ≤ 9*t*D := by
      by_cases h : (loc i).Nonempty
      · obtain ⟨p,hp⟩ := h
        have mem : i ∈ around readAt (loc i) D := mem_biUnion.mpr
          ⟨p,hp,mem_image.mpr ⟨p,mem_Icc.mpr ⟨by omega,by omega⟩,owned i p hp⟩⟩
        unfold E
        rw [insert_eq_of_mem mem]
        exact (around_size readAt _ (light i) D).trans (by nlinarith)
      · have pos : 1 ≤ 9*t*D := by change 0 < 9*t*D; positivity
        simpa [E,around,not_nonempty_iff_eq_empty.mp h] using pos
    have sub : S \ E ⊆ S := sdiff_subset
    have less : S \ E ⊂ S := ⟨sub,fun h => (mem_sdiff.mp (h hi)).2 (mem_insert_self _ _)⟩
    obtain ⟨T,hT,count,free⟩ := ih _ less fun k hk => gap k (sub hk)
    have away (k) (hk : k ∈ T) : k ∉ E := (mem_sdiff.mp (hT hk)).2
    have fresh : i ∉ T := fun h => away i h (mem_insert_self _ _)
    have sep (k) (hk : k ∈ T) : Disjoint (padded (loc i) D L) (padded (loc k) D L) := by
      apply Set.disjoint_left.mpr
      intro z hz hw
      obtain ⟨p,hp,pl,pr⟩ := near_read (gap i hi) hz
      obtain ⟨q,hq,ql,qr⟩ := near_read (gap k (sub (hT hk))) hw
      exact away k hk (mem_insert_of_mem (mem_biUnion.mpr
        ⟨p,hp,mem_image.mpr ⟨q,mem_Icc.mpr ⟨by omega,by omega⟩,owned k q hq⟩⟩))
    refine ⟨insert i T,insert_subset hi (hT.trans sub),?_,?_⟩
    · rw [card_insert_of_notMem fresh, Nat.mul_succ]
      have eq := card_sdiff_add_card_inter S E
      have le : (S ∩ E).card ≤ E.card := card_le_card inter_subset_right
      omega
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|h₁ <;> rcases mem_insert.mp hb with rfl|h₂
      · exact False.elim (ne rfl)
      · exact sep _ h₂
      · exact (sep _ h₁).symm
      · exact free _ h₁ _ h₂ ne

variable {P M F : Type} [Fintype I] [Fintype P] [Fintype F] [Monoid M] [DecidableEq M]
    [Fintype M] {R J : ℕ} {B : (I → Bool) → ℕ → P → M}

/-- Flatten the padded lists in order. Only physical positions are charged. -/
def reads (active : Finset P) (owner : P → I) (addr : P → ℕ) (i : I) : Finset ℕ :=
  (active.filter fun p => owner p = i).image addr

theorem separated (h : Nested B J) (scales : J = 64 * Fintype.card M * t) (ht : 0 < t)
    (hr : 32*t ≤ R) (readAt : ℕ → I) (addr : P → ℕ)
    (digit : ℕ → P ≃ Fin R × F) (a b : Fin R) (l r : ℕ → Equiv.Perm P)
    (active : Finset P) (light : ∀ i, (active.filter fun p => readAt (addr p) = i).card ≤ t)
    (pad : Fintype.card P ≤ 2*t*Fintype.card I) :
    ∃ j < J, ∃ (x : I → Bool) (T : Finset I), Fintype.card I ≤ 18*t*R^j*T.card ∧
      (∀ i ∈ T, ∀ k ∈ T, i ≠ k →
        Disjoint (padded (reads active (readAt ∘ addr) addr i) (R^j) (R^(j+1)))
          (padded (reads active (readAt ∘ addr) addr k) (R^j) (R^(j+1)))) ∧
      ∀ p, readAt (addr p) ∈ T → (digit j p).1 ≠ a ∧ (digit j p).1 ≠ b ∧
        ∀ q, q = l j p ∨ q = r j p → ∀ y, y = x ∨ y = flip (readAt (addr p)) x →
          rank (B y j q) = rank (B y (j+1) q) := by
  let loc := reads active (readAt ∘ addr) addr
  have cap (i) : (loc i).card ≤ t := card_image_le.trans (light i)
  have own : ∀ i, ∀ p ∈ loc i, readAt p = i := by
    intro i p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  obtain ⟨j,hj,x,S,sz,gap,test⟩ := select h scales ht hr (readAt ∘ addr) digit a b l r
    (fun i => distances (loc i)) (fun i => card_image_le.trans (cap i)) pad
  obtain ⟨T,sub,price,sep⟩ := sparse readAt loc own cap ht (pow_pos (by omega : 0 < R) j) S gap
  refine ⟨j,hj,x,T,sz.trans ((Nat.mul_le_mul_left 2 price).trans_eq ?_),sep,
    fun p hp => test p (sub hp)⟩
  ring

end MonoidRestrictions.RankScale
