module

public import Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- A deterministic form of the class-size argument. Large fibers contribute
at most `l` per point; all small fibers together contain at most `#C * k` points. -/
lemma fiber_sum_bound {X Y : Type} [DecidableEq Y] (Z : Finset X) (C : Finset Y)
    (code : X → Y) (f : X → ℝ) {k l d : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (cov : ∀ z ∈ Z, code z ∈ C) (hf : ∀ z ∈ Z, f z ≤ d)
    (big : ∀ z ∈ Z, k ≤ ((Z.filter fun x => code x = code z).card:ℝ) → f z ≤ l) :
    ∑ z ∈ Z, f z ≤ Z.card*l + C.card*k*d := by
  classical
  let bad := Z.filter fun z => l < f z
  have bd (y : Y) : ((bad.filter fun z => code z = y).card : ℝ) ≤ k := by
    by_cases h : (bad.filter fun z => code z = y).Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨hz,hy⟩ := mem_filter.mp hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      have hh := lt_of_not_ge (fun h => he.not_ge (big z hz h))
      rw [hy] at hh
      apply le_trans _ hh.le
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    · simpa [not_nonempty_iff_eq_empty.mp h]
  have hc : (bad.card:ℝ) ≤ C.card*k := by
    have sub : bad ⊆ C.biUnion (fun y => bad.filter fun z => code z = y) := by
      intro z hz
      exact mem_biUnion.mpr ⟨code z,cov z (mem_filter.mp hz).1,mem_filter.mpr ⟨hz,rfl⟩⟩
    calc
      _ ≤ ∑ y ∈ C, ((bad.filter fun z => code z = y).card:ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _y ∈ C, k := sum_le_sum fun y _ => bd y
      _ = _ := by simp
  calc
    _ ≤ ∑ z ∈ Z, (l + if l < f z then d else 0) := by
      refine sum_le_sum fun z hz => ?_
      split <;> linarith [hf z hz]
    _ = Z.card*l + bad.card*d := by rw [sum_add_distrib, ← sum_filter]; simp [bad]
    _ ≤ _ := by gcongr

/-- On each successful anchor `z` the set `A z` and the first `d` good
completions have been selected. The red footprint `queries z u` is small
but may depend on the completion. No second set of variations is assumed. -/
structure Seeds {m N : ℕ} (P : Program m N) (r w t : ℕ) (v : Fin (r+1) → Fin N) where
  live : Finset (Fin m)
  Z : Finset (Input m)
  fixed : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i ∉ live, x i = y i
  R : Finset (Fin r)
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  A : Input m → Finset (Fin m)
  U : ∀ z, Finset (Bits (A z))
  queries : ∀ z, Bits (A z) → Finset (Fin m)
  positions : ∀ z ∈ Z, A z ⊆ live ∧ (A z).card = a
  count : ∀ z ∈ Z, (U z).card = d
  footprint : ∀ z ∈ Z, ∀ u ∈ U z, A z ⊆ queries z u ∧ queries z u ⊆ live ∧ (queries z u).card ≤ c
  red : ∀ z ∈ Z, ∀ u ∈ U z, ∀ i ∈ R,
    P.Avoids (v i.castSucc) (v i.succ) (Program.quota w t i) (live \ queries z u)
      (fun j => if h : j ∈ A z then u ⟨j,h⟩ else z j)
  white : ∀ z ∈ Z, ∀ i ∉ R,
    P.Avoids (v i.castSucc) (v i.succ) (Program.quota w t i) (A z) z

namespace Seeds
variable {m N r w t T : ℕ} {P : Program m N} {v : Fin (r+1) → Fin N}
variable (S : Seeds P r w t v)

/-- Exact counting inequality: the number of surviving red assignments,
summed over `B`, beats both the small-red-fiber and small-white-class losses. -/
def Enough : Prop :=
  (S.live.card.choose S.b:ℝ) * (S.Z.card * side S.a +
    ((S.live.card.choose S.a:ℝ) * 2^(S.live.card-S.b)) * side S.b * S.d) <
  (S.Z.card:ℝ) * (S.d * ((S.live.card-S.c).choose S.b:ℝ))

def code (B : Finset (Fin m)) (z : Input m) :=
  (S.A z, fun i : ↥(S.live \ B) => z i)

def survivors (B : Finset (Fin m)) (z : Input m) :=
  (S.U z).filter fun u => B ⊆ S.live \ S.queries z u

theorem total_red (z : Input m) (hz : z ∈ S.Z) :
    (S.d * ((S.live.card-S.c).choose S.b:ℝ)) ≤
      ∑ B ∈ S.live.powersetCard S.b, ((S.survivors B z).card:ℝ) := by
  have e (u) (hu : u ∈ S.U z) :
      (S.live.card-S.c).choose S.b ≤
        ((S.live.powersetCard S.b).filter fun B => B ⊆ S.live \ S.queries z u).card := by
    obtain ⟨_,hsub,hc⟩ := S.footprint z hz u hu
    apply le_trans _ (card_le_card (show (S.live \ S.queries z u).powersetCard S.b ⊆ _ from
      fun B h => mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp h).1.trans sdiff_subset, (mem_powersetCard.mp h).2⟩,
          (mem_powersetCard.mp h).1⟩))
    rw [card_powersetCard, card_sdiff_of_subset hsub]
    exact Nat.choose_le_choose _ (Nat.sub_le_sub_left hc _)
  have tot := sum_le_sum e
  rw [sum_const, smul_eq_mul, S.count z hz] at tot
  unfold survivors
  simp only [Finset.card_filter] at tot ⊢
  rw [sum_comm] at tot
  exact_mod_cast tot

theorem select (h : S.Enough) :
    ∃ (B : Finset (Fin m)) (z : Input m), B ∈ S.live.powersetCard S.b ∧ z ∈ S.Z ∧
      side S.a ≤ (S.survivors B z).card ∧
      side S.b ≤ ((S.Z.filter fun y => S.code B y = S.code B z).card:ℝ) := by
  classical
  by_contra! hn
  let C := fun B : Finset (Fin m) => S.live.powersetCard S.a ×ˢ (univ : Finset (Bits (S.live \ B)))
  have bound (B) (hb : B ∈ S.live.powersetCard S.b) :
      (∑ z ∈ S.Z, ((S.survivors B z).card:ℝ)) ≤ S.Z.card * side S.a +
        ((S.live.card.choose S.a:ℝ) * 2^(S.live.card-S.b)) * side S.b * S.d := by
    have cc : ((C B).card:ℝ) = (S.live.card.choose S.a:ℝ) * 2^(S.live.card-S.b) := by
      obtain ⟨hsub,he⟩ := mem_powersetCard.mp hb
      simp [C,Bits,-mem_sdiff,card_powersetCard,card_sdiff_of_subset hsub,he]
    rw [← cc]
    apply fiber_sum_bound S.Z (C B) (S.code B) _ (exp_pos _).le (exp_pos _).le (by positivity)
    · intro z hz
      exact mem_product.mpr ⟨mem_powersetCard.mpr (S.positions z hz),mem_univ _⟩
    · intro z hz
      exact_mod_cast (card_le_card (filter_subset _ (S.U z))).trans (S.count z hz).le
    · intro z hz hc
      exact le_of_not_gt (fun h => (hn B z hb hz h.le).not_ge hc)
  have high := sum_le_sum bound
  have low := sum_le_sum S.total_red
  rw [sum_const, nsmul_eq_mul, card_powersetCard] at high
  rw [sum_const, nsmul_eq_mul, sum_comm] at low
  exact h.not_ge (low.trans high)

/-- The two independent variations exist without any hypothesis about how
the other paths were chosen. Only red paths of survivors and white paths of
the anchor's class are used. -/
theorem extract (h : S.Enough) (hs : v 0 = P.source) (he : v (Fin.last r) = P.sink)
    (ht : t ≤ T) : ∃ z ∈ S.Z, ∃ B : Finset (Fin m), B.card = S.b ∧
      Disjoint (S.A z) B ∧ ProductAt P T (S.A z) B z := by
  classical
  obtain ⟨B,z,hb,hz,hu,hv⟩ := S.select h
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hb
  let Y := S.Z.filter fun y => S.code B y = S.code B z
  let get := fun y : Input m => fun i : ↥B => y i
  have cls {y} (hy : y ∈ Y) : y ∈ S.Z ∧ S.A y = S.A z ∧ ∀ i ∉ B, y i = z i := by
    obtain ⟨hy,hcode⟩ := mem_filter.mp hy
    refine ⟨hy,congrArg Prod.fst hcode,?_⟩
    intro i hi
    by_cases hl : i ∈ S.live
    · exact congrFun (congrArg Prod.snd hcode) ⟨i,mem_sdiff.mpr ⟨hl,hi⟩⟩
    · exact S.fixed y hy z hz i hl
  have inj : Set.InjOn get Y := by
    intro x hx y hy eq
    funext i
    by_cases hi : i ∈ B
    · exact congrFun eq ⟨i,hi⟩
    · exact ((cls hx).2.2 i hi).trans ((cls hy).2.2 i hi).symm
  have hn : (S.survivors B z).Nonempty := by
    rw [← card_pos]
    exact_mod_cast (exp_pos _).trans_le hu
  obtain ⟨u₀,hu₀⟩ := hn
  obtain ⟨hu₀,miss⟩ := mem_filter.mp hu₀
  have disj : Disjoint (S.A z) B := by
    apply disjoint_left.mpr
    exact fun i hi hbi => (mem_sdiff.mp (miss hbi)).2 ((S.footprint z hz u₀ hu₀).1 hi)
  refine ⟨z,hz,B,hcard,disj,S.survivors B z,Y.image get,?_,?_,?_⟩
  · rwa [(S.positions z hz).2]
  · rw [card_image_iff.mpr inj, hcard]; exact hv
  intro u h₁ v' h₂
  obtain ⟨hu,miss⟩ := mem_filter.mp h₁
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
  obtain ⟨hy,ha,eq⟩ := cls hy
  have white := S.white y hy
  rw [ha] at white
  apply Program.splice hs he ht S.R (S.red z hz u hu) white
  · intro i hi
    have hbi : i ∉ B := fun hb => hi (miss hb)
    simp [box,hbi]
  · intro i hi
    by_cases hbi : i ∈ B
    · simp [box,hi,hbi,get]
    · simp [box,hi,hbi,eq i hbi]

#print axioms select
#print axioms extract
end Seeds
end GrowingBudget
