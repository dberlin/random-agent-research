module
public import FrequencyCount

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset
open scoped Classical
variable {t h : ℕ}

/-- Entire two-endpoint group. Its opposite endpoint can be chosen as a
pivot without affecting any other row or column of the same orientation. -/
def PrivateRow (q : Loc t h → ℕ) (r : Row t h) :=
  ∀ i, q i = q (r,false) ↔ i.1 = r

private theorem private_of_only {q : Loc t h → ℕ}
    (hm : ∀ i, ∃ j, j ≠ i ∧ q j = q i) {i : Loc t h} {r : Row t h}
    (ho : ∀ j, q j = q i → j.1 = r) : PrivateRow q r := by
  obtain ⟨j,hj,he⟩ := hm i
  have ei := ho i rfl; have ej := ho j he
  have hall (k : Loc t h) (hk : k.1 = r) : q k = q i := by
    rcases i with ⟨u,c⟩; rcases j with ⟨v,d⟩; rcases k with ⟨w,e⟩
    change u = r at ei; change v = r at ej; change w = r at hk
    subst u v w
    cases c <;> cases d <;> cases e <;> first | rfl | exact he | exact (hj rfl).elim
  intro k; rw [hall (r,false) rfl]; exact ⟨ho k,hall k⟩

def Safe (q : Loc t h → ℕ) (s : Finset (Row t h)) := ∀ i, ∃ j, q j = q i ∧ j.1 ∉ s

/-- A maximal safe selection leaves at most two rejected rows per chosen
row. Each rejected row exhausts a different group, charged to a previously
chosen endpoint. This deterministic argument avoids a pivot distribution. -/
private theorem pack_rows (q : Loc t h → ℕ) (hm : ∀ i, ∃ j, j ≠ i ∧ q j = q i)
    (T : Finset (Row t h)) (ht : ∀ r ∈ T, ¬PrivateRow q r) :
    ∃ s ⊆ T, Safe q s ∧ T.card ≤ 3*s.card := by
  let F := T.powerset.filter (Safe q)
  have hne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun i => ⟨i,rfl,notMem_empty _⟩⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image F Finset.card hne
  have hst := mem_powerset.mp (mem_filter.mp hs).1
  have hsafe := (mem_filter.mp hs).2
  refine ⟨s,hst,hsafe,?_⟩
  let U := T \ s
  have charge (r : ↥U) : ∃ k : Loc t h, k.1 ∈ s ∧ ∀ j, q j = q k → j.1 ∉ s → j.1 = r.val := by
    obtain ⟨hr,hn⟩ := mem_sdiff.mp r.property
    have hf : ¬Safe q (insert r.val s) := by
      intro hf
      have h := hmax _ (show insert r.val s ∈ F from
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr hst),hf⟩)
      rw [card_insert_of_notMem hn] at h; omega
    unfold Safe at hf; push Not at hf
    obtain ⟨i,hi⟩ := hf
    have hk : ∃ k, q k = q i ∧ k.1 ∈ s := by
      by_contra! he
      exact ht _ hr (private_of_only hm (i := i) (fun j h =>
        (mem_insert.mp (hi j h)).resolve_right (he j h)))
    obtain ⟨k,hk,hks⟩ := hk
    exact ⟨k,hks,fun j h hn => (mem_insert.mp (hi j (h.trans hk))).resolve_right hn⟩
  choose k hk using charge
  have hi : Function.Injective k := by
    intro r u he
    obtain ⟨j,hj,hn⟩ := hsafe (k r)
    exact Subtype.ext (((hk r).2 j hj hn).symm.trans ((hk u).2 j (he ▸ hj) hn))
  have hn : U.card ≤ (s ×ˢ (univ : Finset Bool)).card := by
    let f := fun r : ↥U => (⟨k r,mem_product.mpr ⟨(hk r).1,mem_univ _⟩⟩ : ↥(s ×ˢ (univ : Finset Bool)))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f (fun _ _ he => hi (congrArg Subtype.val he))
  simp only [U,card_sdiff_of_subset hst,card_product,card_univ,Fintype.card_bool] at hn
  omega

/-- Private columns use the false column; rows in the other copies
retain both endpoints. Exactly one pivot is declared per prime group. -/
structure Layout (q : Loc t h → ℕ) where
  A : Finset (Row t h)
  B : Finset (Fin h)
  key : ↥B → Row t h
  loc : ∀ j, (key j).1 = j.val
  only : ∀ j, PrivateRow q (key j)
  sep : ∀ i ∈ A, i.1 ∉ B
  rep : Loc t h → Loc t h
  spec : Rep q rep
  freeA : ∀ i ∈ A, ∀ c, (i,c) ∉ piv rep
  freeB : ∀ j, (key j,false) ∉ piv rep
  size : A.card + B.card ≤ 2*t*h
  mass : 2*t*(h-B.card) ≤ 3*A.card

theorem layout_exists (q : Loc t h → ℕ) (hm : ∀ i, ∃ j, j ≠ i ∧ q j = q i) :
    Nonempty (Layout q) := by
  let B := univ.filter fun j : Fin h => ∃ r : Row t h, r.1 = j ∧ PrivateRow q r
  let T := (univ \ B) ×ˢ (univ : Finset (Bool × Fin t))
  have ht (r) (hr : r ∈ T) : ¬PrivateRow q r := fun he =>
    (mem_sdiff.mp (mem_product.mp hr).1).2 (mem_filter.mpr ⟨mem_univ _,r,rfl,he⟩)
  obtain ⟨A,ha,hs,hc⟩ := pack_rows q hm T ht
  have sep (i) (hi : i ∈ A) : i.1 ∉ B := (mem_sdiff.mp (mem_product.mp (ha hi)).1).2
  choose key hk using (fun j : ↥B => (mem_filter.mp j.property).2)
  let avoid := fun i : Loc t h => i.1 ∈ A ∨ ∃ j, (key j,false) = i
  have he (i) : ∃ j, q j = q i ∧ ¬avoid j := by
    obtain ⟨k,hk',hn⟩ := hs i
    by_cases e : ∃ j, (key j,false) = k
    · obtain ⟨j,rfl⟩ := e
      exact ⟨(key j,true),(((hk j).2 _).mpr rfl).trans hk', by simp [avoid,hn]⟩
    · exact ⟨k,hk',not_or.mpr ⟨hn,e⟩⟩
  obtain ⟨r,hr,hf⟩ := rep_avoiding q avoid he
  have hn (i) (hi : i ∈ piv r) : ¬avoid i := by rw [← hr.fix hi]; exact hf i
  have hT : T.card = (h-B.card)*(2*t) := by simp [T,card_sdiff_of_subset (subset_univ B)]
  refine ⟨⟨A,B,key,fun j => (hk j).1,fun j => (hk j).2,sep,r,hr,
    fun i h c hi => hn _ hi (.inl h),fun j hi => hn _ hi (.inr ⟨j,rfl⟩),?_,?_⟩⟩
  · have hs := card_le_card ha
    have hb : B.card ≤ h := by simpa using card_le_univ B
    rw [hT,Nat.sub_mul] at hs
    have he : B.card ≤ B.card*(2*t) := by
      by_cases hb : B.card = 0
      · simp [hb]
      obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
      have ht := (key ⟨j,hj⟩).2.2.isLt
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_comm (2*t) h]
    have hle := Nat.mul_le_mul_right (2*t) hb
    omega
  · rwa [hT,mul_comm (h-B.card)] at hc

namespace Layout
variable {q : Loc t h → ℕ} (L : Layout q)

theorem retained {a b : ℕ} (hta : b ≤ t*a) : h*b ≤ 4*(L.A.card*a+L.B.card*b) := by
  have hu : (h-L.B.card)*b ≤ 3*L.A.card*a := by
    apply le_trans (Nat.mul_le_mul_left _ hta)
    apply le_trans _ (Nat.mul_le_mul_right a L.mass)
    nlinarith [Nat.zero_le (t*(h-L.B.card)*a)]
  rw [Nat.sub_mul,mul_assoc 3] at hu; omega
end Layout

#print axioms layout_exists
end GrowingBudget.FreqModel
