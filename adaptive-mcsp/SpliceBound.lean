module

public import MaskList
public import MaskRecover
public import SplicePrune
public import SpliceTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A X V G : Type} [Fintype X] [Fintype V] {m q : ℕ}
    {f : A → X → Bool} {mask : V → A → Finset X}

/-- Conflicts are directed: the region belongs to the first donor. -/
theorem clean_subset [Nonempty X] (f : A → X → Bool) (mask : V → A → Finset X)
    (s : Finset A) (hq : 1 ≤ q) {u : ℕ} (hu : 1 ≤ u)
    (coh : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (u : ℤ)^2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (small : ∀ a ∈ s, ∀ v, q^2 * (mask v a).card ≤ u^2 * Fintype.card X) :
    ∃ t ⊆ s, s.card ≤ (2*(Fintype.card V * (2*u^2))+1)*t.card ∧ Clean f mask q t := by
  let bad := fun a b => ∃ v, (Fintype.card X : ℤ) < (q : ℤ) * |dot (mask v a) (f a) (f b)|
  have out (a) (ha : a ∈ s) :
      (@Finset.filter A (bad a) (fun b => propDecidable (bad a b)) s).card ≤
        Fintype.card V * (2*u^2) := by
    let inst : DecidablePred (bad a) := fun b => propDecidable (bad a b)
    let fail := fun v => s.filter (fun b =>
      (Fintype.card X : ℤ) < (q : ℤ) * |dot (mask v a) (f a) (f b)|)
    have sub : s.filter (bad a) ⊆ univ.biUnion fail := by
      intro b hb
      obtain ⟨bs,v,hv⟩ := mem_filter.mp hb
      exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨bs,hv⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    have h : ∀ v ∈ (univ : Finset V), (fail v).card ≤ 2*u^2 := fun v _ =>
      mask_list_bound_scaled f s q hq u hu coh (f a) (mask v a) (small a ha v)
    simpa using sum_le_sum h
  obtain ⟨t,ts,price,ok⟩ := independent bad _ s out
  exact ⟨t,ts,price,fun a ha b hb ne v => le_of_not_gt (fun h => ok a ha b hb ne ⟨v,h⟩)⟩

/-- All tuples with a common image are obtained by reindexing one of them.
This does not require distinct donors or a disjoint cover. -/
private theorem range_count (u : Finset (V → A))
    (same : ∀ w ∈ u, ∀ z ∈ u, Set.range w = Set.range z) :
    u.card ≤ Fintype.card V ^ Fintype.card V := by
  obtain rfl | ⟨w,hw⟩ := u.eq_empty_or_nonempty
  · simp
  have sub : u ⊆ univ.image (fun p : V → V => w ∘ p) := by
    intro z hz
    have pick (v) : ∃ i, w i = z v := by
      change z v ∈ Set.range w
      rw [same w hw z hz]
      exact ⟨v,rfl⟩
    choose p hp using pick
    exact mem_image.mpr ⟨p,mem_univ _,funext hp⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fun]))

theorem splice_count (s : Finset A) (runs : Finset (V → A)) (allowed : Finset (X → Bool))
    (hq : 0 < q) (hc : Clean f mask q s)
    (fill : ∀ w ∈ runs, ∃ h ∈ allowed, MaskSplice f mask q s w h) :
    runs.card ≤ allowed.card * Fintype.card V ^ Fintype.card V := by
  let fibre := fun h => runs.filter (fun w => MaskSplice f mask q s w h)
  have sub : runs ⊆ allowed.biUnion fibre := by
    intro w hw
    obtain ⟨h,ha,p⟩ := fill w hw
    exact mem_biUnion.mpr ⟨h,ha,mem_filter.mpr ⟨hw,p⟩⟩
  have size (h) (_ : h ∈ allowed) : (fibre h).card ≤ Fintype.card V ^ Fintype.card V := by
    apply range_count
    intro w hw z hz
    exact MaskSplice.range_eq (mem_filter.mp hw).2 (mem_filter.mp hz).2 hq hc
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum size

/-- Finite entropy bound for any family of traces glued along one rooted tree.
`l` is a free integer cutoff for the size of an edge-label class. -/
theorem tree_splice_bound [Fintype G] [Nonempty X] (T : Tree m) (lab : Fin m → A → G)
    (f : A → X → Bool) (mask : Fin (m+1) → A → Finset X)
    (s : Finset A) (allowed : Finset (X → Bool)) (l : ℕ) (hq : 1 ≤ q)
    {U : ℕ} (hU : 1 ≤ U)
    (coh : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (U : ℤ)^2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (small : ∀ a ∈ s, ∀ v, q^2 * (mask v a).card ≤ U^2 * Fintype.card X)
    (glue : ∀ w, (∀ v, w v ∈ s) → Compatible T lab w →
      ∃ h ∈ allowed, MaskSplice f mask q s w h) :
    s.card*l^m ≤ (2*((m+1)*(2*U^2))+1) *
      (allowed.card*(m+1)^(m+1) + m*Fintype.card G*l*l^m) := by
  obtain ⟨u,us,price,clean⟩ := clean_subset f mask s hq hU coh small
  obtain ⟨t,tu,cost,large⟩ := prune lab l u
  obtain ⟨runs,count,hr⟩ := tree_count T lab t large
  have fill (w) (hw : w ∈ runs) : ∃ h ∈ allowed, MaskSplice f mask q u w h := by
    obtain ⟨values,compat⟩ := hr w hw
    obtain ⟨h,ha,p⟩ := glue w (fun v => us (tu (values v))) compat
    exact ⟨h,ha,fun v => tu (values v),p.disjoint,p.agrees,p.omitted,p.large⟩
  have bound := splice_count u runs allowed hq clean fill
  rw [count] at bound
  simp only [Fintype.card_fin] at price cost bound
  apply (Nat.mul_le_mul_right _ price).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ cost).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_right bound _

#check tree_splice_bound
#print axioms tree_splice_bound
#print axioms splice_count
#print axioms clean_subset
end
end AdaptiveMCSP
