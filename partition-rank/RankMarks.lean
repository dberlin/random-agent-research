module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section
noncomputable section
namespace PartitionRank.Marks
open Classical Finset MvPolynomial Module

variable {σ F I : Type*} [Field F] [LinearOrder I]

/-- The ideal formulation avoids even a universe bound on the possible
extension fields in the simultaneous event. -/
def Marked (p : I → MvPolynomial σ F) (i : I) : Prop :=
  ∃ A : Ideal (MvPolynomial σ F), p i ∉ A ∧ ∀ j, j < i → p j ∈ A

theorem of_first {K : Type*} [Field K] (p : I → MvPolynomial σ F) (i : I)
    (v : MvPolynomial σ F →+* K) (h : v (p i) ≠ 0)
    (earlier : ∀ j, j < i → v (p j) = 0) : Marked p i :=
  ⟨RingHom.ker v,h,earlier⟩

private theorem count_map_some (s : Multiset σ) (i : σ) :
    (s.map some).count (some i) = s.count i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.count_cons,ih]

private theorem support_card [Fintype σ] (d : ℕ) (s : Finset (σ →₀ ℕ))
    (h : ∀ a ∈ s, a.sum (fun _ e => e) ≤ d) :
    s.card ≤ (Fintype.card σ + d).choose d := by
  let pad (a : σ →₀ ℕ) := (a.toMultiset.map some) +
    Multiset.replicate (d - a.toMultiset.card) (none : Option σ)
  have card (a : s) : (pad a.val).card = d := by
    have e : a.val.toMultiset.card ≤ d := by
      rw [Finsupp.card_toMultiset]
      exact h _ a.property
    simp only [pad,Multiset.card_add,Multiset.card_map,Multiset.card_replicate]
    omega
  let f : s → Sym (Option σ) d := fun a => ⟨pad a.val,card a⟩
  have cnt (a : s) (i : σ) : (f a).val.count (some i) = a.val i := by
    simp [f,pad,Multiset.count_add,count_map_some,Multiset.count_replicate]
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    ext i
    rw [← cnt a,← cnt b,e]
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_option] at le
  rwa [show Fintype.card σ + 1 + d - 1 = Fintype.card σ + d by omega] at le

/-- All possible first nonzero indices are jointly bounded, even though the
witness ideals can differ at every index. -/
theorem first_count [Fintype I] [Fintype σ] (p : I → MvPolynomial σ F) (d : ℕ)
    (hd : ∀ i, (p i).totalDegree ≤ d) :
    Fintype.card {i // Marked p i} ≤ (Fintype.card σ + d).choose d := by
  let s := univ.biUnion fun i => (p i).support
  have hs : ∀ a ∈ s, a.sum (fun _ e => e) ≤ d := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact (le_totalDegree hi).trans (hd i)
  let W := restrictSupport F (↑s : Set (σ →₀ ℕ))
  let b := basisRestrictSupport F (↑s : Set (σ →₀ ℕ))
  let J := {i // Marked p i}
  let f (i : J) : W := ⟨p i.val,(mem_restrictSupport_iff F).mpr
    (fun _ ha => mem_biUnion.mpr ⟨i.val,mem_univ _,ha⟩)⟩
  have ind : LinearIndependent F f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    by_contra hj
    let t := univ.filter fun i => c i ≠ 0
    have ht : t.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let i := t.max' ht
    have hi : c i ≠ 0 := (mem_filter.mp (max'_mem t ht)).2
    obtain ⟨A,hA,early⟩ := i.property
    have rel : ∑ k : J, c k • p k.val = 0 := by
      have e := congrArg W.subtype hc
      simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,f] using e
    have rest : ∑ k ∈ univ.erase i, c k • p k.val ∈ A := by
      apply A.sum_mem
      intro k hk
      by_cases h : c k = 0
      · simp [h]
      have le : k ≤ i := Finset.le_max' t k (mem_filter.mpr ⟨mem_univ _,h⟩)
      have lt : k < i := lt_of_le_of_ne le (mem_erase.mp hk).1
      rw [← C_mul']
      exact A.mul_mem_left _ (early k.val lt)
    rw [← add_sum_erase _ _ (mem_univ i)] at rel
    have mem : c i • p i.val ∈ A := by rw [eq_neg_of_add_eq_zero_left rel]; exact A.neg_mem rest
    apply hA
    rw [← inv_smul_smul₀ hi (p i.val)]
    rw [← C_mul']
    exact A.mul_mem_left _ mem
  let _ : Module.Finite F W := Module.Finite.of_basis b
  have bound := ind.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at bound
  have card : Fintype.card (↑(↑s : Set (σ →₀ ℕ))) = s.card := by
    exact (Fintype.card_congr (Equiv.refl (↥s))).trans (Fintype.card_coe s)
  rw [card] at bound
  exact bound.trans (support_card d s hs)

/-- Select a bounded list of candidates before knowing which field extension
will be used. This form does not require a preferred ordering on the indices. -/
theorem candidates {J : Type*} [Fintype J] [Fintype σ] (p : J → MvPolynomial σ F) (d : ℕ)
    (hd : ∀ j, (p j).totalDegree ≤ d) :
    ∃ s : Finset J, s.card ≤ (Fintype.card σ + d).choose d ∧
    ∀ (K : Type*) [Field K] (v : MvPolynomial σ F →+* K),
      (∃ j, v (p j) ≠ 0) → ∃ j ∈ s, v (p j) ≠ 0 := by
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  refine ⟨univ.filter (Marked p),?_,?_⟩
  · simpa only [Fintype.card_subtype] using first_count p d hd
  · intro K _ v hv
    let u := univ.filter (fun j => v (p j) ≠ 0)
    have hu : u.Nonempty := by
      obtain ⟨j,hj⟩ := hv
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let i := u.min' hu
    have hi : v (p i) ≠ 0 := (mem_filter.mp (min'_mem u hu)).2
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,of_first p i v hi ?_⟩,hi⟩
    intro j hj
    by_contra ne
    exact (not_le.mpr hj) (Finset.min'_le u j (mem_filter.mpr ⟨mem_univ _,ne⟩))

end PartitionRank.Marks
end
