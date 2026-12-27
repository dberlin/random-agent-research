module

public import Mathlib

@[expose] public section

/-!
# The Pfaffian

Mathlib has no Pfaffian at this revision, so we build the algebra needed for the paper
(Section "The Pfaffian" and "Proofs for the Pfaffian").

* `pfaff A S` is the Pfaffian of the principal submatrix of `A` on `S`, defined by the matching
  expansion with the crossing sign; only the entries `A a b`, `a < b`, are read.
* `pfaff_empty`, `pfaff_eq_zero_of_odd`: the empty Pfaffian is one, odd ones vanish.
* `pfaff_expand`: expansion along an arbitrary vertex; `pfaff_expand_min`: along the minimum.
* `pfaff_add`: the sum formula; `pfaff_block`: the block case.
* `pfaff_diag`: diagonal congruence.
* `pfaff_transvection`: invariance under the congruence by an elementary transvection.
* `isAlt_altMat`, `aeval_pfPoly`, `map_pfaff`: the generic Pfaffian polynomial and evaluation.
* `sign_listing_eq`, `exists_sorted_listing`: the crossing sign equals the sign of the permutation
  listing the edges (smaller endpoint first, in any order of the edges), so `pfaff` agrees with
  the paper's definition of `Pf_n`.

The key combinatorial fact is `neg_one_pow_crossings_split`: if a perfect matching `M` of `S` is
split into `M₁ ⊆ M` (covering `I`) and `M \ M₁`, then the crossing sign of `M` is the product of
the crossing signs of the two parts and `(-1)` to the number of inversions between `I` and `S \ I`.
-/

namespace DetOrbit

open Finset
open scoped Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `M` is a perfect matching of `S` with edges `(a, b)`, `a < b`. -/
def IsPM (S : Finset (Fin n)) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1 < e.2) ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    M.biUnion (fun e => {e.1, e.2}) = S

instance (S : Finset (Fin n)) : DecidablePred (IsPM S) := fun M => by
  unfold IsPM; infer_instance

/-- the perfect matchings of `S` -/
def pms (S : Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) := (S ×ˢ S).powerset.filter (IsPM S)

/-- number of crossing pairs `a < c < b < d` of edges `(a,b)`, `(c,d)` -/
def crossings (M : Finset (Fin n × Fin n)) : ℕ :=
  ((M ×ˢ M).filter fun p => p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card

/-- Pfaffian of the principal submatrix on `S` (only entries `A a b`, `a < b`, are read) -/
def pfaff (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) : R :=
  ∑ M ∈ pms S, (-1 : R) ^ crossings M * ∏ e ∈ M, A e.1 e.2

/-- alternating matrices: antisymmetric with zero diagonal (the second conjunct matters only in
characteristic two) -/
def IsAlt (A : Matrix (Fin n) (Fin n) R) : Prop := (∀ i j, A j i = - A i j) ∧ ∀ i, A i i = 0

/-- edges of the complete graph -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- the alternating matrix with upper entries `x` -/
def altMat (x : Edge n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if h' : j < i then - x ⟨(j, i), h'⟩ else 0

/-- the Pfaffian polynomial `Pf_n` in the edge variables -/
noncomputable def pfPoly (R) [CommRing R] (n : ℕ) : MvPolynomial (Edge n) R :=
  pfaff (altMat (fun e => MvPolynomial.X e)) Finset.univ

/-- number of inversions between `X` and `Y`: pairs `(x, y) ∈ X × Y` with `y < x` -/
def inv (X Y : Finset (Fin n)) : ℕ := ((X ×ˢ Y).filter fun p => p.2 < p.1).card

/-! ### Basic facts about perfect matchings -/

/-- vertex set of a set of edges -/
def verts (M : Finset (Fin n × Fin n)) : Finset (Fin n) := M.biUnion (fun e => {e.1, e.2})

/-- the edge `{a, b}` with the smaller endpoint first -/
def sp (a b : Fin n) : Fin n × Fin n := if a < b then (a, b) else (b, a)

lemma mem_verts {M : Finset (Fin n × Fin n)} {v : Fin n} :
    v ∈ verts M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp [verts]

lemma IsPM.verts_eq {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) :
    verts M = S := h.2.2

lemma IsPM.lt {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) {e}
    (he : e ∈ M) : e.1 < e.2 := h.1 e he

lemma IsPM.fst_mem {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) {e}
    (he : e ∈ M) : e.1 ∈ S := by
  rw [← h.verts_eq, mem_verts]; exact ⟨e, he, Or.inl rfl⟩

lemma IsPM.snd_mem {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) {e}
    (he : e ∈ M) : e.2 ∈ S := by
  rw [← h.verts_eq, mem_verts]; exact ⟨e, he, Or.inr rfl⟩

/-- edges of a matching sharing a vertex are equal -/
lemma IsPM.eq_of_common {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M)
    {e f} (he : e ∈ M) (hf : f ∈ M) {v : Fin n} (hve : v = e.1 ∨ v = e.2)
    (hvf : v = f.1 ∨ v = f.2) : e = f := by
  by_contra hne
  have := h.2.1 e he f hf hne
  rcases hve with rfl | rfl <;> rcases hvf with h1 | h1 <;> simp_all

lemma pairs_disjoint {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) :
    (M : Set (Fin n × Fin n)).PairwiseDisjoint (fun e => ({e.1, e.2} : Finset (Fin n))) := by
  intro e he f hf hne
  have := h.2.1 e he f hf hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [mem_insert, mem_singleton] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with h1 | h1 <;> simp_all

lemma card_eq_two_mul {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) :
    S.card = 2 * M.card := by
  rw [← h.2.2, card_biUnion (pairs_disjoint h)]
  rw [Finset.sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
  intro e he
  rw [card_pair (h.lt he).ne]

lemma mem_pms {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} : M ∈ pms S ↔ IsPM S M := by
  unfold pms
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro e he
  rw [mem_product]
  exact ⟨h.fst_mem he, h.snd_mem he⟩

/-- **(P1)** the empty Pfaffian is one -/
theorem pfaff_empty (A : Matrix (Fin n) (Fin n) R) : pfaff A ∅ = 1 := by
  have : pms (∅ : Finset (Fin n)) = {∅} := by
    ext M
    rw [mem_pms, mem_singleton]
    constructor
    · intro h
      have := card_eq_two_mul h
      simp only [card_empty] at this
      exact card_eq_zero.mp (by omega)
    · rintro rfl
      refine ⟨by simp, by simp, by simp⟩
  simp [pfaff, this, crossings]

/-- **(P1)** Pfaffians of odd sets vanish -/
theorem pfaff_eq_zero_of_odd (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)}
    (hS : Odd S.card) : pfaff A S = 0 := by
  have : pms S = ∅ := by
    ext M
    simp only [mem_pms, Finset.notMem_empty, iff_false]
    intro h
    have := card_eq_two_mul h
    rw [this] at hS
    exact (Nat.not_even_iff_odd.mpr hS) (even_two_mul _)
  simp [pfaff, this]

/-! ### Sum forms of the counts -/

/-- crossing indicator of an ordered pair of edges -/
def cr (e f : Fin n × Fin n) : ℕ := if e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 then 1 else 0

lemma crossings_eq_sum (M : Finset (Fin n × Fin n)) :
    crossings M = ∑ e ∈ M, ∑ f ∈ M, cr e f := by
  unfold crossings cr
  rw [card_filter, sum_product]

lemma inv_eq_sum (X Y : Finset (Fin n)) :
    inv X Y = ∑ x ∈ X, ∑ y ∈ Y, if y < x then 1 else 0 := by
  unfold inv
  rw [card_filter, sum_product]

lemma sum_mod_two_congr {ι : Type*} {s : Finset ι} {g h : ι → ℕ}
    (H : ∀ i ∈ s, g i % 2 = h i % 2) : (∑ i ∈ s, g i) % 2 = (∑ i ∈ s, h i) % 2 := by
  rw [sum_nat_mod, sum_congr rfl H, ← sum_nat_mod]

lemma four_parity {a b c d : Fin n} (hab : a < b) (hcd : c < d) (h1 : a ≠ c) (h2 : a ≠ d)
    (h3 : b ≠ c) (h4 : b ≠ d) :
    inv {a, b} {c, d} % 2 = (cr (a, b) (c, d) + cr (c, d) (a, b)) % 2 := by
  rw [inv_eq_sum, sum_pair hab.ne, sum_pair hcd.ne, sum_pair hcd.ne]
  unfold cr
  simp only [Fin.lt_def, ne_eq, ← Fin.val_inj] at *
  split_ifs <;> omega

/-! ### Constructions of matchings -/

lemma verts_union (M₁ M₂ : Finset (Fin n × Fin n)) : verts (M₁ ∪ M₂) = verts M₁ ∪ verts M₂ := by
  unfold verts; rw [union_biUnion]

lemma IsPM.subset {S : Finset (Fin n)} {M M₁ : Finset (Fin n × Fin n)} (h : IsPM S M)
    (h1 : M₁ ⊆ M) : IsPM (verts M₁) M₁ :=
  ⟨fun e he => h.1 e (h1 he), fun e he f hf => h.2.1 e (h1 he) f (h1 hf), rfl⟩

lemma IsPM.disjoint_verts {S : Finset (Fin n)} {M M₁ M₂ : Finset (Fin n × Fin n)} (h : IsPM S M)
    (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hd : Disjoint M₁ M₂) : Disjoint (verts M₁) (verts M₂) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [mem_verts] at hv hv'
  obtain ⟨e, he, hve⟩ := hv
  obtain ⟨f, hf, hvf⟩ := hv'
  have := h.eq_of_common (h1 he) (h2 hf) hve hvf
  subst this
  exact Finset.disjoint_left.mp hd he hf

lemma IsPM.sdiff_verts {S : Finset (Fin n)} {M M₁ : Finset (Fin n × Fin n)} (h : IsPM S M)
    (h1 : M₁ ⊆ M) : S \ verts M₁ = verts (M \ M₁) := by
  have hd := h.disjoint_verts h1 sdiff_subset disjoint_sdiff
  have hM : M = M₁ ∪ (M \ M₁) := (union_sdiff_of_subset h1).symm
  rw [← h.verts_eq]
  conv_lhs => rw [hM]
  rw [verts_union, union_sdiff_cancel_left hd]

lemma IsPM.sdiff {S : Finset (Fin n)} {M M₁ : Finset (Fin n × Fin n)} (h : IsPM S M)
    (h1 : M₁ ⊆ M) : IsPM (S \ verts M₁) (M \ M₁) := by
  rw [h.sdiff_verts h1]
  exact h.subset sdiff_subset

lemma IsPM.union {I J : Finset (Fin n)} {M₁ M₂ : Finset (Fin n × Fin n)} (h1 : IsPM I M₁)
    (h2 : IsPM J M₂) (hd : Disjoint I J) : IsPM (I ∪ J) (M₁ ∪ M₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    exacts [h1.lt he, h2.lt he]
  · have key : ∀ e ∈ M₁, ∀ f ∈ M₂, e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
      intro e he f hf
      have a1 := h1.fst_mem he; have a2 := h1.snd_mem he
      have b1 := h2.fst_mem hf; have b2 := h2.snd_mem hf
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        first
        | exact Finset.disjoint_left.mp hd a1 (heq ▸ b1)
        | exact Finset.disjoint_left.mp hd a1 (heq ▸ b2)
        | exact Finset.disjoint_left.mp hd a2 (heq ▸ b1)
        | exact Finset.disjoint_left.mp hd a2 (heq ▸ b2)
    intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact h1.2.1 e he f hf hne
    · exact key e he f hf
    · have := key f hf e he
      exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
    · exact h2.2.1 e he f hf hne
  · show verts (M₁ ∪ M₂) = I ∪ J
    rw [verts_union, h1.verts_eq, h2.verts_eq]

/-! ### The splitting lemma for the crossing sign -/

/-- **Splitting lemma.** If `M` is a perfect matching of `S` and `M₁ ⊆ M`, then the crossing sign
of `M` is the product of the crossing signs of `M₁` and `M \ M₁` and of `(-1)` to the number of
inversions between the vertex set of `M₁` and its complement in `S`. -/
theorem neg_one_pow_crossings_split {S : Finset (Fin n)} {M M₁ : Finset (Fin n × Fin n)}
    (h : IsPM S M) (h1 : M₁ ⊆ M) :
    (-1 : R) ^ crossings M = (-1) ^ crossings M₁ * (-1) ^ crossings (M \ M₁) *
      (-1) ^ inv (verts M₁) (S \ verts M₁) := by
  set M₂ := M \ M₁ with hM₂
  have hd : Disjoint M₁ M₂ := disjoint_sdiff
  have hM : M = M₁ ∪ M₂ := (union_sdiff_of_subset h1).symm
  have hc : crossings M = crossings M₁ + crossings M₂ +
      ∑ e ∈ M₁, ∑ f ∈ M₂, (cr e f + cr f e) := by
    rw [crossings_eq_sum, crossings_eq_sum, crossings_eq_sum, hM, sum_union hd]
    simp only [sum_union hd, sum_add_distrib]
    rw [sum_comm (s := M₂) (t := M₁) (f := fun f e => cr f e)]
    ring
  have hi : inv (verts M₁) (S \ verts M₁) = ∑ e ∈ M₁, ∑ f ∈ M₂, inv {e.1, e.2} {f.1, f.2} := by
    rw [h.sdiff_verts h1, inv_eq_sum, verts, sum_biUnion (pairs_disjoint (h.subset h1))]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm, verts, sum_biUnion (pairs_disjoint (h.subset sdiff_subset))]
    refine sum_congr rfl fun f _ => ?_
    rw [inv_eq_sum, sum_comm]
  have hmod : (∑ e ∈ M₁, ∑ f ∈ M₂, (cr e f + cr f e)) % 2 = inv (verts M₁) (S \ verts M₁) % 2 := by
    rw [hi]
    refine sum_mod_two_congr fun e he => sum_mod_two_congr fun f hf => ?_
    have hne : e ≠ f := fun hef => Finset.disjoint_left.mp hd he (hef ▸ hf)
    have := h.2.1 e (h1 he) f (sdiff_subset hf) hne
    rw [four_parity (h.lt (h1 he)) (h.lt (sdiff_subset hf)) this.1 this.2.1 this.2.2.1 this.2.2.2]
  rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, hc,
    neg_one_pow_eq_pow_mod_two (n := crossings M₁ + crossings M₂ + _)]
  congr 1
  omega

/-! ### Expansion along a vertex -/

lemma sp_lt {a b : Fin n} (h : a ≠ b) : (sp a b).1 < (sp a b).2 := by
  unfold sp; split_ifs with h' <;> simp only
  · exact h'
  · exact lt_of_le_of_ne (not_lt.mp h') h.symm

lemma verts_sp {a b : Fin n} : verts {sp a b} = {a, b} := by
  unfold verts sp; rw [singleton_biUnion]; split_ifs
  · rfl
  · exact pair_comm _ _

lemma isPM_sp {a b : Fin n} (h : a ≠ b) : IsPM {a, b} {sp a b} := by
  refine ⟨?_, ?_, verts_sp⟩
  · intro e he; rw [mem_singleton] at he; subst he; exact sp_lt h
  · intro e he f hf hne; rw [mem_singleton] at he hf; subst he hf; exact absurd rfl hne

lemma mem_sp_self (a b : Fin n) : a = (sp a b).1 ∨ a = (sp a b).2 := by
  unfold sp; split_ifs <;> simp

lemma mem_sp_other (a b : Fin n) : b = (sp a b).1 ∨ b = (sp a b).2 := by
  unfold sp; split_ifs <;> simp

lemma sp_eq_of_mem {S : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsPM S M) {v : Fin n}
    {e} (he : e ∈ M) (hv : v = e.1 ∨ v = e.2) : ∃ x, x ≠ v ∧ sp v x = e := by
  have hlt := h.lt he
  rcases hv with rfl | rfl
  · exact ⟨e.2, hlt.ne', by simp [sp, hlt]⟩
  · exact ⟨e.1, hlt.ne, by simp [sp, not_lt.mpr hlt.le]⟩

lemma sp_inj {v x y : Fin n} (_hx : x ≠ v) (_hy : y ≠ v) (h : sp v x = sp v y) : x = y := by
  unfold sp at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> first | exact h.2 | exact h.1 | omega

lemma sp_erase_erase {S : Finset (Fin n)} (v x : Fin n) : S \ {v, x} = (S.erase v).erase x := by
  ext y; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]; tauto

lemma crossings_singleton (e : Fin n × Fin n) : crossings {e} = 0 := by
  rw [crossings_eq_sum]; simp [cr]

/-- the term of the matching expansion -/
lemma pfaff_term_insert (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)} {v x : Fin n}
    (hv : v ∈ S) (hx : x ∈ S.erase v) {M' : Finset (Fin n × Fin n)}
    (hM' : IsPM ((S.erase v).erase x) M') :
    IsPM S (insert (sp v x) M') ∧ sp v x ∉ M' ∧
    (-1 : R) ^ crossings (insert (sp v x) M') * ∏ e ∈ insert (sp v x) M', A e.1 e.2 =
      (-1) ^ inv {v, x} ((S.erase v).erase x) * A (sp v x).1 (sp v x).2 *
        ((-1) ^ crossings M' * ∏ e ∈ M', A e.1 e.2) := by
  have hxv : x ≠ v := (mem_erase.mp hx).1
  have hxS : x ∈ S := (mem_erase.mp hx).2
  set T := (S.erase v).erase x
  set e := sp v x
  have hdisj : Disjoint ({v, x} : Finset (Fin n)) T := by
    rw [Finset.disjoint_left]; intro y hy hyT
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [T] at hyT
  have hST : ({v, x} : Finset (Fin n)) ∪ T = S := by
    ext y
    by_cases h1 : y = v
    · subst h1; simp [hv]
    by_cases h2 : y = x
    · subst h2; simp [hxS]
    simp [T, h1, h2]
  have hPM : IsPM S (insert e M') := by
    rw [insert_eq, ← hST]; exact (isPM_sp hxv.symm).union hM' hdisj
  have heM' : e ∉ M' := by
    intro he
    have h1 := hM'.fst_mem he
    have h2 := hM'.snd_mem he
    rcases mem_sp_self v x with h | h
    · exact Finset.disjoint_left.mp hdisj (by simp) (h ▸ h1)
    · exact Finset.disjoint_left.mp hdisj (by simp) (h ▸ h2)
  refine ⟨hPM, heM', ?_⟩
  have hsub : ({e} : Finset _) ⊆ insert e M' := singleton_subset_iff.mpr (mem_insert_self _ _)
  rw [neg_one_pow_crossings_split hPM hsub, crossings_singleton, verts_sp, sp_erase_erase,
    insert_sdiff_of_mem _ (mem_singleton_self e), sdiff_singleton_eq_erase,
    erase_eq_of_notMem heM', prod_insert heM']
  ring

/-- **Expansion along a vertex** `v ∈ S`: `pfaff A S = ∑_x ± A_{vx} pfaff A (S \ {v, x})`, where
`A_{vx}` is read with the smaller index first. -/
theorem pfaff_expand (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) :
    pfaff A S = ∑ x ∈ S.erase v, (-1 : R) ^ inv {v, x} ((S.erase v).erase x) *
      A (sp v x).1 (sp v x).2 * pfaff A ((S.erase v).erase x) := by
  set t : Finset (Fin n × Fin n) → R := fun M => (-1 : R) ^ crossings M * ∏ e ∈ M, A e.1 e.2
  have step1 : pfaff A S = ∑ M ∈ pms S, ∑ x ∈ S.erase v, if sp v x ∈ M then t M else 0 := by
    unfold pfaff
    refine sum_congr rfl fun M hM => ?_
    rw [mem_pms] at hM
    have hvM : v ∈ verts M := hM.verts_eq ▸ hv
    obtain ⟨f, hf, hvf⟩ := mem_verts.mp hvM
    obtain ⟨x0, hx0v, hx0⟩ := sp_eq_of_mem hM hf hvf
    have hx0S : x0 ∈ S.erase v := by
      refine mem_erase.mpr ⟨hx0v, ?_⟩
      rcases mem_sp_other v x0 with h | h
      · rw [h, hx0]; exact hM.fst_mem hf
      · rw [h, hx0]; exact hM.snd_mem hf
    have hx0M : sp v x0 ∈ M := hx0 ▸ hf
    rw [sum_eq_single_of_mem x0 hx0S]
    · simp only [hx0M, ↓reduceIte, t]
    intro y hy hne
    split_ifs with hyM
    swap; · rfl
    exfalso
    have := hM.eq_of_common hyM (hx0 ▸ hf) (mem_sp_self v y) (mem_sp_self v x0)
    exact hne (sp_inj (mem_erase.mp hy).1 hx0v this)
  rw [step1, sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, pfaff, mul_sum]
  symm
  refine sum_nbij' (insert (sp v x)) (fun M => M.erase (sp v x)) ?_ ?_ ?_ ?_ ?_
  · intro M' hM'
    rw [mem_pms] at hM'
    obtain ⟨h1, _, _⟩ := pfaff_term_insert A hv hx hM'
    simp [mem_pms, h1]
  · intro M hM
    rw [mem_filter, mem_pms] at hM
    rw [mem_pms, ← sp_erase_erase, ← verts_sp, ← sdiff_singleton_eq_erase (sp v x) M]
    exact hM.1.sdiff (singleton_subset_iff.mpr hM.2)
  · intro M' hM'
    rw [mem_pms] at hM'
    exact erase_insert (pfaff_term_insert A hv hx hM').2.1
  · intro M hM
    rw [mem_filter] at hM
    exact insert_erase hM.2
  · intro M' hM'
    rw [mem_pms] at hM'
    exact ((pfaff_term_insert A hv hx hM').2.2).symm.trans (by ring)

/-- **(P2)** Expansion along the minimum `i` of `S`. -/
theorem pfaff_expand_min (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (hmin : ∀ k ∈ S, i ≤ k) :
    pfaff A S = ∑ j ∈ S.filter (i < ·),
      (-1 : R) ^ ((S.filter fun k => i < k ∧ k < j).card) * A i j *
        pfaff A ((S.erase i).erase j) := by
  rw [pfaff_expand A hi]
  have hset : S.erase i = S.filter (i < ·) := by
    ext k; simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hk, hkS⟩; exact ⟨hkS, lt_of_le_of_ne (hmin k hkS) (Ne.symm hk)⟩
    · rintro ⟨hkS, hk⟩; exact ⟨hk.ne', hkS⟩
  refine sum_congr hset fun j hj => ?_
  have hij : i < j := (mem_filter.mp hj).2
  have hsp : sp i j = (i, j) := by simp [sp, hij]
  rw [hsp]
  congr 3
  rw [inv_eq_sum, sum_pair hij.ne]
  have h0 : ∑ y ∈ (S.erase i).erase j, (if y < i then 1 else 0 : ℕ) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hyS : y ∈ S := mem_of_mem_erase (mem_of_mem_erase hy)
    simp [not_lt.mpr (hmin y hyS)]
  rw [h0, zero_add, ← card_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hkj, hki, hkS⟩, hk⟩; exact ⟨hkS, lt_of_le_of_ne (hmin k hkS) (Ne.symm hki), hk⟩
  · rintro ⟨hkS, hik, hk⟩; exact ⟨⟨hk.ne, hik.ne', hkS⟩, hk⟩

/-- the Pfaffian only reads the entries `A a b` with `a < b` in `S` -/
lemma pfaff_congr {A B : Matrix (Fin n) (Fin n) R} {S : Finset (Fin n)}
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → A a b = B a b) : pfaff A S = pfaff B S := by
  unfold pfaff
  refine sum_congr rfl fun M hM => ?_
  rw [mem_pms] at hM
  congr 1
  exact prod_congr rfl fun e he => h _ (hM.fst_mem he) _ (hM.snd_mem he) (hM.lt he)

/-- if all entries at a vertex `v ∈ S` vanish, the Pfaffian vanishes -/
lemma pfaff_eq_zero_of_vertex {A : Matrix (Fin n) (Fin n) R} {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) (h : ∀ a b, a < b → (a = v ∨ b = v) → A a b = 0) : pfaff A S = 0 := by
  unfold pfaff
  refine sum_eq_zero fun M hM => ?_
  rw [mem_pms] at hM
  obtain ⟨f, hf, hvf⟩ := mem_verts.mp (hM.verts_eq ▸ hv : v ∈ verts M)
  rw [prod_eq_zero hf (h _ _ (hM.lt hf) (hvf.imp Eq.symm Eq.symm)), mul_zero]

/-- **(P6)** the Pfaffian commutes with ring homomorphisms -/
theorem map_pfaff {R' : Type*} [CommRing R'] (f : R →+* R') (A : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) : f (pfaff A S) = pfaff (A.map f) S := by
  simp [pfaff, map_sum, map_mul, map_prod, map_pow, map_neg, map_one]

/-- **(P4)** diagonal congruence -/
theorem pfaff_diag (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (S : Finset (Fin n)) :
    pfaff (Matrix.of fun i j => d i * A i j * d j) S = (∏ i ∈ S, d i) * pfaff A S := by
  unfold pfaff
  rw [mul_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [mem_pms] at hM
  have h1 : ∏ i ∈ S, d i = ∏ e ∈ M, (d e.1 * d e.2) := by
    rw [← hM.verts_eq, verts, prod_biUnion (pairs_disjoint hM)]
    exact prod_congr rfl fun e he => prod_pair (hM.lt he).ne
  simp only [Matrix.of_apply]
  rw [h1, prod_congr rfl (g := fun e => (d e.1 * d e.2) * A e.1 e.2) (fun e _ => by ring),
    prod_mul_distrib]
  ring

/-- **(P3)** The sum formula: `pfaff (A + B) S = ∑_{I ⊆ S} ± pfaff A I * pfaff B (S \ I)`. -/
theorem pfaff_add (A B : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    pfaff (A + B) S = ∑ I ∈ S.powerset,
      (-1 : R) ^ (inv I (S \ I)) * pfaff A I * pfaff B (S \ I) := by
  calc pfaff (A + B) S
      = ∑ p ∈ (pms S).sigma (fun M => M.powerset), (-1 : R) ^ crossings p.1 *
          ((∏ e ∈ p.2, A e.1 e.2) * ∏ e ∈ p.1 \ p.2, B e.1 e.2) := by
        rw [Finset.sum_sigma]
        unfold pfaff
        refine sum_congr rfl fun M _ => ?_
        simp only [Matrix.add_apply]
        rw [prod_add, mul_sum]
    _ = ∑ q ∈ S.powerset.sigma (fun I => pms I ×ˢ pms (S \ I)),
          (-1 : R) ^ inv q.1 (S \ q.1) *
            ((-1) ^ crossings q.2.1 * ∏ e ∈ q.2.1, A e.1 e.2) *
            ((-1) ^ crossings q.2.2 * ∏ e ∈ q.2.2, B e.1 e.2) := by
        refine sum_bij' (fun p _ => ⟨verts p.2, (p.2, p.1 \ p.2)⟩)
          (fun q _ => ⟨q.2.1 ∪ q.2.2, q.2.1⟩) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rw [mem_sigma, mem_powerset, mem_pms] at hp
          rw [mem_sigma, mem_powerset, mem_product, mem_pms, mem_pms]
          refine ⟨?_, hp.1.subset hp.2, hp.1.sdiff hp.2⟩
          rw [← hp.1.verts_eq]
          exact biUnion_subset_biUnion_of_subset_left _ hp.2
        · intro q hq
          rw [mem_sigma, mem_powerset, mem_product, mem_pms, mem_pms] at hq
          rw [mem_sigma, mem_powerset, mem_pms]
          refine ⟨?_, subset_union_left⟩
          have := hq.2.1.union hq.2.2 disjoint_sdiff
          rwa [union_sdiff_of_subset hq.1] at this
        · intro p hp
          rw [mem_sigma, mem_powerset] at hp
          exact Sigma.ext (union_sdiff_of_subset hp.2) (heq_of_eq rfl)
        · intro q hq
          rw [mem_sigma, mem_powerset, mem_product, mem_pms, mem_pms] at hq
          have hd : Disjoint q.2.1 q.2.2 := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact Finset.disjoint_left.mp disjoint_sdiff (hq.2.1.fst_mem h1) (hq.2.2.fst_mem h2)
          refine Sigma.ext hq.2.1.verts_eq (heq_of_eq ?_)
          simp only
          rw [union_sdiff_cancel_left hd]
        · intro p hp
          rw [mem_sigma, mem_powerset, mem_pms] at hp
          simp only
          rw [neg_one_pow_crossings_split hp.1 hp.2]
          ring
    _ = _ := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun I _ => ?_
        unfold pfaff
        rw [sum_product]
        simp only [mul_sum, sum_mul]
        conv_rhs => rw [sum_comm]

/-- **(P3)** The block case: if `A` vanishes on all edges with exactly one endpoint in `S₁ ⊆ S`,
the Pfaffian on `S` factors. -/
theorem pfaff_block (A : Matrix (Fin n) (Fin n) R) {S S₁ : Finset (Fin n)} (hS₁ : S₁ ⊆ S)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → (a ∈ S₁ ↔ b ∉ S₁) → A a b = 0) :
    pfaff A S = (-1 : R) ^ (inv S₁ (S \ S₁)) * pfaff A S₁ * pfaff A (S \ S₁) := by
  classical
  set A₁ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b => if a ∈ S₁ ∧ b ∈ S₁ then A a b else 0 with hA₁
  set A₂ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b => if a ∉ S₁ ∧ b ∉ S₁ then A a b else 0 with hA₂
  have hA : pfaff A S = pfaff (A₁ + A₂) S := by
    refine pfaff_congr fun a ha b hb hab => ?_
    simp only [Matrix.add_apply, hA₁, hA₂, Matrix.of_apply]
    by_cases h1 : a ∈ S₁ <;> by_cases h2 : b ∈ S₁ <;> simp [h1, h2] <;>
      exact h a ha b hb hab (by simp [h1, h2])
  have e1 : pfaff A₁ S₁ = pfaff A S₁ :=
    pfaff_congr fun a ha b hb _ => by simp [hA₁, ha, hb]
  have e2 : pfaff A₂ (S \ S₁) = pfaff A (S \ S₁) :=
    pfaff_congr fun a ha b hb _ => by simp [hA₂, (mem_sdiff.mp ha).2, (mem_sdiff.mp hb).2]
  rw [hA, pfaff_add, sum_eq_single_of_mem S₁ (mem_powerset.mpr hS₁), e1, e2]
  · intro I hI hne
    rw [mem_powerset] at hI
    by_cases hsub : I ⊆ S₁
    · obtain ⟨v, hvS₁, hvI⟩ : ∃ v ∈ S₁, v ∉ I := by
        by_contra hc; push Not at hc; exact hne (Subset.antisymm hsub hc)
      rw [pfaff_eq_zero_of_vertex (S := S \ I) (v := v) (mem_sdiff.mpr ⟨hS₁ hvS₁, hvI⟩), mul_zero]
      intro a b _ hab
      rcases hab with rfl | rfl <;> simp [hA₂, hvS₁]
    · obtain ⟨v, hvI, hvS₁⟩ := not_subset.mp hsub
      rw [pfaff_eq_zero_of_vertex (A := A₁) (S := I) hvI, mul_zero, zero_mul]
      intro a b _ hab
      rcases hab with rfl | rfl <;> simp [hA₁, hvS₁]

/-! ### The generic Pfaffian -/

/-- **(P6)** `altMat x` is alternating -/
theorem isAlt_altMat (x : Edge n → R) : IsAlt (altMat x) := by
  refine ⟨fun i j => ?_, fun i => by simp [altMat]⟩
  unfold altMat
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

/-- **(P6)** evaluation of the Pfaffian polynomial -/
theorem aeval_pfPoly {B : Type*} [CommRing B] [Algebra R B] (y : Edge n → B) :
    MvPolynomial.aeval y (pfPoly R n) = pfaff (altMat y) univ := by
  unfold pfPoly
  rw [show (MvPolynomial.aeval y) (pfaff (altMat fun e => MvPolynomial.X e) univ) =
      (MvPolynomial.aeval y).toRingHom (pfaff (altMat fun e => MvPolynomial.X e) univ) from rfl,
    map_pfaff]
  refine pfaff_congr fun a _ b _ hab => ?_
  simp [altMat, hab]

/-! ### Two equal vertices -/

lemma inv_union_right (X Y Z : Finset (Fin n)) (h : Disjoint Y Z) :
    inv X (Y ∪ Z) = inv X Y + inv X Z := by
  simp only [inv_eq_sum, sum_union h, sum_add_distrib]

lemma inv_pair_left {a b : Fin n} (h : a ≠ b) (W : Finset (Fin n)) :
    inv {a, b} W = inv {a} W + inv {b} W := by
  simp only [inv_eq_sum, sum_pair h, sum_singleton]

lemma four_parity_two {m i j y : Fin n} (h1 : m ≠ i) (h2 : m ≠ j) (_h3 : m ≠ y) (h4 : i ≠ j)
    (h5 : i ≠ y) (h6 : j ≠ y) :
    (inv {m, i} {j, y} + (if i < m then 1 else 0) + (if y < j then 1 else 0) + 1) % 2 =
      (inv {m, j} {i, y} + (if j < m then 1 else 0) + (if y < i then 1 else 0)) % 2 := by
  rw [inv_eq_sum, inv_eq_sum, sum_pair h1, sum_pair h2, sum_pair h6, sum_pair h6, sum_pair h5,
    sum_pair h5]
  simp only [Fin.lt_def, ne_eq, ← Fin.val_inj] at *
  split_ifs <;> omega

lemma entry_sp {C : Matrix (Fin n) (Fin n) R} (hC : IsAlt C) (a b : Fin n) :
    C (sp a b).1 (sp a b).2 = (-1) ^ (if b < a then 1 else 0) * C a b := by
  by_cases h1 : a < b
  · simp [sp, h1, not_lt.mpr h1.le]
  by_cases h2 : b < a
  · simp [sp, h1, h2, hC.1 a b]
  have : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  subst this; simp [sp]

lemma eq_pair_union_erase {T : Finset (Fin n)} {j y : Fin n} (hj : j ∈ T) (hy : y ∈ T.erase j) :
    T = {j, y} ∪ (T.erase j).erase y := by
  ext z
  by_cases h1 : z = j
  · subst h1; simp [hj]
  by_cases h2 : z = y
  · subst h2; simp [mem_of_mem_erase hy]
  simp [h1, h2]

/-- A Pfaffian of an alternating matrix with two equal vertices `i ≠ j` (equal rows off `{i, j}`,
and `C i j = 0`) vanishes on every `S ∋ i, j`. -/
theorem pfaff_eq_zero_of_twin {C : Matrix (Fin n) (Fin n) R} (hC : IsAlt C) {i j : Fin n}
    (hij : i ≠ j) (hrow : ∀ x, x ≠ i → x ≠ j → C i x = C j x) (hCij : C i j = 0)
    (S : Finset (Fin n)) (hi : i ∈ S) (hj : j ∈ S) : pfaff C S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases hm : ∃ m ∈ S, m ≠ i ∧ m ≠ j
  · obtain ⟨m, hmS, hmi, hmj⟩ := hm
    rw [pfaff_expand C hmS]
    have hiS : i ∈ S.erase m := mem_erase.mpr ⟨hmi.symm, hi⟩
    have hjS : j ∈ S.erase m := mem_erase.mpr ⟨hmj.symm, hj⟩
    rw [sum_eq_add_of_mem i j hiS hjS hij]
    swap
    · intro x hx hxij
      have hsub : (S.erase m).erase x ⊂ S :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hmS)
      rw [ih _ hsub (by simp [Ne.symm hxij.1, hmi.symm, hi]) (by simp [Ne.symm hxij.2, hmj.symm, hj]), mul_zero]
    set U := ((S.erase m).erase i).erase j with hU
    have hjTi : j ∈ (S.erase m).erase i := by simp [hij.symm, hmj.symm, hj]
    have hiTj : i ∈ (S.erase m).erase j := by simp [hij, hmi.symm, hi]
    rw [pfaff_expand C hjTi, pfaff_expand C hiTj, erase_right_comm (a := j) (b := i), ← hU,
      mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun y hy => ?_
    have hyU := hy
    simp only [hU, mem_erase] at hy
    obtain ⟨hyj, hyi, hym, hyS⟩ := hy
    set W := U.erase y
    have hTi : (S.erase m).erase i = {j, y} ∪ W := by
      refine eq_pair_union_erase hjTi ?_
      rw [← hU]; exact hyU
    have hTj : (S.erase m).erase j = {i, y} ∪ W := by
      have := eq_pair_union_erase hiTj (y := y) (by rw [erase_right_comm, ← hU]; exact hyU)
      rwa [erase_right_comm (s := S.erase m), ← hU] at this
    have hdj : Disjoint ({j, y} : Finset (Fin n)) W := by
      rw [Finset.disjoint_left]; intro z hz hzW
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [W, hU] at hzW
    have hdi : Disjoint ({i, y} : Finset (Fin n)) W := by
      rw [Finset.disjoint_left]; intro z hz hzW
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [W, hU] at hzW
    have hpar := four_parity_two hmi hmj (Ne.symm hym) hij (Ne.symm hyi) (Ne.symm hyj)
    have hCm : C m j = C m i := by
      rw [hC.1 j m, hC.1 i m, hrow m hmi hmj]
    have hCy : C j y = C i y := (hrow y hyi hyj).symm
    rw [hTi, hTj, inv_union_right _ _ _ hdj, inv_union_right _ _ _ hdi,
      inv_pair_left hmi W, inv_pair_left hmj W,
      inv_pair_left hyj.symm W, inv_pair_left hyi.symm W, entry_sp hC, entry_sp hC, entry_sp hC,
      entry_sp hC, hCm, hCy]
    set E1 := inv {m} W + inv {i} W + inv {m, i} {j, y} + (if i < m then 1 else 0) +
      (inv {j} W + inv {y} W) + (if y < j then 1 else 0)
    set E2 := inv {m} W + inv {j} W + inv {m, j} {i, y} + (if j < m then 1 else 0) +
      (inv {i} W + inv {y} W) + (if y < i then 1 else 0)
    have key : (-1 : R) ^ E2 = - (-1) ^ E1 := by
      rw [neg_one_pow_eq_pow_mod_two (n := E2), show E2 % 2 = (E1 + 1) % 2 by omega,
        ← neg_one_pow_eq_pow_mod_two, pow_succ]
      ring
    calc _ = ((-1 : R) ^ E1 + (-1) ^ E2) * (C m i * C i y * pfaff C W) := by
          simp only [E1, E2, pow_add]; ring
      _ = 0 := by rw [key]; ring
  · push Not at hm
    rw [pfaff_expand C hi]
    refine sum_eq_zero fun x hx => ?_
    have hxj : x = j := by
      obtain ⟨hxi, hxS⟩ := mem_erase.mp hx
      by_contra h; exact absurd (hm x hxS hxi) h
    subst hxj
    rw [entry_sp hC, hCij]; ring

/-! ### Transvections -/

lemma transvection_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (c : R) (a b : Fin n) :
    (((1 + Matrix.single j i c) * A * (1 + Matrix.single j i c)ᵀ : Matrix (Fin n) (Fin n) R)) a b =
      A a b + (if a = j then c * A i b else 0) + (if b = j then c * A a i else 0) +
        (if a = j ∧ b = j then c * c * A i i else 0) := by
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Matrix.transpose_apply, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]
  by_cases ha : a = j <;> by_cases hb : b = j
  · subst ha hb; simp only [ite_true]; ring
  · subst ha; simp only [ite_true, Ne.symm hb, hb, ite_false]; ring
  · subst hb; simp only [ite_true, Ne.symm ha, ha, ite_false]; ring
  · simp only [Ne.symm ha, Ne.symm hb, ha, hb, ite_false]; ring

lemma transvection_apply_of_isAlt {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) (i j : Fin n)
    (c : R) (a b : Fin n) :
    (((1 + Matrix.single j i c) * A * (1 + Matrix.single j i c)ᵀ : Matrix (Fin n) (Fin n) R)) a b =
      A a b + (if a = j then c * A i b else 0) + (if b = j then c * A a i else 0) := by
  rw [transvection_apply, hA.2 i]
  simp

/-- **(P5)** the congruence by a transvection preserves alternation -/
theorem isAlt_transvection {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) (i j : Fin n) (c : R) :
    IsAlt (((1 + Matrix.single j i c) * A * (1 + Matrix.single j i c)ᵀ :
      Matrix (Fin n) (Fin n) R)) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · rw [transvection_apply_of_isAlt hA, transvection_apply_of_isAlt hA, hA.1 a b, hA.1 a i,
      hA.1 i b]
    split_ifs <;> ring
  · rw [transvection_apply_of_isAlt hA, hA.2 a, hA.1 a i]
    split_ifs <;> ring

/-- **(P5)** Transvection invariance: for alternating `A`, `i ≠ j` and `T = 1 + c E_{ji}` (adding
`c` times row/column `i` to row/column `j`), `pfaff (T A Tᵀ) S = pfaff A S` whenever
`j ∈ S → i ∈ S`. -/
theorem pfaff_transvection {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {i j : Fin n}
    (hij : i ≠ j) (c : R) {S : Finset (Fin n)} (hS : j ∈ S → i ∈ S) :
    pfaff (((1 + Matrix.single j i c) * A * (1 + Matrix.single j i c)ᵀ :
      Matrix (Fin n) (Fin n) R)) S = pfaff A S := by
  set B : Matrix (Fin n) (Fin n) R :=
    ((1 + Matrix.single j i c) * A * (1 + Matrix.single j i c)ᵀ : Matrix (Fin n) (Fin n) R)
    with hB
  have hBoff : ∀ a b, a ≠ j → b ≠ j → B a b = A a b := by
    intro a b ha hb
    rw [hB, transvection_apply_of_isAlt hA]; simp [ha, hb]
  by_cases hjS : j ∈ S
  swap
  · exact pfaff_congr fun a ha b hb _ =>
      hBoff a b (fun h => hjS (h ▸ ha)) (fun h => hjS (h ▸ hb))
  have hiS := hS hjS
  set σ : Fin n → Fin n := fun k => if k = j then i else k with hσ
  set C : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => A (σ a) (σ b) with hC
  have hCalt : IsAlt C := ⟨fun a b => by simp [hC, hA.1 (σ a) (σ b)], fun a => by simp [hC, hA.2]⟩
  have hCoff : ∀ a b, a ≠ j → b ≠ j → C a b = A a b := by
    intro a b ha hb; simp [hC, hσ, ha, hb]
  have hC0 : pfaff C S = 0 := by
    refine pfaff_eq_zero_of_twin hCalt hij (fun x hxi hxj => ?_) ?_ S hiS hjS
    · simp [hC, hσ, hxj, hij]
    · simp [hC, hσ, hij, hA.2]
  have hsplit : pfaff B S = pfaff A S + c * pfaff C S := by
    rw [pfaff_expand B hjS, pfaff_expand A hjS, pfaff_expand C hjS, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hxj : x ≠ j := (mem_erase.mp hx).1
    have hT : ∀ a ∈ (S.erase j).erase x, a ≠ j := fun a ha h => by simp [h] at ha
    rw [pfaff_congr (A := B) (B := A) fun a ha b hb _ => hBoff a b (hT a ha) (hT b hb),
      pfaff_congr (A := C) (B := A) fun a ha b hb _ => hCoff a b (hT a ha) (hT b hb)]
    have hentry : B (sp j x).1 (sp j x).2 = A (sp j x).1 (sp j x).2 + c * C (sp j x).1 (sp j x).2 := by
      unfold sp
      split_ifs with h
      · rw [hB, transvection_apply_of_isAlt hA]; simp [hC, hσ, hxj]
      · rw [hB, transvection_apply_of_isAlt hA]; simp [hC, hσ, hxj]
    rw [hentry]; ring
  rw [hsplit, hC0, mul_zero, add_zero]

/-! ### The crossing sign is the sign of the listing permutation -/

lemma sign_eq_neg_one_pow {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      (-1) ^ (∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0) := by
  rw [σ.sign_eq_prod_prod_Iio]
  push_cast [Units.coe_prod]
  have h1 : ∀ j : Fin N, ∏ i ∈ Iio j, (if σ i < σ j then (1 : ℤ) else -1) =
      (-1) ^ (∑ i, if i < j ∧ σ j < σ i then 1 else 0) := by
    intro j
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← sum_filter, card_eq_sum_ones]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_Iio, mem_univ, true_and]
    constructor
    · rintro ⟨hij, h⟩
      exact ⟨hij, lt_of_le_of_ne (not_lt.mp h) (fun h' => hij.ne (σ.injective h'.symm))⟩
    · rintro ⟨hij, h⟩; exact ⟨hij, not_lt.mpr h.le⟩
  simp only [apply_ite (Units.val : ℤˣ → ℤ), Units.val_one, Units.val_neg]
  simp_rw [h1, prod_pow_eq_pow_sum]
  rw [sum_comm]

/-- position `2k + r` of the `r`-th endpoint of the `k`-th edge in a listing -/
def posn {m : ℕ} (k : Fin m) (r : Fin 2) : Fin (2 * m) := ⟨2 * k + r, by omega⟩

lemma posn_bijective {m : ℕ} : Function.Bijective (fun p : Fin m × Fin 2 => posn p.1 p.2) := by
  constructor
  · rintro ⟨k, r⟩ ⟨l, s⟩ h
    simp only [posn, Fin.mk.injEq] at h
    ext <;> simp <;> omega
  · intro j
    refine ⟨(⟨j / 2, by omega⟩, ⟨j % 2, by omega⟩), ?_⟩
    simp only [posn]; ext; simp; omega

lemma posn_lt_iff {m : ℕ} {k l : Fin m} {r s : Fin 2} :
    posn k r < posn l s ↔ k < l ∨ (k = l ∧ r < s) := by
  simp only [posn, Fin.lt_def, Fin.ext_iff]
  omega

lemma sum_posn {m : ℕ} {β : Type*} [AddCommMonoid β] (g : Fin (2 * m) → β) :
    ∑ j, g j = ∑ k : Fin m, ∑ r : Fin 2, g (posn k r) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ posn_bijective _ _ fun _ => rfl).symm

/-- **(P7)** For a perfect matching `M` of `Fin (2m)` and any listing `σ` of its edges (the `k`-th
edge occupying positions `2k`, `2k+1`, smaller endpoint first, the edges in any order), the sign of
`σ` is the crossing sign `(-1)^(crossings M)`.  In particular this holds for the listing in
increasing order of the smaller endpoints used in the paper. -/
theorem sign_listing_eq {m : ℕ} {M : Finset (Fin (2 * m) × Fin (2 * m))} (hM : M ∈ pms univ)
    (σ : Equiv.Perm (Fin (2 * m))) (hσ : ∀ k : Fin m, (σ (posn k 0), σ (posn k 1)) ∈ M) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1) ^ crossings M := by
  rw [mem_pms] at hM
  set E : Fin m → Fin (2 * m) × Fin (2 * m) := fun k => (σ (posn k 0), σ (posn k 1)) with hE
  have hEinj : Function.Injective E := by
    intro k l h
    have := congrArg Prod.fst h
    simp only [hE] at this
    have h2 := σ.injective this
    simp only [posn, Fin.mk.injEq] at h2
    ext; simp at h2; omega
  have hEimg : univ.image E = M := by
    refine eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := mem_image.mp he; exact hσ k
    · rw [card_image_of_injective _ hEinj, card_univ, Fintype.card_fin]
      have := card_eq_two_mul hM
      rw [card_univ, Fintype.card_fin] at this
      omega
  -- crossings as a sum over blocks
  have hcross : crossings M = ∑ k, ∑ l, cr (E k) (E l) := by
    rw [crossings_eq_sum, ← hEimg, sum_image fun a _ b _ h => hEinj h]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_image fun a _ b _ h => hEinj h]
  have hcr0 : ∀ k, cr (E k) (E k) = 0 := fun k => by simp [cr]
  have hcross' : crossings M = ∑ k, ∑ l, (if k < l then cr (E k) (E l) + cr (E l) (E k) else 0) := by
    rw [hcross]
    have : ∀ k l, cr (E k) (E l) = (if k < l then cr (E k) (E l) else 0) +
        (if l < k then cr (E k) (E l) else 0) := by
      intro k l
      rcases lt_trichotomy k l with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp [hcr0]
      · simp [h, not_lt.mpr h.le]
    rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => this k l]
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun k l => if l < k then cr (E k) (E l) else 0)]
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  -- inversions as a sum over blocks
  have hlt : ∀ k, (E k).1 < (E k).2 := fun k => hM.lt (hσ k)
  have hinv : (∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0) =
      ∑ k, ∑ l, (if k < l then inv {(E k).1, (E k).2} {(E l).1, (E l).2} else 0) := by
    rw [sum_posn]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [sum_posn, Fin.sum_univ_two]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have hne : (E l).1 ≠ (E l).2 := (hlt l).ne
    rcases lt_trichotomy k l with h | rfl | h
    · simp only [h, ↓reduceIte]
      rw [inv_eq_sum, sum_pair (hlt k).ne, sum_pair hne, sum_pair hne]
      simp only [posn_lt_iff, h, true_or, true_and, hE]
    · have := hlt k
      simp only [hE] at this
      simp [posn_lt_iff, not_lt.mpr this.le]
    · simp [posn_lt_iff, not_lt.mpr h.le, h.ne']
  have hmod : (∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0) % 2 = crossings M % 2 := by
    rw [hinv, hcross']
    refine sum_mod_two_congr fun k _ => sum_mod_two_congr fun l _ => ?_
    split_ifs with h
    · have hd := hM.2.1 (E k) (hσ k) (E l) (hσ l) (fun h' => h.ne (hEinj h'))
      exact four_parity (hlt k) (hlt l) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    · rfl
  rw [sign_eq_neg_one_pow, neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]

/-- **(P7)** The listing of the paper exists: for a perfect matching `M` of `Fin (2m)` there is a
permutation listing the edges of `M`, smaller endpoint first, in increasing order of the smaller
endpoints; by `sign_listing_eq` its sign is `(-1)^(crossings M)`. -/
theorem exists_sorted_listing {m : ℕ} {M : Finset (Fin (2 * m) × Fin (2 * m))}
    (hM : M ∈ pms univ) :
    ∃ σ : Equiv.Perm (Fin (2 * m)), (∀ k : Fin m, (σ (posn k 0), σ (posn k 1)) ∈ M) ∧
      StrictMono (fun k : Fin m => σ (posn k 0)) ∧
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1) ^ crossings M := by
  have hM' := mem_pms.mp hM
  set F := M.image Prod.fst
  have hfst : Set.InjOn Prod.fst (M : Set (Fin (2 * m) × Fin (2 * m))) := fun e he f hf h =>
    hM'.eq_of_common he hf (Or.inl rfl) (Or.inl h)
  have hF : F.card = m := by
    rw [card_image_of_injOn hfst]
    have := card_eq_two_mul hM'
    rw [card_univ, Fintype.card_fin] at this
    omega
  set o := F.orderIsoOfFin hF
  have hex : ∀ k : Fin m, ∃ e ∈ M, e.1 = (o k : Fin (2 * m)) := fun k => by
    obtain ⟨e, he, h⟩ := mem_image.mp (o k).2
    exact ⟨e, he, h⟩
  choose E hEM hE1 using hex
  set g : Fin m × Fin 2 → Fin (2 * m) := fun p => if p.2 = 0 then (E p.1).1 else (E p.1).2
  have hEinj : ∀ k l, E k = E l → k = l := fun k l h => by
    have : (o k : Fin (2 * m)) = o l := by rw [← hE1, ← hE1, h]
    exact o.injective (Subtype.ext this)
  have hg : Function.Injective g := by
    rintro ⟨k, r⟩ ⟨l, s⟩ h
    have hk := hM'.lt (hEM k)
    have hl := hM'.lt (hEM l)
    fin_cases r <;> fin_cases s <;> simp only [g] at h <;> simp at h
    · have := hEinj k l (hM'.eq_of_common (hEM k) (hEM l) (Or.inl rfl) (Or.inl h))
      subst this; rfl
    · have := hEinj k l (hM'.eq_of_common (hEM k) (hEM l) (Or.inl rfl) (Or.inr h))
      subst this; exact absurd h hk.ne
    · have := hEinj k l (hM'.eq_of_common (hEM k) (hEM l) (Or.inr rfl) (Or.inl h))
      subst this; exact absurd h hk.ne'
    · have := hEinj k l (hM'.eq_of_common (hEM k) (hEM l) (Or.inr rfl) (Or.inr h))
      subst this; rfl
  have hgb : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hg, by simp [mul_comm]⟩
  set σ : Equiv.Perm (Fin (2 * m)) :=
    (Equiv.ofBijective _ posn_bijective).symm.trans (Equiv.ofBijective g hgb)
  have hσ : ∀ k r, σ (posn k r) = g (k, r) := fun k r => by
    simp only [σ, Equiv.trans_apply]
    rw [show posn k r = (fun p : Fin m × Fin 2 => posn p.1 p.2) (k, r) from rfl,
      Equiv.ofBijective_symm_apply_apply]
    rfl
  have hlist : ∀ k : Fin m, (σ (posn k 0), σ (posn k 1)) ∈ M := fun k => by
    rw [hσ, hσ]; simpa [g] using hEM k
  refine ⟨σ, hlist, fun k l hkl => ?_, sign_listing_eq hM σ hlist⟩
  simp only [hσ, g, ↓reduceIte, hE1]
  exact o.strictMono hkl

end DetOrbit
