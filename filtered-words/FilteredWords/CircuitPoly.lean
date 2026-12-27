module

public import FilteredWords.CircuitMass

@[expose] public section

/-! # The mass identity of the circuit program

* `poly_eq`: the polynomial of a circuit gate `g` is the sum, over the valid program parses of the
  block `main g p`, of `monomial (leaf variables) (word weight)`. The parses of `main g p` are in
  bijection with the circuit parses of `g` (a sum chooses one of its two indexed alternatives, a
  product takes one parse of each input), so this is the usual parse expansion of a monotone
  circuit; sums of two identical inputs count twice, as in the polynomial.
* `Zacc_eq_mass`: the distinct-word accepted mass `Z` of the program equals `mass col`. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset
open scoped TensorProduct

namespace Circuit

variable {Var : Type*} {N : ℕ} {C : Circuit Var N}
variable {F : Type*} [Field F] {c : ℕ} {r : Fin c → ℕ} {col : (j : Fin c) → Var → Fin (r j) → F}

variable (col) in
/-- Sum over the pieces of `main g p`: the (at most two) alternatives `k`. -/
theorem sum_owner_inl {β : Type*} [AddCommMonoid β] (f : C.Pc → β) (g : Fin N) (p : Fin C.L) :
    ∑ π ∈ univ.filter (fun π : C.Pc => (C.prog col).owner π = .inl (g, p)), f π =
      ∑ k : Bool, (if h : C.good (.inl (g, k, p)) = true then f ⟨_, h⟩ else 0) := by
  rw [← Finset.sum_filter_of_ne (p := fun k => C.good (.inl (g, k, p)) = true)
    (fun k _ hk => by by_contra h; exact hk (by simp [h]))]
  refine Finset.sum_nbij (fun π => match π.1 with | .inl (_, k, _) => k | .inr _ => false)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨g', k', p'⟩ | ⟨g', k', p'⟩, hπ⟩ hm <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm <;>
      simp [ownerR] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simpa using hπ
  · rintro ⟨⟨g₁, k₁, p₁⟩ | ⟨g₁, k₁, p₁⟩, h₁⟩ hm₁ ⟨⟨g₂, k₂, p₂⟩ | ⟨g₂, k₂, p₂⟩, h₂⟩ hm₂ he <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm₁ hm₂ <;>
      simp [ownerR] at hm₁ hm₂
    obtain ⟨rfl, rfl⟩ := hm₁
    obtain ⟨rfl, rfl⟩ := hm₂
    simp only at he
    subst he
    rfl
  · intro k hk
    simp at hk
    refine ⟨⟨.inl (g, k, p), hk⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rfl
  · rintro ⟨⟨g', k', p'⟩ | ⟨g', k', p'⟩, hπ⟩ hm <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm <;>
      simp [ownerR] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [hπ]

variable (col) in
/-- The parses of a token gate: its single leaf. -/
theorem parses_tok (hC : C.WF) {g : Fin N} {k : Bool} {p : Fin C.L}
    (h : C.good (.inr (g, k, p)) = true) :
    (C.prog col).parses (C.prog_wf col hC) (.inr (g, k, p)) = {.leaf ⟨.inr (g, k, p), h⟩} := by
  ext t
  rw [Program.mem_parses, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hg⟩
    obtain ⟨_, rfl⟩ := tok_parse hv hg
    rfl
  · rintro rfl
    exact ⟨(rfl : C.arityR (.inr (g, k, p)) = 0), rfl⟩

theorem wordWeight_leaf_inl (g : Fin N) (k : Bool) (p : Fin C.L) :
    wordWeight C.wt (C.leafWordR (.inl (g, k, p))) = C.leafWt g := by
  unfold wordWeight leafWordR
  rw [Finset.prod_eq_single p]
  · simp [wt]
  · intro q _ hq; simp [hq]
  · simp

theorem wordWeight_tok (g : Fin N) (k : Bool) (p : Fin C.L) :
    wordWeight C.wt (C.leafWordR (.inr (g, k, p))) = 1 := by
  unfold wordWeight
  refine Finset.prod_eq_one fun q _ => ?_
  simp only [leafWordR]
  split_ifs <;> simp [wt]

variable (col) in
/-- **Parse expansion.** For a well-formed circuit and a fitting start `p`, the polynomial of gate
`g` is the sum over the program parses of `main g p` of their monomials with their word
weights. -/
theorem poly_eq [DecidableEq Var] (hC : C.WF) (g : Fin N) (p : Fin C.L)
    (hfit : p.val + C.len g ≤ C.L) :
    C.poly g = ∑ t ∈ (C.prog col).parses (C.prog_wf col hC) (.inl (g, p)),
      MvPolynomial.monomial (C.mono t) (wordWeight C.wt ((C.prog col).word t)) := by
  have hP := C.prog_wf col hC
  induction hn : g.val using Nat.strong_induction_on generalizing g p with
  | _ n ih =>
    subst hn
    ext m
    rw [MvPolynomial.coeff_sum, Program.sum_parses_decomp]
    rw [sum_owner_inl col _ g p, Fintype.sum_bool]
    rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · -- a variable leaf: one piece
      have hgt : ¬ C.good (.inl (g, true, p)) = true := by simp [good, isAdd, hg]
      have hgf : C.good (.inl (g, false, p)) = true := by
        rw [good_inl]; exact ⟨hfit, Or.inr rfl⟩
      simp only [hgt, hgf, Bool.false_eq_true, ↓reduceDIte, zero_add]
      have ha : C.arityR (.inl (g, false, p)) = 0 := by simp [arityR, hg]
      simp only [Program.pieceSum, prog_arity, ha, ite_true]
      have hw : wordWeight C.wt ((C.prog col).word (.leaf ⟨.inl (g, false, p), hgf⟩)) = a := by
        change wordWeight C.wt (C.leafWordR (Sum.inl (g, false, p))) = a
        rw [wordWeight_leaf_inl]; simp [leafWt, hg]
      have hm : C.mono (.leaf ⟨.inl (g, false, p), hgf⟩) = Finsupp.single x 1 := by
        simp [mono, vars, leafVars, hg, Multiset.toFinsupp_singleton]
      rw [hw, hm, poly_leaf hg, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    · -- a sum: two alternatives
      obtain ⟨hi, hj, -, -⟩ := hC.add g i j hg
      have hadd : C.isAdd g = true := by simp [isAdd, hg]
      have hgood : ∀ k, C.good (.inl (g, k, p)) = true := fun k => by
        rw [good_inl]; exact ⟨hfit, Or.inl hadd⟩
      simp only [hgood, ↓reduceDIte]
      rw [poly_add hg hi hj, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have key : ∀ k : Bool, (C.poly (C.child g k)).coeff m =
          (C.prog col).pieceSum hP (fun t => (MvPolynomial.monomial
            (C.mono t) (wordWeight C.wt ((C.prog col).word t))).coeff m) ⟨_, hgood k⟩ := by
        intro k
        have hl := len_child_le hg hi hj k
        have hp1 : p.val + 1 < C.L := by have := len_pos (C := C) (C.child g k); omega
        have hfit' : (C.sh p 1).val + C.len (C.child g k) ≤ C.L := by rw [sh_val hp1]; omega
        have hlt : (C.child g k).val < g.val := child_lt hg hi hj k
        have htok : C.good (.inr (g, k, p)) = true := by rw [good_inr]; exact ⟨hfit, hadd⟩
        have h2 : C.arityR (.inl (g, k, p)) = 2 := by simp [arityR, hg]
        rw [ih _ hlt _ _ hfit' rfl, MvPolynomial.coeff_sum]
        simp only [Program.pieceSum, prog_arity, h2, prog_child1, prog_child2]
        simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one]
        simp only [child1R, child2R, hg]
        rw [parses_tok col hC htok, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hv := (Program.mem_parses _ hP).1 ht
        have hval : (C.prog col).Valid (.bin ⟨.inl (g, k, p), hgood k⟩
            (.leaf ⟨.inr (g, k, p), htok⟩) t) :=
          ⟨h2, by simp [Program.gate, Tree.top, child1R, hg, ownerR],
            by rw [hv.2]; simp [child2R, hg], (rfl : C.arityR (.inr (g, k, p)) = 0), hv.1⟩
        have htw : wordWeight C.wt ((C.prog col).word (.leaf ⟨.inr (g, k, p), htok⟩)) = 1 :=
          wordWeight_tok g k p
        have hmt : C.mono (.leaf ⟨.inr (g, k, p), htok⟩) = 0 := by simp [mono, vars, leafVars]
        rw [Program.wordWeight_bin hP _ hval, mono_bin, htw, one_mul, hmt, zero_add]
      rw [← key false, ← key true, child_of_add hg, child_of_add hg]
      simp [add_comm]
    · -- a product: one piece
      obtain ⟨hi, hj, -⟩ := hC.mul g i j hg
      have hl := len_mul hg hi hj
      have hgt : ¬ C.good (.inl (g, true, p)) = true := by simp [good, isAdd, hg]
      have hgf : C.good (.inl (g, false, p)) = true := by
        rw [good_inl]; exact ⟨hfit, Or.inr rfl⟩
      simp only [hgt, hgf, Bool.false_eq_true, ↓reduceDIte, zero_add]
      have hp1 : p.val + C.len i < C.L := by have := len_pos (C := C) j; omega
      have hfi : p.val + C.len i ≤ C.L := by omega
      have hfj : (C.sh p (C.len i)).val + C.len j ≤ C.L := by rw [sh_val hp1]; omega
      have h2 : C.arityR (.inl (g, false, p)) = 2 := by simp [arityR, hg]
      rw [poly_mul hg hi hj, ih _ hi _ _ hfi rfl, ih _ hj _ _ hfj rfl, Finset.sum_mul_sum,
        MvPolynomial.coeff_sum]
      simp only [Program.pieceSum, prog_arity, h2, prog_child1, prog_child2]
      simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one]
      simp only [child1R, child2R, hg]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      have hv1 := (Program.mem_parses _ hP).1 ht₁
      have hv2 := (Program.mem_parses _ hP).1 ht₂
      have hval : (C.prog col).Valid (.bin ⟨.inl (g, false, p), hgf⟩ t₁ t₂) :=
        ⟨h2, by rw [hv1.2]; simp [child1R, hg], by rw [hv2.2]; simp [child2R, hg], hv1.1, hv2.1⟩
      rw [MvPolynomial.monomial_mul_monomial, Program.wordWeight_bin hP _ hval, mono_bin]

/-- The degree of the monomial of a list is its length. -/
theorem degree_toFinsupp [DecidableEq Var] (l : List Var) :
    (Multiset.toFinsupp (l : Multiset Var)).degree = l.length := by
  rw [Finsupp.degree_apply, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  rw [Multiset.toFinset_sum_count_eq, Multiset.coe_card]

variable (col) in
/-- **The mass identity.** The total weight of the distinct accepted words of the circuit program
equals the coefficient mass of the monomials of degree `h` independent in all `c` matroids. -/
theorem Zacc_eq_mass [DecidableEq Var] (hC : C.WF) :
    (C.prog col).Zacc (C.prog_wf col hC) C.wt C.root LinearMap.id = C.mass col := by
  classical
  have hP := C.prog_wf col hC
  have hinj : ∀ t ∈ (C.prog col).parses hP C.root, ∀ t' ∈ (C.prog col).parses hP C.root,
      (C.prog col).word t = (C.prog col).word t' → t = t' := fun t ht t' ht' hw => by
    rw [Program.mem_parses] at ht ht'
    exact word_inj col hC t ht.1 t' ht'.1 (ht.2.trans ht'.2.symm) hw
  rw [Program.Zacc_eq_sum_of_inj hP _ _ _ hinj]
  -- acceptance of a root parse
  have hcond : ∀ t ∈ (C.prog col).parses hP C.root,
      ((C.prog col).vec t ≠ 0 ↔ (C.mono t).degree = C.h ∧ ∀ j, IndepMono F (col j) (C.mono t)) := by
    intro t ht
    rw [Program.mem_parses] at ht
    have hlen : (C.vars t).length = C.h := by
      rw [length_vars col hC t ht.1, ht.2]; rfl
    rw [vec_eq, vecOf_ne_zero_iff _ hlen.le, mono, degree_toFinsupp]
    exact ⟨fun H => ⟨hlen, fun j => (listIndep_iff _ _).1 (H j)⟩,
      fun H j => (listIndep_iff _ _).2 (H.2 j)⟩
  -- coefficients of the output polynomial
  have hcoeff : ∀ m, (C.poly C.out).coeff m = ∑ t ∈ (C.prog col).parses hP C.root,
      (if C.mono t = m then wordWeight C.wt ((C.prog col).word t) else 0) := by
    intro m
    rw [poly_eq col hC C.out ⟨0, C.L_pos⟩ (by simp [L]), MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.coeff_monomial]
  set T := (C.prog col).parses hP C.root
  set S := (C.poly C.out).support ∪ T.image C.mono
  symm
  unfold mass
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := T.image C.mono)) (by
    intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm]
    simp)]
  simp_rw [hcoeff]
  have hpush : ∀ m, (if m.degree = C.h ∧ ∀ j, IndepMono F (col j) m then
      ∑ t ∈ T, (if C.mono t = m then wordWeight C.wt ((C.prog col).word t) else 0) else 0) =
      ∑ t ∈ T, (if m.degree = C.h ∧ ∀ j, IndepMono F (col j) m then
        (if C.mono t = m then wordWeight C.wt ((C.prog col).word t) else 0) else 0) := by
    intro m
    split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single (C.mono t)]
  · have := hcond t ht
    by_cases hv : (C.prog col).vec t = 0
    · have hn : ¬ ((C.mono t).degree = C.h ∧ ∀ j, IndepMono F (col j) (C.mono t)) :=
        fun h => (this.2 h) hv
      simp [hn, hv]
    · have hy := this.1 hv
      simp [hy, hv]
  · intro m _ hm
    have : C.mono t ≠ m := fun h => hm h.symm
    simp [this]
  · intro hm
    exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) hm

end Circuit

end FilteredWords
