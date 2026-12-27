module

public import FilteredWords.CircuitProgram

@[expose] public section

/-! # Parses of the circuit program: unique words, vectors, and the mass identity

* `word_inj`: two valid parses of the same program gate with the same word are equal (the token
  at the start of a sum block identifies the alternative, child blocks are recovered by
  restriction). Hence `parseInv` (the root bit trivially depends only on the word) and
  `Zacc = ∑ over accepted parses`.
* `vec_eq`, `vecOf_ne_zero_iff`, `listIndep_iff`: the vector of a parse is the tensor of the
  exterior products of its compressed leaf columns; it is nonzero iff the leaf variables are
  independent in every matroid (compression to `h` rows does not change this, `Compress.lean`).
* `poly_eq`: the circuit polynomial at a gate is the sum over the program parses of the gate block
  of `monomial (leaf variables) (word weight)` (parses ↔ circuit parses).
* `Zacc_eq_mass`: the distinct-word mass of the program is the target `mass`. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset
open scoped TensorProduct

/-! ### A general lemma on word weights -/

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {P : Program F V Pos Sym G Pc} [Fintype Pos] [DecidableEq Pos] [DecidableEq G]

/-- The weight of the word of a valid binary tree is the product of the children's weights. -/
theorem wordWeight_bin (hP : P.WF) (wt : Pos → Sym → ℝ) {π : Pc} {t₁ t₂ : Tree Pc}
    (ht : P.Valid (.bin π t₁ t₂)) :
    wordWeight wt (P.word (.bin π t₁ t₂)) = wordWeight wt (P.word t₁) * wordWeight wt (P.word t₂) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  unfold wordWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [Program.word]
  by_cases hq : q ∈ P.scope (P.child1 π)
  · have : P.word t₂ q = none := word_eq_none_of_not_mem hP h5
      (by rw [h3]; exact disjoint_left.1 (hP.bin_disj π h1) hq)
    rw [this]; cases P.word t₁ q <;> simp
  · have : P.word t₁ q = none := word_eq_none_of_not_mem hP h4 (by rw [h2]; exact hq)
    rw [this]; simp

variable [Fintype Pc] [DecidableEq (Pos → Option Sym)]

open Classical in
/-- If words are injective on the root parses, the distinct accepted mass is the sum over accepted
parses. -/
theorem Zacc_eq_sum_of_inj {W : Type*} [AddCommGroup W] [Module F W] (hP : P.WF)
    (wt : Pos → Sym → ℝ) (r : G) (ℓ : V →ₗ[F] W)
    (hinj : ∀ t ∈ P.parses hP r, ∀ t' ∈ P.parses hP r, P.word t = P.word t' → t = t') :
    P.Zacc hP wt r ℓ = ∑ t ∈ P.parses hP r,
      (if ℓ (P.vec t) = 0 then 0 else wordWeight wt (P.word t)) := by
  classical
  unfold Program.Zacc Program.acc Program.lang
  rw [Finset.sum_filter, Finset.sum_image (fun t ht t' ht' h => hinj t ht t' ht' h)]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases hv : ℓ (P.vec t) = 0
  · have hne : ¬ ∃ t' ∈ P.parses hP r, P.word t' = P.word t ∧ ℓ (P.vec t') ≠ 0 := by
      rintro ⟨t', ht', hw, hv'⟩
      exact hv' (by rw [hinj t' ht' t ht hw]; exact hv)
    simp [hne, hv]
  · have hex : ∃ t' ∈ P.parses hP r, P.word t' = P.word t ∧ ℓ (P.vec t') ≠ 0 := ⟨t, ht, rfl, hv⟩
    simp [hex, hv]

end Program

namespace Circuit

variable {Var : Type*} {N : ℕ} {C : Circuit Var N}
variable {F : Type*} [Field F] {c : ℕ} {r : Fin c → ℕ} {col : (j : Fin c) → Var → Fin (r j) → F}

/-! ### Unfolding the program -/

@[simp] theorem prog_owner (π : C.Pc) : (C.prog col).owner π = C.ownerR π.1 := rfl
@[simp] theorem prog_arity (π : C.Pc) : (C.prog col).arity π = C.arityR π.1 := rfl
@[simp] theorem prog_child1 (π : C.Pc) : (C.prog col).child1 π = C.child1R π.1 := rfl
@[simp] theorem prog_child2 (π : C.Pc) : (C.prog col).child2 π = C.child2R π.1 := rfl
@[simp] theorem prog_leafWord (π : C.Pc) : (C.prog col).leafWord π = C.leafWordR π.1 := rfl
@[simp] theorem prog_scope (G : CG N C.L) : (C.prog col).scope G = C.scopeG G := rfl

variable (C) in
/-- The variables of the leaves of a tree, left to right. -/
def vars : Tree C.Pc → List Var
  | .leaf π => C.leafVars π.1
  | .un _ t => vars t
  | .bin _ t₁ t₂ => vars t₁ ++ vars t₂

variable (C) in
/-- The monomial of a tree. -/
noncomputable def mono [DecidableEq Var] (t : Tree C.Pc) : Var →₀ ℕ :=
  Multiset.toFinsupp (C.vars t : Multiset Var)

theorem mono_bin [DecidableEq Var] (π : C.Pc) (t₁ t₂ : Tree C.Pc) :
    C.mono (.bin π t₁ t₂) = C.mono t₁ + C.mono t₂ := by
  simp [mono, vars, ← Multiset.coe_add, Multiset.toFinsupp_add]

/-! ### Vectors -/

theorem vec_eq (t : Tree C.Pc) : (C.prog col).vec t = C.vecOf col (C.vars t) := by
  induction t with
  | leaf π => rfl
  | un π t ih =>
    change LinearMap.id ((C.prog col).vec t) = _
    rw [LinearMap.id_apply, ih]; rfl
  | bin π t₁ t₂ ih₁ ih₂ =>
    change PiTensorProduct.mul ((C.prog col).vec t₁) ((C.prog col).vec t₂) = _
    rw [ih₁, ih₂]
    simp only [vecOf, PiTensorProduct.mul_tprod_tprod, vars, List.map_append, List.prod_append]
    rfl

theorem vecOf_ne_zero_iff (l : List Var) (hl : l.length ≤ C.h) :
    C.vecOf col l ≠ 0 ↔ ∀ j, LinearIndependent F (fun i : Fin l.length => col j (l.get i)) := by
  rw [vecOf, tprod_ne_zero_iff]
  refine forall_congr' fun j => ?_
  have e : (l.map (fun x => ExteriorAlgebra.ι (RatFunc F) (compressCol C.h (col j) x))).prod =
      ExteriorAlgebra.ιMulti (RatFunc F) l.length
        (fun i => compressMap (r j) C.h (col j (l.get i))) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  rw [e, ιMulti_ne_zero_iff]
  exact ⟨fun h => linearIndependent_of_compress h,
    fun h => compress_linearIndependent_of (by simpa using hl) h⟩

/-- Independence of a list of variables (as a family) is independence of its monomial. -/
theorem listIndep_iff [DecidableEq Var] {M : Type*} [AddCommGroup M] [Module F M] (v : Var → M)
    (l : List Var) :
    LinearIndependent F (fun i : Fin l.length => v (l.get i)) ↔
      IndepMono F v (Multiset.toFinsupp (l : Multiset Var)) := by
  have key : l.Nodup → (LinearIndependent F (fun i : Fin l.length => v (l.get i)) ↔
      LinearIndependent F (fun x : (Multiset.toFinsupp (l : Multiset Var)).support => v x)) := by
    intro hnd
    let e : Fin l.length ≃ (Multiset.toFinsupp (l : Multiset Var)).support :=
      (List.Nodup.getEquiv l hnd).trans
        (Equiv.subtypeEquivRight (fun x => by simp [Multiset.toFinsupp_support]))
    exact linearIndependent_equiv (R := F) e
      (f := fun x : (Multiset.toFinsupp (l : Multiset Var)).support => v x)
  constructor
  · intro hli
    have hnd : l.Nodup :=
      List.nodup_iff_injective_get.2 (fun a b hab => hli.injective (congrArg v hab))
    refine ⟨fun x => ?_, (key hnd).1 hli⟩
    rw [Multiset.toFinsupp_apply, Multiset.coe_count]
    exact List.nodup_iff_count_le_one.1 hnd x
  · rintro ⟨hc, hli⟩
    have hnd : l.Nodup := List.nodup_iff_count_le_one.2 (fun x => by
      have := hc x
      rwa [Multiset.toFinsupp_apply, Multiset.coe_count] at this)
    exact (key hnd).2 hli

/-! ### Shape of valid parses -/

variable (C) in
/-- Degree carried by a program gate. -/
def gdeg : CG N C.L → ℕ
  | .inl (g, _) => C.deg g
  | .inr _ => 0

variable (C) in
/-- Block length of a program gate. -/
def glen : CG N C.L → ℕ
  | .inl (g, _) => C.len g
  | .inr _ => 1

theorem arityR_eq_of_owner {π π' : RawPc N C.L} (h : C.ownerR π = C.ownerR π') :
    C.arityR π = C.arityR π' := by
  rcases π with ⟨g, k, p⟩ | ⟨g, k, p⟩ <;> rcases π' with ⟨g', k', p'⟩ | ⟨g', k', p'⟩ <;>
    simp only [ownerR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Pieces of the same gate with arity zero coincide. -/
theorem piece_eq_of_arity_zero {π π' : C.Pc} (h : C.ownerR π.1 = C.ownerR π'.1)
    (h0 : C.arityR π.1 = 0) : π = π' := by
  rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩ <;> rcases π' with ⟨⟨g', k', p'⟩ | ⟨g', k', p'⟩, hπ'⟩ <;>
    simp only [ownerR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    have hna : C.isAdd g = false := by
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [isAdd, hg]
      · simp [arityR, hg] at h0
      · simp [arityR, hg] at h0
    rw [good_inl] at hπ hπ'
    have hk : k = false := hπ.2.resolve_left (by simp [hna])
    have hk' : k' = false := hπ'.2.resolve_left (by simp [hna])
    subst hk hk'; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem not_valid_un (π : C.Pc) (t : Tree C.Pc) : ¬ (C.prog col).Valid (.un π t) := by
  rintro ⟨h1, -⟩
  exact C.arityR_ne_one π.1 h1

/-- A valid tree at a token gate is its unique leaf. -/
theorem tok_parse {t : Tree C.Pc} (ht : (C.prog col).Valid t) {g : Fin N} {k : Bool}
    {p : Fin C.L} (hg : (C.prog col).gate t = .inr (g, k, p)) :
    ∃ hπ, t = .leaf ⟨.inr (g, k, p), hπ⟩ := by
  cases t with
  | leaf π =>
    have h : C.ownerR π.1 = .inr (g, k, p) := hg
    rw [ownerR_eq_inr] at h
    obtain ⟨π, hπ⟩ := π
    simp only at h; subst h
    exact ⟨hπ, rfl⟩
  | un π t => exact absurd ht (not_valid_un π t)
  | bin π t₁ t₂ =>
    have h : C.ownerR π.1 = .inr (g, k, p) := hg
    rw [ownerR_eq_inr] at h
    have h2 : C.arityR π.1 = 2 := ht.1
    rw [h] at h2
    simp [arityR] at h2

variable (col) in
theorem length_vars (hC : C.WF) (t : Tree C.Pc) (ht : (C.prog col).Valid t) :
    (C.vars t).length = C.gdeg ((C.prog col).gate t) := by
  induction t with
  | leaf π =>
    have h0 : C.arityR π.1 = 0 := ht
    change (C.leafVars π.1).length = C.gdeg (C.ownerR π.1)
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [leafVars, hg, ownerR, gdeg, (hC.leaf g x a hg).2]
      · simp [arityR, hg] at h0
      · simp [arityR, hg] at h0
    · simp [leafVars, ownerR, gdeg]
  | un π t ih => exact absurd ht (not_valid_un π t)
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    have e1 := ih₁ h4
    have e2 := ih₂ h5
    rw [h2] at e1; rw [h3] at e2
    simp only [vars, List.length_append, e1, e2]
    change C.gdeg (C.child1R π.1) + C.gdeg (C.child2R π.1) = C.gdeg (C.ownerR π.1)
    change C.arityR π.1 = 2 at h1
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h1
      · obtain ⟨-, -, hdi, hdj⟩ := hC.add g i j hg
        simp only [child1R, child2R, ownerR, hg, gdeg, child_of_add hg]
        cases k <;> simp [hdi, hdj]
      · obtain ⟨-, -, hd⟩ := hC.mul g i j hg
        simp only [child1R, child2R, ownerR, hg, gdeg, hd]
    · simp [arityR] at h1

variable (col) in
/-- Parse size bound: a valid tree has at most `2 · len - 1` nodes. -/
theorem size_le (hC : C.WF) (t : Tree C.Pc) (ht : (C.prog col).Valid t) :
    t.size + 1 ≤ 2 * C.glen ((C.prog col).gate t) := by
  induction t with
  | leaf π =>
    have h0 : C.arityR π.1 = 0 := ht
    change 1 + 1 ≤ 2 * C.glen (C.ownerR π.1)
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [ownerR, glen, len_leaf hg]
      · simp [arityR, hg] at h0
      · simp [arityR, hg] at h0
    · simp [ownerR, glen]
  | un π t ih => exact absurd ht (not_valid_un π t)
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    have e1 := ih₁ h4
    have e2 := ih₂ h5
    rw [h2] at e1; rw [h3] at e2
    simp only [Tree.size]
    change t₁.size + t₂.size + 1 + 1 ≤ 2 * C.glen (C.ownerR π.1)
    change C.arityR π.1 = 2 at h1
    change t₁.size + 1 ≤ 2 * C.glen (C.child1R π.1) at e1
    change t₂.size + 1 ≤ 2 * C.glen (C.child2R π.1) at e2
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h1
      · obtain ⟨hi, hj, -, -⟩ := hC.add g i j hg
        have hl := len_child_le hg hi hj k
        simp only [child1R, child2R, ownerR, hg, glen] at e1 e2 ⊢
        omega
      · obtain ⟨hi, hj, -⟩ := hC.mul g i j hg
        have hl := len_mul hg hi hj
        simp only [child1R, child2R, ownerR, hg, glen] at e1 e2 ⊢
        omega
    · simp [arityR] at h1

/-- The word of a valid binary tree of a sum piece has the alternative's token at the start. -/
theorem word_add_start {g i j : Fin N} (hg : C.gate g = .add i j) {k : Bool} {p : Fin C.L}
    {hπ : C.good (.inl (g, k, p)) = true} {t₁ t₂ : Tree C.Pc}
    (ht : (C.prog col).Valid (.bin ⟨.inl (g, k, p), hπ⟩ t₁ t₂)) :
    (C.prog col).word (.bin ⟨.inl (g, k, p), hπ⟩ t₁ t₂) p = some (.tk k) := by
  obtain ⟨-, h2, -, h4, -⟩ := ht
  have h2' : (C.prog col).gate t₁ = .inr (g, k, p) := by
    rw [h2]; simp [child1R, hg]
  obtain ⟨hπ₁, rfl⟩ := tok_parse h4 h2'
  simp [Program.word, leafWordR]

variable (col) in
/-- **Words identify parses.** Two valid trees of the same gate with the same word are equal. -/
theorem word_inj (hC : C.WF) (t : Tree C.Pc) (ht : (C.prog col).Valid t) (t' : Tree C.Pc)
    (ht' : (C.prog col).Valid t') (hg : (C.prog col).gate t = (C.prog col).gate t')
    (hw : (C.prog col).word t = (C.prog col).word t') : t = t' := by
  have hP := C.prog_wf col hC
  induction t generalizing t' with
  | leaf π =>
    have h0 : C.arityR π.1 = 0 := ht
    cases t' with
    | leaf π' => rw [piece_eq_of_arity_zero (show C.ownerR π.1 = C.ownerR π'.1 from hg) h0]
    | un π' t' => exact absurd ht' (not_valid_un π' t')
    | bin π' t₁' t₂' =>
      have h2 : C.arityR π'.1 = 2 := ht'.1
      rw [← arityR_eq_of_owner (show C.ownerR π.1 = C.ownerR π'.1 from hg), h0] at h2
      exact absurd h2 (by omega)
  | un π t ih => exact absurd ht (not_valid_un π t)
  | bin π t₁ t₂ ih₁ ih₂ =>
    cases t' with
    | leaf π' =>
      have h0 : C.arityR π'.1 = 0 := ht'
      have h2 : C.arityR π.1 = 2 := ht.1
      rw [arityR_eq_of_owner (show C.ownerR π.1 = C.ownerR π'.1 from hg), h0] at h2
      exact absurd h2 (by omega)
    | un π' t' => exact absurd ht' (not_valid_un π' t')
    | bin π' t₁' t₂' =>
      -- first the pieces agree
      have hππ : π = π' := by
        have h2 : C.arityR π.1 = 2 := ht.1
        have hg' : C.ownerR π.1 = C.ownerR π'.1 := hg
        rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
        · rcases π' with ⟨⟨g', k', p'⟩ | ⟨g', k', p'⟩, hπ'⟩
          · simp only [ownerR, Sum.inl.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl⟩ := hg'
            rcases hgg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
            · simp [arityR, hgg] at h2
            · have e1 := word_add_start hgg ht
              have e2 := word_add_start hgg ht'
              rw [hw, e2] at e1
              simp only [Option.some.injEq, CSym.tk.injEq] at e1
              subst e1; rfl
            · have hna : C.isAdd g = false := by simp [isAdd, hgg]
              rw [good_inl] at hπ hπ'
              have hk : k = false := hπ.2.resolve_left (by simp [hna])
              have hk' : k' = false := hπ'.2.resolve_left (by simp [hna])
              subst hk hk'; rfl
          · simp [ownerR] at hg'
        · simp [arityR] at h2
      subst hππ
      have w := Program.word_bin_eq hP ht rfl
      have w' := Program.word_bin_eq hP ht' rfl
      obtain ⟨-, h2, h3, h4, h5⟩ := ht
      obtain ⟨-, h2', h3', h4', h5'⟩ := ht'
      rw [hw] at w
      have e1 : t₁ = t₁' := ih₁ h4 t₁' h4' (by rw [h2, h2']) (w.1.trans w'.1.symm)
      have e2 : t₂ = t₂' := ih₂ h5 t₂' h5' (by rw [h3, h3']) (w.2.trans w'.2.symm)
      rw [e1, e2]

variable (col) in
/-- **The root test depends only on the root word** (the promise of §1): trivially, since words
identify parses. -/
theorem parseInv (hC : C.WF) :
    (C.prog col).ParseInv (C.prog_wf col hC) C.root LinearMap.id := by
  intro t ht t' ht' hw
  rw [Program.mem_parses] at ht ht'
  rw [word_inj col hC t ht.1 t' ht'.1 (ht.2.trans ht'.2.symm) hw]

end Circuit

end FilteredWords
