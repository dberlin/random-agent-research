import Mathlib
import Switching.Trees

/-!
# AND/OR circuits over letter predicates and rounds of restriction

* `AOCircuit n α`: a levelled circuit of unbounded fan-in AND and OR gates whose inputs are
  arbitrary predicates of single letters of a word `Fin n → α`.
* `round_step`: one round of restriction (Lemma 11 and a union bound over the gates).
* `rounds`: the `D` rounds of the proof of Theorem 12.
-/

namespace DepthThree
namespace Switching

open Classical

/-- A circuit of AND and OR gates of unbounded fan-in.  Gate `i` reads the gates `kids i` and
the letter predicates `leaves i` (a pair `(p, P)` is the predicate `P (w p)`).  The circuit is a
directed acyclic graph: `level` strictly decreases from a gate to the gates it reads. -/
structure AOCircuit (n : ℕ) (α : Type) where
  /-- number of gates -/
  S : ℕ
  /-- `true` for AND, `false` for OR -/
  isAnd : Fin S → Bool
  /-- the gates read by a gate -/
  kids : Fin S → List (Fin S)
  /-- the letter predicates read by a gate -/
  leaves : Fin S → List (Fin n × (α → Bool))
  /-- the level of a gate -/
  level : Fin S → ℕ
  level_lt : ∀ i, ∀ j ∈ kids i, level j < level i

namespace AOCircuit

variable {n : ℕ} {α : Type} (C : AOCircuit n α)

/-- The value of gate `i` on the word `w`, given the values `v` of all gates. -/
def gateVal (w : Fin n → α) (v : Fin C.S → Bool) (i : Fin C.S) : Bool :=
  if C.isAnd i then (C.kids i).all v && (C.leaves i).all (fun x => x.2 (w x.1))
  else (C.kids i).any v || (C.leaves i).any (fun x => x.2 (w x.1))

/-- Evaluate all gates `r` times. -/
def valN (w : Fin n → α) : ℕ → Fin C.S → Bool
  | 0 => fun _ => false
  | r + 1 => fun i => C.gateVal w (valN w r) i

/-- The value of gate `i` on the word `w`. -/
def val (w : Fin n → α) (i : Fin C.S) : Bool := C.valN w (C.level i + 1) i

theorem all_any_congr {γ : Type} (l : List γ) (v v' : γ → Bool) (h : ∀ j ∈ l, v j = v' j) :
    l.all v = l.all v' ∧ l.any v = l.any v' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [List.all_cons, List.any_cons, h a List.mem_cons_self, this.1, this.2]

theorem gateVal_congr (w : Fin n → α) (v v' : Fin C.S → Bool) (i : Fin C.S)
    (h : ∀ j ∈ C.kids i, v j = v' j) : C.gateVal w v i = C.gateVal w v' i := by
  unfold gateVal
  rw [(all_any_congr _ v v' h).1, (all_any_congr _ v v' h).2]

theorem valN_stable (w : Fin n → α) :
    ∀ (l : ℕ) (i : Fin C.S), C.level i = l → ∀ r, l < r → C.valN w r i = C.valN w (l + 1) i := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro i hi r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    show C.gateVal w (C.valN w r') i = C.gateVal w (C.valN w l) i
    apply gateVal_congr
    intro j hj
    have hl := C.level_lt i j hj
    rw [ih (C.level j) (by omega) j rfl r' (by omega),
      ih (C.level j) (by omega) j rfl l (by omega)]

/-- The gate equation: the definition of `val` is the usual semantics of the circuit. -/
theorem val_eq (w : Fin n → α) (i : Fin C.S) : C.val w i = C.gateVal w (C.val w) i := by
  show C.gateVal w (C.valN w (C.level i)) i = C.gateVal w (C.val w) i
  apply gateVal_congr
  intro j hj
  exact C.valN_stable w _ j rfl _ (C.level_lt i j hj)

theorem gateVal_xor (w : Fin n → α) (v : Fin C.S → Bool) (i : Fin C.S) :
    xor (C.isAnd i) (C.gateVal w v i)
      = ((C.kids i).any (fun j => xor (C.isAnd i) (v j)) ||
          (C.leaves i).any (fun x => xor (C.isAnd i) (x.2 (w x.1)))) := by
  unfold gateVal
  cases C.isAnd i
  · simp
  · rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]

end AOCircuit

variable {α : Type}

instance {ι : Type} : Inhabited (LTree ι α) := ⟨LTree.leaf false⟩

/-! ### DNFs -/

theorem holds_append {ι : Type} (F₁ F₂ : DNF ι α) (v : ι → α) :
    DNF.holds (F₁ ++ F₂) v ↔ DNF.holds F₁ v ∨ DNF.holds F₂ v := by
  simp only [DNF.holds, List.mem_append]
  constructor
  · rintro ⟨t, ht | ht, h⟩
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, Or.inl ht, h⟩
    · exact ⟨t, Or.inr ht, h⟩

theorem holds_flatMap {ι γ : Type} (l : List γ) (f : γ → DNF ι α) (v : ι → α) :
    DNF.holds (l.flatMap f) v ↔ ∃ j ∈ l, DNF.holds (f j) v := by
  simp only [DNF.holds, List.mem_flatMap]
  constructor
  · rintro ⟨t, ⟨j, hj, ht⟩, h⟩
    exact ⟨j, hj, t, ht, h⟩
  · rintro ⟨j, hj, t, ht, h⟩
    exact ⟨t, ⟨j, hj, ht⟩, h⟩

/-- The DNF of `b xor` a letter predicate after a substitution. -/
noncomputable def leafDNF [Fintype α] {n L : ℕ} (b : Bool) (σ : Fin n → α ⊕ Fin L)
    (x : Fin n × (α → Bool)) : DNF (Fin L) α :=
  match σ x.1 with
  | Sum.inl a => if xor b (x.2 a) = true then [[]] else []
  | Sum.inr q => ((Finset.univ.filter (fun a => xor b (x.2 a) = true)).toList).map
      (fun a => [(q, a)])

theorem leafDNF_holds [Fintype α] {n L : ℕ} (b : Bool) (σ : Fin n → α ⊕ Fin L)
    (x : Fin n × (α → Bool)) (w : Fin L → α) :
    DNF.holds (leafDNF b σ x) w ↔ xor b (x.2 (subst σ w x.1)) = true := by
  unfold leafDNF subst
  cases h : σ x.1 with
  | inl a =>
    by_cases hb : xor b (x.2 a) = true
    · simp [DNF.holds, Term.holds, hb]
    · simp [DNF.holds, hb]
  | inr q =>
    simp only [DNF.holds, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Sum.elim_inr]
    constructor
    · rintro ⟨t, ⟨a, ha, rfl⟩, hh⟩
      have : w q = a := hh (q, a) (by simp)
      rw [this]; exact ha
    · intro hh
      exact ⟨[(q, w q)], ⟨w q, hh, rfl⟩, by simp [Term.holds]⟩

theorem leafDNF_spec [Fintype α] {n L : ℕ} (b : Bool) (σ : Fin n → α ⊕ Fin L)
    (x : Fin n × (α → Bool)) :
    ∀ t ∈ leafDNF b σ x, (t.map Prod.fst).Nodup ∧ t.length ≤ 1 := by
  intro t ht
  unfold leafDNF at ht
  cases h : σ x.1 with
  | inl a =>
    rw [h] at ht
    by_cases hb : xor b (x.2 a) = true
    · simp only [hb, ↓reduceIte, List.mem_singleton] at ht
      subst ht; simp
    · simp [hb] at ht
  | inr q =>
    rw [h] at ht
    simp only [List.mem_map] at ht
    obtain ⟨a, -, rfl⟩ := ht
    simp

/-! ### One round -/

/-- Union bound over the gates. -/
theorem exists_good_restriction {ι : Type} [Fintype ι] [Fintype α] [Nonempty α] {S : ℕ}
    (F : Fin S → DNF ι α) (u A k s : ℕ)
    (hF : ∀ g, ∀ t ∈ F g, (t.map Prod.fst).Nodup ∧ t.length ≤ u) (hA : 2 ≤ A)
    (hk : k * (8 * Fintype.card α ^ 2 * u * A) ≤ Fintype.card ι) (hkL : k ≤ Fintype.card ι)
    (hs : 1 ≤ s) (hS : S < A ^ s) :
    ∃ τ : ι → Option α, liveCount τ = k ∧ ∀ g, (CT (F g) τ).depth < s := by
  by_contra hcon
  have hcov : Restr ι α k ⊆ Finset.univ.biUnion
      (fun g : Fin S => (Restr ι α k).filter (fun ρ => s ≤ (CT (F g) ρ).depth)) := by
    intro τ hτ
    by_contra hnot
    apply hcon
    refine ⟨τ, mem_Restr.1 hτ, fun g => ?_⟩
    by_contra hge
    exact hnot (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g,
      Finset.mem_filter.2 ⟨hτ, by omega⟩⟩)
  have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : (∑ g : Fin S, ((Restr ι α k).filter (fun ρ => s ≤ (CT (F g) ρ).depth)).card) * A ^ s
      ≤ S * (Restr ι α k).card := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _g : Fin S, (Restr ι α k).card :=
          Finset.sum_le_sum (fun g _ => switching_lemma (F g) u A k s (hF g) hA hk hs)
      _ = S * (Restr ι α k).card := by simp
  have hpos : 0 < (Restr ι α k).card := by
    rw [card_Restr]
    exact Nat.mul_pos (Nat.choose_pos hkL) (pow_pos Fintype.card_pos _)
  have h3 : (Restr ι α k).card * A ^ s ≤ S * (Restr ι α k).card :=
    (Nat.mul_le_mul_right _ h1).trans h2
  have h4 : (Restr ι α k).card * A ^ s ≤ (Restr ι α k).card * S := by rw [mul_comm _ S]; exact h3
  have := Nat.le_of_mul_le_mul_left h4 hpos
  omega

/-- The substitution is a restriction followed by an order-preserving renaming of the live
positions. -/
def IsSub {n L : ℕ} (σ : Fin n → α ⊕ Fin L) : Prop :=
  ∃ pos : Fin L → Fin n, StrictMono pos ∧ ∀ p i, σ p = Sum.inr i ↔ p = pos i

/-- Composition of substitutions. -/
def comp {n L k : ℕ} (σ : Fin n → α ⊕ Fin L) (σ₁ : Fin L → α ⊕ Fin k) : Fin n → α ⊕ Fin k :=
  fun p => Sum.elim Sum.inl σ₁ (σ p)

theorem subst_comp {n L k : ℕ} (σ : Fin n → α ⊕ Fin L) (σ₁ : Fin L → α ⊕ Fin k)
    (w : Fin k → α) : subst (comp σ σ₁) w = subst σ (subst σ₁ w) := by
  funext p
  unfold subst comp
  cases σ p <;> simp

theorem IsSub.comp {n L k : ℕ} {σ : Fin n → α ⊕ Fin L} {σ₁ : Fin L → α ⊕ Fin k}
    (h : IsSub σ) (h₁ : IsSub σ₁) : IsSub (comp σ σ₁) := by
  obtain ⟨pos, hm, hpos⟩ := h
  obtain ⟨pos₁, hm₁, hpos₁⟩ := h₁
  refine ⟨pos ∘ pos₁, hm.comp hm₁, fun p i => ?_⟩
  unfold Switching.comp
  cases hp : σ p with
  | inl a =>
    simp only [Sum.elim_inl, reduceCtorEq, false_iff, Function.comp]
    intro hpp
    have := (hpos p (pos₁ i)).2 hpp
    rw [hp] at this
    cases this
  | inr q =>
    simp only [Sum.elim_inr, Function.comp]
    have hq : p = pos q := (hpos p q).1 hp
    rw [hpos₁ q i, hq]
    exact ⟨fun h => by rw [h], fun h => hm.injective h⟩

theorem exists_reindex [Nonempty α] {L k : ℕ} (τ : Fin L → Option α) (hk : liveCount τ = k) :
    ∃ σ₁ : Fin L → α ⊕ Fin k, IsSub σ₁ ∧ ∀ p a, τ p = some a → σ₁ p = Sum.inl a := by
  set e := (Finset.univ.filter (fun p => τ p = none)).orderEmbOfFin hk with he
  refine ⟨fun p => if h : ∃ i, e i = p then Sum.inr h.choose
    else Sum.inl ((τ p).getD (Classical.arbitrary α)), ⟨e, e.strictMono, ?_⟩, ?_⟩
  · intro p i
    by_cases h : ∃ i, e i = p
    · simp only [h, ↓reduceDIte, Sum.inr.injEq]
      constructor
      · intro hi; rw [← hi]; exact h.choose_spec.symm
      · intro hp; apply e.injective; rw [h.choose_spec, hp]
    · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
      intro hp; exact h ⟨i, hp.symm⟩
  · intro p a hpa
    have h : ¬ ∃ i, e i = p := by
      rintro ⟨i, rfl⟩
      have := Finset.orderEmbOfFin_mem (Finset.univ.filter (fun p => τ p = none)) hk i
      rw [Finset.mem_filter] at this
      rw [← he, hpa] at this
      simp at this
    simp [h, hpa]

/-- Every gate of level below `r` is computed, after the substitution `σ`, by a letter tree of
depth less than `u`. -/
def Good {n L : ℕ} [Fintype α] (C : AOCircuit n α) (σ : Fin n → α ⊕ Fin L) (r u : ℕ) : Prop :=
  ∀ g, C.level g < r → ∃ T : LTree (Fin L) α, T.depth < u ∧
    ∀ w, T.eval w = C.val (subst σ w) g

theorem fill_none {ι : Type} (w : ι → α) : fill (fun _ => (none : Option α)) w = w := rfl

/-- **One round of restriction.** -/
theorem round_step [Fintype α] [Nonempty α] {n L : ℕ} (C : AOCircuit n α)
    (σ : Fin n → α ⊕ Fin L) (hσ : IsSub σ) (r u A k s : ℕ) (hu : 1 ≤ u)
    (hgood : Good C σ r u) (hA : 2 ≤ A)
    (hk : k * (8 * Fintype.card α ^ 2 * u * A) ≤ L) (hkL : k ≤ L) (hs : 1 ≤ s)
    (hS : C.S < A ^ s) :
    ∃ σ' : Fin n → α ⊕ Fin k, IsSub σ' ∧ Good C σ' (r + 1) s := by
  choose! T hTd hTe using hgood
  set b : Fin C.S → Bool := fun g => if C.level g < r then false else C.isAnd g with hb
  set gateDNF : Fin C.S → DNF (Fin L) α := fun g =>
    (C.kids g).flatMap (fun j => ((T j).xorB (C.isAnd g)).terms (fun _ => none)) ++
      (C.leaves g).flatMap (leafDNF (C.isAnd g) σ) with hgd
  set F : Fin C.S → DNF (Fin L) α := fun g =>
    if C.level g < r then (T g).terms (fun _ => none)
    else if C.level g = r then gateDNF g else [] with hFdef
  have hFspec : ∀ g, ∀ t ∈ F g, (t.map Prod.fst).Nodup ∧ t.length ≤ u := by
    intro g t ht
    by_cases h1 : C.level g < r
    · simp only [hFdef, h1, ↓reduceIte] at ht
      obtain ⟨h2, h3, -⟩ := LTree.terms_spec (T g) _ t ht
      exact ⟨h3, by have := hTd g h1; omega⟩
    · by_cases h2 : C.level g = r
      · have hFg : F g = gateDNF g := by simp [hFdef, h2]
        rw [hFg] at ht
        simp only [hgd, List.mem_append, List.mem_flatMap] at ht
        rcases ht with ⟨j, hj, ht⟩ | ⟨x, hx, ht⟩
        · obtain ⟨h3, h4, -⟩ := LTree.terms_spec _ _ t ht
          rw [LTree.xorB_depth] at h3
          have := hTd j (by have := C.level_lt g j hj; omega)
          exact ⟨h4, by omega⟩
        · obtain ⟨h3, h4⟩ := leafDNF_spec _ _ _ t ht
          exact ⟨h3, by omega⟩
      · simp [hFdef, h1, h2] at ht
  have hFholds : ∀ g, C.level g < r + 1 → ∀ w,
      DNF.holds (F g) w ↔ xor (b g) (C.val (subst σ w) g) = true := by
    intro g hg w
    by_cases h1 : C.level g < r
    · simp only [hFdef, hb, h1, ↓reduceIte, Bool.false_xor]
      rw [LTree.terms_holds, fill_none, hTe g h1]
    · have h2 : C.level g = r := by omega
      have hFg : F g = gateDNF g := by simp [hFdef, h2]
      have hbg : b g = C.isAnd g := by simp [hb, h2]
      rw [hFg, hbg]
      simp only [hgd]
      rw [C.val_eq, C.gateVal_xor, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
        holds_append, holds_flatMap, holds_flatMap]
      apply or_congr
      · apply exists_congr
        intro j
        apply and_congr_right
        intro hj
        rw [LTree.terms_holds, fill_none, LTree.xorB_eval,
          hTe j (by have := C.level_lt g j hj; omega)]
      · apply exists_congr
        intro x
        apply and_congr_right
        intro _
        exact leafDNF_holds _ _ _ _
  obtain ⟨τ, hτk, hτ⟩ := exists_good_restriction (ι := Fin L) F u A k s hFspec hA
    (by simpa using hk) (by simpa using hkL) hs hS
  obtain ⟨σ₁, hσ₁, hτσ⟩ := exists_reindex τ hτk
  have hfill : ∀ w : Fin k → α, fill τ (subst σ₁ w) = subst σ₁ w := by
    intro w
    funext p
    cases hp : τ p with
    | none => simp [fill, hp]
    | some a => simp [fill, hp, subst, hτσ p a hp]
  refine ⟨comp σ σ₁, hσ.comp hσ₁, fun g hg => ⟨((CT (F g) τ).pull σ₁).xorB (b g), ?_, ?_⟩⟩
  · rw [LTree.xorB_depth]
    exact lt_of_le_of_lt (LTree.pull_depth _ _) (hτ g)
  · intro w
    rw [LTree.xorB_eval, LTree.pull_eval, subst_comp]
    have h1 := CT_eval (F g) τ (subst σ₁ w)
    rw [hfill, hFholds g hg] at h1
    have h2 : (CT (F g) τ).eval (subst σ₁ w) = xor (b g) (C.val (subst σ (subst σ₁ w)) g) := by
      rw [Bool.eq_iff_iff]; exact h1
    rw [h2]
    cases b g <;> simp

/-- **The rounds of restriction** in the proof of Theorem 12.  With `ω = ⌈log₂ (4S)⌉`, a
natural `A ≥ 2` with `2 S ≤ A ^ t`, and `σ = |α|`, there is a substitution leaving
`⌊n / ((16 σ² ω) ^ (D - 1) · 8 σ² ω A)⌋` positions live after which every gate is computed by a
letter tree of depth less than `t`. -/
theorem rounds [Fintype α] [Nonempty α] {n : ℕ} (C : AOCircuit n α) (D t A : ℕ)
    (hD : 1 ≤ D) (hS : 1 ≤ C.S) (ht : 1 ≤ t) (hA : 2 ≤ A) (hAt : 2 * C.S ≤ A ^ t)
    (hlev : ∀ g, C.level g < D) :
    ∃ σ : Fin n → α ⊕ Fin (n / ((16 * Fintype.card α ^ 2 * Nat.clog 2 (4 * C.S)) ^ (D - 1) *
        (8 * Fintype.card α ^ 2 * Nat.clog 2 (4 * C.S) * A))),
      IsSub σ ∧ ∀ g, ∃ T : LTree _ α, T.depth < t ∧ ∀ w, T.eval w = C.val (subst σ w) g := by
  set ω := Nat.clog 2 (4 * C.S) with hω
  set c := 16 * Fintype.card α ^ 2 * ω with hc
  have h4S : 4 * C.S ≤ 2 ^ ω := Nat.le_pow_clog (by norm_num) _
  have hω1 : 1 ≤ ω := by
    by_contra h
    have : ω = 0 := by omega
    rw [this] at h4S
    omega
  have key : ∀ r, r < D → ∃ L, L = n / c ^ r ∧ ∃ σ : Fin n → α ⊕ Fin L, IsSub σ ∧
      Good C σ r ω := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨n, by simp, Sum.inr, ⟨id, strictMono_id, fun p i => by simp⟩, ?_⟩
      intro g hg
      omega
    | succ r ih =>
      intro hr
      obtain ⟨L, hL, σ, hσ, hgood⟩ := ih (by omega)
      obtain ⟨σ', hσ', hgood'⟩ := round_step C σ hσ r ω 2 (L / c) ω hω1 hgood le_rfl
        (by
          have : 8 * Fintype.card α ^ 2 * ω * 2 = c := by rw [hc]; ring
          rw [this]; exact Nat.div_mul_le_self L c)
        (Nat.div_le_self L c) hω1 (by omega)
      exact ⟨L / c, by rw [hL, Nat.div_div_eq_div_mul, pow_succ], σ', hσ', hgood'⟩
  obtain ⟨L, hL, σ, hσ, hgood⟩ := key (D - 1) (by omega)
  have hSA : C.S < A ^ t := by omega
  obtain ⟨σ', hσ', hgood'⟩ := round_step C σ hσ (D - 1) ω A
    (L / (8 * Fintype.card α ^ 2 * ω * A)) t hω1 hgood hA (Nat.div_mul_le_self _ _)
    (Nat.div_le_self _ _) ht hSA
  have hLeq : L / (8 * Fintype.card α ^ 2 * ω * A)
      = n / (c ^ (D - 1) * (8 * Fintype.card α ^ 2 * ω * A)) := by
    rw [hL, Nat.div_div_eq_div_mul]
  rw [← hLeq]
  exact ⟨σ', hσ', fun g => hgood' g (by have := hlev g; omega)⟩

end Switching
end DepthThree
