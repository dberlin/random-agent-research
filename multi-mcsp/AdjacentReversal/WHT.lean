module

public import AdjacentReversal.Base

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! ## Section 4: Walsh–Hadamard Cheap Circuit Upper Bound & Theorem 11 Assembly -/

/-! ### 4.1 Compositional Circuit Builder -/

/-- A program extending an already-computed set of tables `U`. -/
inductive ProgFrom {D : Type} (U : Finset (Table D)) : List (Table D) → Prop
  | nil : ProgFrom U []
  | cons {l g} : ProgFrom U l → Step (U ∪ l.toFinset) g → ProgFrom U (g :: l)

/-- `FitsExt U W s` means all tables in `W` can be computed using at most `s` gates
    starting from the already-available tables `U` (plus inputs). -/
def FitsExt {D : Type} (U W : Finset (Table D)) (s : ℕ) : Prop :=
  ∃ l : List (Table D), ProgFrom U l ∧ l.length ≤ s ∧ ∀ g ∈ W, Has (U ∪ l.toFinset) g

private theorem step_of_has_sub {D : Type} {U₁ U₂ : Finset (Table D)} {g : Table D}
    (hU : ∀ u ∈ U₁, Has U₂ u) (hstep : Step U₁ g) : Step U₂ g := by
  have hhas : ∀ u, Has U₁ u → Has U₂ u := fun u hu => by
    rcases hu with hin | hmem
    · exact .inl hin
    · exact hU u hmem
  cases hstep with
  | conj a b => exact .conj (hhas _ a) (hhas _ b)
  | disj a b => exact .disj (hhas _ a) (hhas _ b)
  | inv a => exact .inv (hhas _ a)

private theorem step_mono' {D : Type} {U₁ U₂ : Finset (Table D)} (hsub : U₁ ⊆ U₂)
    {g : Table D} (hstep : Step U₁ g) : Step U₂ g :=
  step_of_has_sub (fun _ hu => .inr (hsub hu)) hstep

private theorem progFrom_mono {D : Type} {U₁ U₂ : Finset (Table D)} (hsub : U₁ ⊆ U₂)
    {l : List (Table D)} (hp : ProgFrom U₁ l) : ProgFrom U₂ l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    exact .cons ih (step_mono' (union_subset_union_left hsub) hstep)

private theorem progFrom_to_program {D : Type} {l : List (Table D)} (hp : ProgFrom ∅ l) :
    Program l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    rw [empty_union] at hstep
    exact .cons ih hstep

private theorem progFrom_append {D : Type} {U : Finset (Table D)} {l₁ l₂ : List (Table D)}
    (h1 : ProgFrom U l₁) (h2 : ProgFrom (U ∪ l₁.toFinset) l₂) :
    ProgFrom U (l₂ ++ l₁) := by
  induction h2 with
  | nil => exact h1
  | @cons l₂ g _ hstep ih =>
    rw [List.cons_append]
    refine .cons ih ?_
    refine step_mono' ?_ hstep
    intro x hx
    simp only [List.toFinset_append, mem_union] at hx ⊢
    tauto

private theorem progFrom_of_has_sub {D : Type} {U₁ U₂ : Finset (Table D)}
    (hU : ∀ u ∈ U₁, Has U₂ u) {l : List (Table D)} (hp : ProgFrom U₁ l) :
    ProgFrom U₂ l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    refine .cons ih (step_of_has_sub ?_ hstep)
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact (hU u h1).mono subset_union_left
    · exact .inr (mem_union_right _ h2)

theorem FitsExt.refl {D : Type} {U W : Finset (Table D)} (h : ∀ g ∈ W, Has U g) :
    FitsExt U W 0 :=
  ⟨[], .nil, le_rfl, fun g hg => by simpa using h g hg⟩

theorem FitsExt.mono_len {D : Type} {U W : Finset (Table D)} {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (h : FitsExt U W s₁) : FitsExt U W s₂ :=
  let ⟨l, hp, hl, hw⟩ := h; ⟨l, hp, hl.trans hs, hw⟩

theorem FitsExt.mono_base {D : Type} {U₁ U₂ W : Finset (Table D)} {s : ℕ}
    (hsub : U₁ ⊆ U₂) (h : FitsExt U₁ W s) : FitsExt U₂ W s :=
  let ⟨l, hp, hl, hw⟩ := h
  ⟨l, progFrom_mono hsub hp, hl, fun g hg => (hw g hg).mono (union_subset_union_left hsub)⟩

theorem FitsExt.mono_target {D : Type} {U W₁ W₂ : Finset (Table D)} {s : ℕ}
    (hsub : W₁ ⊆ W₂) (h : FitsExt U W₂ s) : FitsExt U W₁ s :=
  let ⟨l, hp, hl, hw⟩ := h; ⟨l, hp, hl, fun g hg => hw g (hsub hg)⟩

theorem FitsExt.trans {D : Type} {U V W : Finset (Table D)} {s₁ s₂ : ℕ}
    (h1 : FitsExt U V s₁) (h2 : FitsExt (U ∪ V) W s₂) :
    FitsExt U (V ∪ W) (s₁ + s₂) := by
  obtain ⟨l₁, hp₁, hl₁, hv₁⟩ := h1
  obtain ⟨l₂, hp₂, hl₂, hw₂⟩ := h2
  have hUV : ∀ u ∈ U ∪ V, Has (U ∪ l₁.toFinset) u := fun u hu => by
    rcases mem_union.mp hu with huU | huV
    · exact .inr (mem_union_left _ huU)
    · exact hv₁ u huV
  have hp₂' : ProgFrom (U ∪ l₁.toFinset) l₂ := progFrom_of_has_sub hUV hp₂
  refine ⟨l₂ ++ l₁, progFrom_append hp₁ hp₂', by rw [List.length_append]; omega, ?_⟩
  intro g hg
  have hsub1 : U ∪ l₁.toFinset ⊆ U ∪ (l₂ ++ l₁).toFinset := by
    intro x hx; simp only [List.toFinset_append, mem_union] at hx ⊢; tauto
  rcases mem_union.mp hg with hgV | hgW
  · exact (hv₁ g hgV).mono hsub1
  · rcases hw₂ g hgW with hin | hmem
    · exact .inl hin
    · rcases mem_union.mp hmem with hUVm | hl2m
      · exact (hUV g hUVm).mono hsub1
      · exact .inr (by simp only [List.toFinset_append, mem_union]; tauto)

theorem FitsExt.trans' {D : Type} {U V W : Finset (Table D)} {s₁ s₂ : ℕ}
    (h1 : FitsExt U V s₁) (h2 : FitsExt (U ∪ V) W s₂) :
    FitsExt U W (s₁ + s₂) :=
  (h1.trans h2).mono_target subset_union_right

theorem FitsExt.to_fits {D : Type} {W : Finset (Table D)} {s : ℕ}
    (h : FitsExt ∅ W s) : Fits W s := by
  obtain ⟨l, hp, hl, hw⟩ := h
  refine ⟨l, progFrom_to_program hp, hl, fun g hg => ?_⟩
  simpa using hw g hg

theorem FitsExt.step {D : Type} {U : Finset (Table D)} {g : Table D} (h : Step U g) :
    FitsExt U {g} 1 := by
  refine ⟨[g], .cons .nil (by simpa using h), le_rfl, ?_⟩
  intro x hx; rw [mem_singleton.mp hx]; exact .inr (by simp)

theorem FitsExt.fold_finset {D α : Type} [DecidableEq α] {U : Finset (Table D)}
    (S : Finset α) (f : α → Finset (Table D)) (c : ℕ)
    (hf : ∀ a ∈ S, ∀ U', U ⊆ U' → FitsExt U' (f a) c) :
    FitsExt U (S.biUnion f) (S.card * c) := by
  induction S using Finset.induction_on with
  | empty => simp; exact FitsExt.refl (by simp)
  | @insert a S ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    have h1 := ih (fun b hb => hf b (mem_insert_of_mem hb))
    have h2 := hf a (mem_insert_self a S) (U ∪ S.biUnion f) subset_union_left
    exact ((h1.trans h2).mono_target (by rw [union_comm])).mono_len (by omega)

theorem FitsExt.fold_fin {D : Type} {U : Finset (Table D)} (n : ℕ)
    (f : Fin n → Finset (Table D)) (c : ℕ)
    (hf : ∀ i : Fin n, ∀ U', U ⊆ U' → FitsExt U' (f i) c) :
    FitsExt U (univ.biUnion f) (n * c) := by
  simpa using FitsExt.fold_finset (univ : Finset (Fin n)) f c (fun i _ => hf i)

/-- Constant False table (`guard ∧ ¬guard`). -/
def constFalse (D : Type) : Table D := fun _ _ => False

/-- Constant True table (`guard ∨ ¬guard`). -/
def constTrue (D : Type) : Table D := fun _ _ => True

/-- Bitwise XOR of two tables. -/
def xorTable {D : Type} (a b : Table D) : Table D := fun x r => a x r ≠ b x r

theorem FitsExt.constFalse {D : Type} (U : Finset (Table D)) :
    FitsExt U {AdjacentReversal.constFalse D} 2 := by
  have h1 : FitsExt U {neg (guard D)} 1 := FitsExt.step (.inv (.inl (.inl rfl)))
  have heq : AdjacentReversal.constFalse D = both (guard D) (neg (guard D)) := by
    funext b r; apply propext; simp [AdjacentReversal.constFalse, both, neg]
  have h2 : FitsExt (U ∪ {neg (guard D)}) {AdjacentReversal.constFalse D} 1 :=
    FitsExt.step (heq ▸ .conj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
  exact h1.trans' h2

theorem FitsExt.constTrue {D : Type} (U : Finset (Table D)) :
    FitsExt U {AdjacentReversal.constTrue D} 2 := by
  have h1 : FitsExt U {neg (guard D)} 1 := FitsExt.step (.inv (.inl (.inl rfl)))
  have heq : AdjacentReversal.constTrue D = either (guard D) (neg (guard D)) := by
    funext b r; apply propext; simp [AdjacentReversal.constTrue, either, neg]; tauto
  have h2 : FitsExt (U ∪ {neg (guard D)}) {AdjacentReversal.constTrue D} 1 :=
    FitsExt.step (heq ▸ .disj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
  exact h1.trans' h2

theorem FitsExt.xor {D : Type} {U : Finset (Table D)} {a b : Table D}
    (ha : Has U a) (hb : Has U b) :
    FitsExt U {xorTable a b} 4 := by
  have h1 : FitsExt U {both a b} 1 := FitsExt.step (.conj ha hb)
  have h2 : FitsExt (U ∪ {both a b}) {either a b} 1 :=
    FitsExt.step (.disj (ha.mono subset_union_left) (hb.mono subset_union_left))
  have h3 : FitsExt (U ∪ ({both a b} ∪ {either a b})) {neg (both a b)} 1 :=
    FitsExt.step (.inv (.inr (mem_union_right _ (mem_union_left _ (mem_singleton_self _)))))
  have heq : xorTable a b = both (either a b) (neg (both a b)) := by
    funext x r; apply propext
    simp only [xorTable, both, either, neg, ne_eq]
    by_cases h1' : a x r <;> by_cases h2' : b x r <;> simp [h1', h2']
  have h4 : FitsExt (U ∪ (({both a b} ∪ {either a b}) ∪ {neg (both a b)})) {xorTable a b} 1 :=
    FitsExt.step (heq ▸ .conj
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact (((h1.trans h2).trans h3).trans' h4).mono_len (by omega)

/-! ### 4.2 `k`-bit Two's-Complement Arithmetic on `Table D` -/

/-- A `k`-bit word of Boolean tables. -/
abbrev Word (D : Type) (k : ℕ) := Fin k → Table D

/-- The set of `k` bit-tables of a word. -/
def wordSet {D : Type} {k : ℕ} (w : Word D k) : Finset (Table D) := univ.image w

/-- Unsigned integer value of a `k`-bit word at input `(b, r)`. -/
def wordNat {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) : ℕ :=
  ∑ i : Fin k, if w i b r then 2 ^ i.val else 0

/-- Modular value in `ZMod (2^k)` of a `k`-bit word at input `(b, r)`. -/
def wordZMod {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) : ZMod (2 ^ k) :=
  (wordNat w b r : ZMod (2 ^ k))

theorem wordNat_lt {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) :
    wordNat w b r < 2 ^ k := by
  induction k with
  | zero => simp [wordNat]
  | succ k ih =>
    unfold wordNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun i => w i.castSucc)
    unfold wordNat at hlt
    dsimp only at hlt
    have hlast : (if w (Fin.last k) b r then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow]; omega

/-- Full-adder sum bit `a ⊕ b ⊕ c` and carry bit `(a ∧ b) ∨ (c ∧ (a ⊕ b))` in 11 gates. -/
private theorem fullAdder_fits {D : Type} {U : Finset (Table D)} {a b c : Table D}
    (ha : Has U a) (hb : Has U b) (hc : Has U c) :
    let ab := xorTable a b
    let sumBit := xorTable ab c
    let carryBit := either (both a b) (both c ab)
    FitsExt U {sumBit, carryBit} 11 := by
  intro ab sumBit carryBit
  have h1 : FitsExt U {ab} 4 := FitsExt.xor ha hb
  have h2 : FitsExt (U ∪ {ab}) {sumBit} 4 :=
    FitsExt.xor (.inr (mem_union_right _ (mem_singleton_self _))) (hc.mono subset_union_left)
  have h3 : FitsExt (U ∪ ({ab} ∪ {sumBit})) {both a b} 1 :=
    FitsExt.step (.conj (ha.mono subset_union_left) (hb.mono subset_union_left))
  have h4 : FitsExt (U ∪ (({ab} ∪ {sumBit}) ∪ {both a b})) {both c ab} 1 :=
    FitsExt.step (.conj (hc.mono subset_union_left)
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _))))))
  have h5 : FitsExt (U ∪ ((({ab} ∪ {sumBit}) ∪ {both a b}) ∪ {both c ab})) {carryBit} 1 :=
    FitsExt.step (.disj
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono_target (by
    intro x hx; simp only [mem_insert, mem_singleton, mem_union] at hx ⊢; tauto)

/-- Ripple-carry addition with an initial carry-in bit `cin`. -/
private theorem rippleAdd_fits {D : Type} (k : ℕ) {U : Finset (Table D)}
    (w₁ w₂ : Word D k) (cin : Table D)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) (hc : Has U cin) :
    ∃ (out : Word D k) (cout : Table D),
      FitsExt U (wordSet out ∪ {cout}) (11 * k) ∧
      ∀ b r, wordNat out b r + (if cout b r then 2 ^ k else 0) =
        wordNat w₁ b r + wordNat w₂ b r + (if cin b r then 1 else 0) := by
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, cin, ?_, fun b r => by simp [wordNat]⟩
    simpa [wordSet] using FitsExt.refl (fun g hg => by rw [mem_singleton.mp hg]; exact hc)
  | succ k ih =>
    obtain ⟨out₀, cout₀, hfit₀, hval₀⟩ := ih (fun i => w₁ i.castSucc) (fun i => w₂ i.castSucc)
      (fun i => h1 i.castSucc) (fun i => h2 i.castSucc)
    let a := w₁ (Fin.last k)
    let b := w₂ (Fin.last k)
    let sumBit := xorTable (xorTable a b) cout₀
    let carryBit := either (both a b) (both cout₀ (xorTable a b))
    have hstep : FitsExt (U ∪ (wordSet out₀ ∪ {cout₀})) {sumBit, carryBit} 11 :=
      fullAdder_fits ((h1 (Fin.last k)).mono subset_union_left)
        ((h2 (Fin.last k)).mono subset_union_left)
        (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
    let out : Word D (k + 1) := Fin.snoc out₀ sumBit
    refine ⟨out, carryBit, ?_, ?_⟩
    · refine ((hfit₀.trans hstep).mono_target ?_).mono_len (by omega)
      intro x hx
      simp only [wordSet, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨i, rfl⟩ | rfl
      · refine Fin.lastCases ?_ ?_ i
        · right; left; simp [out]
        · intro j; left; left; exact ⟨j, by simp [out]⟩
      · right; right; rfl
    · intro bg rg
      have h0 := hval₀ bg rg
      have hwn : wordNat out bg rg = wordNat out₀ bg rg + if sumBit bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; simp [out]
      have hw1 : wordNat w₁ bg rg = wordNat (fun i => w₁ i.castSucc) bg rg + if a bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; rfl
      have hw2 : wordNat w₂ bg rg = wordNat (fun i => w₂ i.castSucc) bg rg + if b bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; rfl
      have hbit : (if sumBit bg rg then 1 else 0) + 2 * (if carryBit bg rg then 1 else 0) =
          (if a bg rg then 1 else 0) + (if b bg rg then 1 else 0) + (if cout₀ bg rg then 1 else 0) := by
        simp only [sumBit, carryBit, xorTable, either, both, ne_eq]
        by_cases ha' : a bg rg <;> by_cases hb' : b bg rg <;> by_cases hc' : cout₀ bg rg <;>
          simp [ha', hb', hc']
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hwn, hw1, hw2, hpow]
      have hmul : (if sumBit bg rg then 2 ^ k else 0) + (if carryBit bg rg then 2 * 2 ^ k else 0) =
          (if a bg rg then 2 ^ k else 0) + (if b bg rg then 2 ^ k else 0) +
          (if cout₀ bg rg then 2 ^ k else 0) := by
        have h1' : ∀ p : Prop, [Decidable p] → (if p then 1 else 0) * 2 ^ k = if p then 2 ^ k else 0 := by
          intro p _; split_ifs <;> simp
        have h2' : ∀ p : Prop, [Decidable p] → 2 * (if p then 1 else 0) * 2 ^ k = if p then 2 * 2 ^ k else 0 := by
          intro p _; split_ifs <;> ring
        have := congrArg (· * 2 ^ k) hbit
        simp only [add_mul, h1', h2'] at this
        exact this
      linarith

/-- `k`-bit addition modulo `2^k` in `11*k + 2` gates. -/
theorem addWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (11 * k + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r + wordZMod w₂ b r := by
  have h0 : FitsExt U {constFalse D} 2 := FitsExt.constFalse U
  obtain ⟨out, cout, hfit, hval⟩ := rippleAdd_fits k w₁ w₂ (constFalse D)
    (fun i => (h1 i).mono subset_union_left) (fun i => (h2 i).mono subset_union_left)
    (.inr (mem_union_right _ (mem_singleton_self _)))
  refine ⟨out, ((h0.trans' hfit).mono_target subset_union_left).mono_len (by omega), fun b r => ?_⟩
  have hv := hval b r
  simp only [constFalse, ↓reduceIte, add_zero] at hv
  simp only [wordZMod, ← Nat.cast_add, ← hv]
  rw [Nat.cast_add]
  split_ifs
  · simp
  · simp

/-- `k`-bit subtraction modulo `2^k` (`w₁ - w₂ = w₁ + ~w₂ + 1`) in `12*k + 2` gates. -/
theorem subWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (12 * k + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r - wordZMod w₂ b r := by
  let nw₂ : Word D k := fun i => neg (w₂ i)
  have hinv : FitsExt U (wordSet nw₂) k := by
    have h := FitsExt.fold_fin k (fun i => {nw₂ i}) 1 fun i U' hU' =>
      FitsExt.step (.inv ((h2 i).mono hU'))
    refine (h.mono_target ?_).mono_len (by omega)
    intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_singleton_self _⟩
  have h1bit : FitsExt (U ∪ wordSet nw₂) {constTrue D} 2 := FitsExt.constTrue _
  obtain ⟨out, cout, hfit, hval⟩ := rippleAdd_fits k w₁ nw₂ (constTrue D)
    (fun i => (h1 i).mono (subset_union_left.trans subset_union_left))
    (fun i => .inr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
    (.inr (mem_union_right _ (mem_singleton_self _)))
  have hfit' : FitsExt (U ∪ (wordSet nw₂ ∪ {constTrue D})) (wordSet out ∪ {cout}) (11 * k) :=
    hfit.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
  refine ⟨out, (((hinv.trans h1bit).trans' hfit').mono_target subset_union_left).mono_len (by omega),
    fun b r => ?_⟩
  have hcomp : wordNat nw₂ b r + wordNat w₂ b r + 1 = 2 ^ k := by
    have hsum : wordNat nw₂ b r + wordNat w₂ b r = ∑ i : Fin k, 2 ^ i.val := by
      unfold wordNat; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [nw₂, neg]; by_cases h : w₂ i b r <;> simp [h]
    have hgeom : ∀ n : ℕ, ∑ i : Fin n, 2 ^ i.val + 1 = 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
    have := hgeom k; omega
  have hv := hval b r
  simp only [constTrue, ↓reduceIte] at hv
  have hadd : wordNat out b r + wordNat w₂ b r + (if cout b r then 2 ^ k else 0) =
      wordNat w₁ b r + 2 ^ k := by omega
  have hzm := congrArg (Nat.cast (R := ZMod (2 ^ k))) hadd
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hzm
  have hcout0 : ((if cout b r then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
    split_ifs <;> simp
  rw [hcout0, add_zero] at hzm
  exact eq_sub_of_add_eq hzm

/-- Bit-to-word embedding (`0` or `1` as a `k`-bit word) in `2` gates. -/
theorem bitToWord_fits {D : Type} {k : ℕ} (hk : 1 ≤ k) {U : Finset (Table D)} (t : Table D)
    (ht : Has U t) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧
      ∀ b r, wordNat out b r = if t b r then 1 else 0 := by
  let out : Word D k := fun i => if i.val = 0 then t else constFalse D
  refine ⟨out, ?_, fun b r => ?_⟩
  · obtain ⟨l, hp, hl, hmem⟩ := FitsExt.constFalse U
    refine ⟨l, hp, hl, fun g hg => ?_⟩
    rcases mem_image.mp hg with ⟨i, _, rfl⟩
    simp only [out]
    split_ifs
    · exact ht.mono subset_union_left
    · exact hmem _ (mem_singleton_self _)
  · unfold wordNat
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [out]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [out, hne, constFalse]
    · intro h; exact (h (mem_univ _)).elim

/-- Zero word in `2` gates. -/
theorem zeroWord_fits {D : Type} (k : ℕ) (U : Finset (Table D)) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧ ∀ b r, wordNat out b r = 0 := by
  refine ⟨fun _ => constFalse D, (FitsExt.constFalse U).mono_target ?_, fun b r => by simp [wordNat, constFalse]⟩
  intro x hx; rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact mem_singleton_self _

/-- Right shift by `s` bits in `2` gates: `wordNat out = wordNat w / 2^s`. -/
theorem shrWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w : Word D k)
    (hw : ∀ i, Has U (w i)) (s : ℕ) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧
      ∀ b r, wordNat out b r = wordNat w b r / 2 ^ s := by
  let out : Word D k := fun i => if h : i.val + s < k then w ⟨i.val + s, h⟩ else constFalse D
  refine ⟨out, ?_, fun b r => ?_⟩
  · have h0 := FitsExt.constFalse U
    obtain ⟨l, hp, hl, hmem⟩ := h0
    refine ⟨l, hp, hl, fun g hg => ?_⟩
    rcases mem_image.mp hg with ⟨i, _, rfl⟩
    simp only [out]
    split_ifs
    · exact (hw _).mono subset_union_left
    · exact hmem _ (mem_singleton_self _)
  · have hstep : ∀ (n : ℕ) (v : Word D n),
        wordNat (fun i : Fin n => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else constFalse D) b r =
        wordNat v b r / 2 := by
      intro n v
      cases n with
      | zero => simp [wordNat]
      | succ n =>
        unfold wordNat
        have hL : ∑ i : Fin (n + 1), (if (if h : i.val + 1 < n + 1 then v ⟨i.val + 1, h⟩ else constFalse D) b r then 2 ^ i.val else 0) =
            ∑ i : Fin n, if v i.succ b r then 2 ^ i.val else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.add_lt_add_iff_right, Fin.isLt, ↓reduceDIte,
            lt_self_iff_false, constFalse, ↓reduceIte, add_zero]
          rfl
        have hR : ∑ i : Fin (n + 1), (if v i b r then 2 ^ i.val else 0) =
            (if v 0 b r then 1 else 0) + 2 * ∑ i : Fin n, if v i.succ b r then 2 ^ i.val else 0 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, Fin.val_succ]
          congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [hL, hR]
        split_ifs <;> omega
    clear hw
    induction s generalizing w with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      unfold wordNat; refine Finset.sum_congr rfl fun i _ => ?_
      simp [out]
    | succ s ih =>
      let w1 : Word D k := fun i => if h : i.val + 1 < k then w ⟨i.val + 1, h⟩ else constFalse D
      have heq : out = (fun i : Fin k => if h : i.val + s < k then w1 ⟨i.val + s, h⟩ else constFalse D) := by
        funext i; simp only [out, w1]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [heq, ih w1, hstep k w, Nat.div_div_eq_div_mul, pow_succ']

/-- `k`-bit schoolbook multiplication modulo `2^k` in `k * (12 * k + 4) + 2` gates. -/
theorem mulWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (k * (12 * k + 4) + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r * wordZMod w₂ b r := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ acc : Word D k, FitsExt U (wordSet acc) (m * (12 * k + 4) + 2) ∧
        ∀ b r, wordZMod acc b r =
          wordZMod w₁ b r * ∑ i : Fin m, if w₂ ⟨i.val, by omega⟩ b r then (2 ^ i.val : ZMod (2 ^ k)) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨z, hz, hzv⟩ := zeroWord_fits k U
      exact ⟨z, hz.mono_len (by omega), fun b r => by simp [wordZMod, hzv]⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, hacc, haccv⟩ := ih (by omega)
      -- Form shifted-and-masked partial product `p_j = if j ≥ m then w₁ (j - m) ∧ w₂ m else False`
      let pp : Word D k := fun j =>
        if h : m ≤ j.val then both (w₁ ⟨j.val - m, by omega⟩) (w₂ ⟨m, by omega⟩) else constFalse D
      have hpp_fit : FitsExt (U ∪ wordSet acc) (wordSet pp) (k + 2) := by
        have hcf := FitsExt.constFalse (U ∪ wordSet acc)
        have hand : FitsExt ((U ∪ wordSet acc) ∪ {constFalse D}) (wordSet pp) k := by
          have h := FitsExt.fold_fin (U := (U ∪ wordSet acc) ∪ {constFalse D}) k (fun j => {pp j}) 1
            fun j U' hU' => by
              simp only [pp]
              split_ifs
              · exact FitsExt.step (.conj ((h1 _).mono (subset_union_left.trans (subset_union_left.trans hU')))
                  ((h2 _).mono (subset_union_left.trans (subset_union_left.trans hU'))))
              · exact (FitsExt.refl fun g hg => by
                  rw [mem_singleton.mp hg]
                  exact .inr (hU' (mem_union_right _ (mem_singleton_self _)))).mono_len (by omega)
          refine (h.mono_target ?_).mono_len (by omega)
          intro x hx; rcases mem_image.mp hx with ⟨j, _, rfl⟩
          exact mem_biUnion.mpr ⟨j, mem_univ j, mem_singleton_self _⟩
        exact (hcf.trans' hand).mono_len (by omega)
      have hpp_val : ∀ b r, wordZMod pp b r =
          wordZMod w₁ b r * (if w₂ ⟨m, by omega⟩ b r then (2 ^ m : ZMod (2 ^ k)) else 0) := by
        intro b r
        by_cases hbm : w₂ ⟨m, by omega⟩ b r
        · simp only [hbm, ↓reduceIte, wordZMod, wordNat, Nat.cast_sum]
          rw [Finset.sum_mul]
          -- Split sum over `j : Fin k` into `j < m` (0) and `m ≤ j`
          have hsplit : ∑ j : Fin k, ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) =
              ∑ j : Fin k, ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) := by
            have hL : ∑ j : Fin k, ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) =
                ∑ i : Fin (k - m), ((if w₁ ⟨i.val, by omega⟩ b r then 2 ^ (i.val + m) else 0 : ℕ) : ZMod (2 ^ k)) := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin k => m ≤ j.val)]
              have h0 : ∑ j ∈ univ.filter (fun j : Fin k => ¬ m ≤ j.val),
                  ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hlt := (mem_filter.mp hj).2; simp [pp, hlt, constFalse]
              rw [h0, add_zero]
              refine Finset.sum_bij (fun j hj => ⟨j.val - m, by have := (mem_filter.mp hj).2; omega⟩)
                (fun _ _ => mem_univ _)
                (fun j₁ h₁ j₂ h₂ heq => by
                  have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2
                  have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
                (fun i _ => ⟨⟨i.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩)
                (fun j hj => by
                  have hge : m ≤ j.val := (mem_filter.mp hj).2
                  simp only [pp, dite_eq_left hge, both, hbm, and_true]
                  have heq : j.val - m + m = j.val := Nat.sub_add_cancel hge
                  rw [heq])
            have hR : ∑ j : Fin k, ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) =
                ∑ i : Fin (k - m), ((if w₁ ⟨i.val, by omega⟩ b r then 2 ^ (i.val + m) else 0 : ℕ) : ZMod (2 ^ k)) := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin k => j.val < k - m)]
              have h0 : ∑ j ∈ univ.filter (fun j : Fin k => ¬ j.val < k - m),
                  ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hge := (mem_filter.mp hj).2
                  split_ifs
                  · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
                    have hdvd : (2 ^ k : ℕ) ∣ 2 ^ (j.val + m) := Nat.pow_dvd_pow 2 (by omega)
                    have : ((2 ^ (j.val + m) : ℕ) : ZMod (2 ^ k)) = 0 :=
                      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
                    simpa using this
                  · simp
              rw [h0, add_zero]
              refine Finset.sum_bij (fun j hj => ⟨j.val, (mem_filter.mp hj).2⟩)
                (fun _ _ => mem_univ _)
                (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (fun x : Fin (k - m) => x.val) heq))
                (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                  Fin.ext rfl⟩)
                (fun j _ => by
                  split_ifs
                  · rw [pow_add]; push_cast; ring
                  · simp)
            rw [hL, hR]
          exact hsplit
        · simp only [hbm, ↓reduceIte, mul_zero, wordZMod, wordNat]
          have h0 : ∑ j : Fin k, (if pp j b r then 2 ^ j.val else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hfalse : ¬ pp j b r := by
                simp only [pp]
                split_ifs
                · simp [both, hbm]
                · simp [constFalse]
              simp [hfalse]
          rw [h0]; simp
      obtain ⟨acc', hadd, haddv⟩ := addWord_fits (U := (U ∪ wordSet acc) ∪ wordSet pp) acc pp
        (fun i => .inr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
        (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      have hadd' : FitsExt (U ∪ (wordSet acc ∪ wordSet pp)) (wordSet acc') (11 * k + 2) :=
        hadd.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
      refine ⟨acc', (((hacc.trans hpp_fit).trans' hadd').mono_len (by ring_nf; omega)), fun b r => ?_⟩
      rw [haddv, haccv, hpp_val, Fin.sum_univ_castSucc, mul_add]
      rfl
  obtain ⟨out, hfit, hval⟩ := hprefix k le_rfl
  refine ⟨out, hfit, fun b r => ?_⟩
  rw [hval]
  congr 1
  simp only [wordZMod, wordNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Nonzero test `wordNat w ≠ 0` (OR of all `k` bits) in `k + 2` gates. -/
theorem wordNonZero_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w : Word D k)
    (hw : ∀ i, Has U (w i)) :
    ∃ out : Table D, FitsExt U {out} (k + 2) ∧
      ∀ b r, out b r ↔ wordNat w b r ≠ 0 := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ t : Table D, FitsExt U {t} (m + 2) ∧
        ∀ b r, t b r ↔ ∃ i : Fin m, w ⟨i.val, by omega⟩ b r := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨constFalse D, FitsExt.constFalse U, fun _ _ => by simp [constFalse]⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, ht, htv⟩ := ih (by omega)
      let t' := either t (w ⟨m, by omega⟩)
      have hstep : FitsExt (U ∪ {t}) {t'} 1 :=
        FitsExt.step (.disj (.inr (mem_union_right _ (mem_singleton_self _)))
          ((hw _).mono subset_union_left))
      refine ⟨t', (ht.trans' hstep).mono_len (by omega), fun b r => ?_⟩
      simp only [t', either, htv]
      constructor
      · rintro (⟨i, hi⟩ | hm')
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last m, hm'⟩
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro h; exact .inr h
        · intro j h; exact .inl ⟨j, h⟩
  obtain ⟨out, hfit, hout⟩ := hprefix k le_rfl
  refine ⟨out, hfit, fun b r => ?_⟩
  rw [hout]
  constructor
  · rintro ⟨i, hi⟩
    have hpos : 0 < wordNat w b r := by
      unfold wordNat
      calc 0 < 2 ^ i.val := by positivity
        _ = (if w i b r then 2 ^ i.val else 0) := by simp [hi]
        _ ≤ ∑ j : Fin k, if w j b r then 2 ^ j.val else 0 :=
          Finset.single_le_sum (f := fun j : Fin k => if w j b r then 2 ^ j.val else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro hne
    by_contra hall; push Not at hall
    have h0 : wordNat w b r = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    exact hne h0

/-! ### 4.3 Walsh–Hadamard Transform (WHT) & Triple XOR Count Circuit -/

/-- Bitwise XOR on `Fin (2 ^ b)`. -/
def xor2 {b : ℕ} (x y : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

@[simp] theorem xor2_val {b : ℕ} (x y : Fin (2 ^ b)) : (xor2 x y).val = x.val ^^^ y.val := rfl

theorem xor2_comm {b : ℕ} (x y : Fin (2 ^ b)) : xor2 x y = xor2 y x :=
  Fin.ext (Nat.xor_comm x.val y.val)

theorem xor2_assoc {b : ℕ} (x y z : Fin (2 ^ b)) : xor2 (xor2 x y) z = xor2 x (xor2 y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

theorem xor2_self {b : ℕ} (x : Fin (2 ^ b)) : (xor2 x x).val = 0 := Nat.xor_self x.val

/-- Walsh–Hadamard sign `(-1)^(x · y)` on `Fin (2 ^ b)`. -/
def whtSign {b : ℕ} (x y : Fin (2 ^ b)) : ℤ :=
  ∏ i : Fin b, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ℤ) else 1

theorem whtSign_xor_right {b : ℕ} (x y₁ y₂ : Fin (2 ^ b)) :
    whtSign x (xor2 y₁ y₂) = whtSign x y₁ * whtSign x y₂ := by
  unfold whtSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [xor2_val, Nat.testBit_xor]
  cases x.val.testBit i.val <;> cases y₁.val.testBit i.val <;> cases y₂.val.testBit i.val <;> rfl

theorem sum_whtSign {b : ℕ} (y : Fin (2 ^ b)) :
    ∑ x : Fin (2 ^ b), whtSign x y = if y.val = 0 then (2 ^ b : ℤ) else 0 := by
  induction b with
  | zero =>
    simp [whtSign]
  | succ b ih =>
    -- Split `x : Fin (2^(b+1))` into low `b` bits `x₀ : Fin (2^b)` and high bit `hi : Bool`.
    let e : Fin (2 ^ b) × Bool ≃ Fin (2 ^ (b + 1)) :=
      { toFun := fun p => ⟨p.1.val + if p.2 then 2 ^ b else 0, by
          have h1 := p.1.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
          split_ifs <;> omega⟩
        invFun := fun x => (⟨x.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩, decide (2 ^ b ≤ x.val))
        left_inv := fun ⟨x₀, hi⟩ => by
          have hlt := x₀.isLt
          cases hi <;> simp only [Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, add_zero]
          · exact ⟨Fin.ext (Nat.mod_eq_of_lt hlt), decide_eq_false (by omega)⟩
          · exact ⟨Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]), decide_eq_true (by omega)⟩
        right_inv := fun x => by
          apply Fin.ext; dsimp only
          have hlt := x.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
          by_cases h : 2 ^ b ≤ x.val
          · simp only [decide_eq_true h, ↓reduceIte]
            have : x.val % 2 ^ b = x.val - 2 ^ b := by
              rw [show x.val = (x.val - 2 ^ b) + 2 ^ b by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
              omega
            omega
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.mod_eq_of_lt (by omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let y₀ : Fin (2 ^ b) := ⟨y.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    have hsplit : ∀ (x₀ : Fin (2 ^ b)) (hi : Bool),
        whtSign (e (x₀, hi)) y =
          whtSign x₀ y₀ * (if hi && y.val.testBit b then (-1 : ℤ) else 1) := by
      intro x₀ hi
      unfold whtSign
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hlt_b : i.val < b := i.isLt
        have hxbit : (e (x₀, hi)).val.testBit i.val = x₀.val.testBit i.val := by
          dsimp only [e, Equiv.coe_fn_mk]
          cases hi
          · simp
          · simp only [↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdvd : 2 ^ i.val ∣ 2 ^ b := Nat.pow_dvd_pow 2 hlt_b.le
            have hq : (x₀.val + 2 ^ b) / 2 ^ i.val = x₀.val / 2 ^ i.val + 2 ^ (b - i.val) := by
              rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hlt_b.le (by norm_num)]
            have heven : 2 ∣ 2 ^ (b - i.val) := dvd_pow_self 2 (by omega)
            rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
        have hybit : y.val.testBit i.val = y₀.val.testBit i.val := by
          dsimp only [y₀]; rw [Nat.testBit_mod_two_pow]; simp [hlt_b]
        simp only [Fin.val_castSucc, hxbit, hybit]
      · have hhib : (e (x₀, hi)).val.testBit b = hi := by
          dsimp only [e, Equiv.coe_fn_mk]
          have hxlt := x₀.isLt
          rw [Nat.testBit_eq_decide_div_mod_eq]
          cases hi
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hxlt]; decide
          · simp only [↓reduceIte]
            rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ b), Nat.div_eq_of_lt hxlt]; decide
        simp only [Fin.val_last, hhib]
    simp only [hsplit, Fintype.sum_bool, Bool.true_and, Bool.false_and, ← mul_add]
    rw [← Finset.sum_mul, ih y₀]
    have hy_bit : y.val.testBit b = decide (2 ^ b ≤ y.val) := by
      have hlt := y.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : 2 ^ b ≤ y.val
      · simp only [decide_eq_true h]
        have hq : y.val / 2 ^ b = 1 := by
          have h1 : 1 ≤ y.val / 2 ^ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have h2 : y.val / 2 ^ b < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
          omega
        rw [hq]; decide
      · simp only [decide_eq_false h, Nat.div_eq_of_lt (by omega : y.val < 2 ^ b)]; decide
    rw [hy_bit]
    by_cases hhi : 2 ^ b ≤ y.val
    · simp only [decide_eq_true hhi, ↓reduceIte]
      have hpos2 : 0 < 2 ^ b := Nat.two_pow_pos b
      have hne0 : y.val ≠ 0 := by omega
      simp [hne0]
    · simp only [decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      have hy0_eq : y₀.val = y.val := Nat.mod_eq_of_lt (by omega)
      rw [hy0_eq]
      split_ifs <;> ring

/-- Walsh–Hadamard transform on `Fin (2 ^ b) → ℤ`. -/
def whtInt {b : ℕ} (f : Fin (2 ^ b) → ℤ) (x : Fin (2 ^ b)) : ℤ :=
  ∑ y : Fin (2 ^ b), whtSign x y * f y

/-- Exact Walsh–Hadamard triple-XOR convolution identity over `ℤ`. -/
theorem whtInt_triple_sum {b : ℕ} (f g h : Fin (2 ^ b) → ℤ) :
    ∑ x : Fin (2 ^ b), whtInt f x * whtInt g x * whtInt h x =
      (2 ^ b : ℤ) * ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), f a * g c * h (xor2 a c) := by
  have hexp : ∀ x : Fin (2 ^ b),
      whtInt f x * whtInt g x * whtInt h x =
      ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), ∑ d : Fin (2 ^ b),
        whtSign x (xor2 (xor2 a c) d) * (f a * g c * h d) := by
    intro x
    simp only [whtInt]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext d; rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [whtSign_xor_right, whtSign_xor_right]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hinner : ∑ d : Fin (2 ^ b), ∑ x : Fin (2 ^ b), whtSign x (xor2 (xor2 a c) d) * (f a * g c * h d) =
      (2 ^ b : ℤ) * (f a * g c * h (xor2 a c)) := by
    simp_rw [← Finset.sum_mul, sum_whtSign]
    rw [Finset.sum_eq_single (xor2 a c)]
    · rw [ite_eq_left (xor2_self _)]
    · intro d _ hne
      have hnz : (xor2 (xor2 a c) d).val ≠ 0 := by
        intro h0
        apply hne
        apply Fin.ext
        have := congrArg ((xor2 a c).val ^^^ ·) h0
        simp only [xor2_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
        exact this
      rw [ite_eq_right hnz, zero_mul]
    · intro hmem; exact (hmem (mem_univ _)).elim
  exact hinner

/-- One butterfly stage of the fast WHT at bit position `s < b` in `ZMod (2^k)`. -/
def whtStage {b k : ℕ} (s : ℕ) (hs : s < b) (F : Fin (2 ^ b) → ZMod (2 ^ k))
    (x : Fin (2 ^ b)) : ZMod (2 ^ k) :=
  let partner : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) hs⟩
  if x.val.testBit s then F partner - F x else F x + F partner

/-- Partial WHT after `s ≤ b` stages: transforms the low `s` bits while fixing bits `≥ s`. -/
def whtPartial {b k : ℕ} (s : ℕ) (f : Fin (2 ^ b) → ZMod (2 ^ k)) (x : Fin (2 ^ b)) : ZMod (2 ^ k) :=
  ∑ y ∈ univ.filter (fun y : Fin (2 ^ b) => ∀ i : Fin b, s ≤ i.val → y.val.testBit i.val = x.val.testBit i.val),
    (∏ i : Fin s, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y

private theorem fin_ext_testBit {b : ℕ} {x y : Fin (2 ^ b)}
    (h : ∀ i : Fin b, x.val.testBit i.val = y.val.testBit i.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · exact h ⟨i, hi⟩
  · have hx : x.val < 2 ^ i := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy : y.val < 2 ^ i := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private theorem whtPartial_zero {b k : ℕ} (f : Fin (2 ^ b) → ZMod (2 ^ k)) (x : Fin (2 ^ b)) :
    whtPartial 0 f x = f x := by
  unfold whtPartial
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    have hall := (mem_filter.mp hy).2
    exact (hne (fin_ext_testBit fun i => hall i (Nat.zero_le _))).elim
  · intro hx; exact (hx (mem_filter.mpr ⟨mem_univ x, fun _ _ => rfl⟩)).elim

private theorem whtPartial_full {b k : ℕ} (f : Fin (2 ^ b) → ℤ) (x : Fin (2 ^ b)) :
    whtPartial b (fun y => (f y : ZMod (2 ^ k))) x = (whtInt f x : ZMod (2 ^ k)) := by
  unfold whtPartial whtInt
  have hfilt : univ.filter (fun y : Fin (2 ^ b) => ∀ i : Fin b, b ≤ i.val → y.val.testBit i.val = x.val.testBit i.val) = univ := by
    ext y; simp only [mem_filter, mem_univ, true_and, iff_true]
    intro i hi; exact absurd hi (not_le_of_gt i.isLt)
  rw [hfilt, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Int.cast_mul]; congr 1
  unfold whtSign
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem whtPartial_succ {b k : ℕ} (s : ℕ) (hs : s < b) (f : Fin (2 ^ b) → ZMod (2 ^ k))
    (x : Fin (2 ^ b)) :
    whtPartial (s + 1) f x = whtStage s hs (whtPartial s f) x := by
  let p : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) hs⟩
  have hp_bit : ∀ i : Fin b, p.val.testBit i.val =
      if i.val = s then !x.val.testBit s else x.val.testBit i.val := by
    intro i
    simp only [p, xor2_val, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : s = i.val
    · subst h; simp
    · have h' : i.val ≠ s := Ne.symm h
      simp [h, h']
  let S (z : Fin (2 ^ b)) : Finset (Fin (2 ^ b)) :=
    univ.filter fun y => ∀ i : Fin b, s ≤ i.val → y.val.testBit i.val = z.val.testBit i.val
  let S1 : Finset (Fin (2 ^ b)) :=
    univ.filter fun y => ∀ i : Fin b, s + 1 ≤ i.val → y.val.testBit i.val = x.val.testBit i.val
  have hdisj : Disjoint (S x) (S p) := disjoint_left.mpr fun y hyx hyp => by
    have h1 := (mem_filter.mp hyx).2 ⟨s, hs⟩ le_rfl
    have h2 := (mem_filter.mp hyp).2 ⟨s, hs⟩ le_rfl
    rw [hp_bit ⟨s, hs⟩, ite_eq_left rfl] at h2
    rw [h1] at h2
    cases hx : x.val.testBit s <;> simp [hx] at h2
  have hunion : S1 = S x ∪ S p := by
    ext y; simp only [S1, S, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      by_cases hbs : y.val.testBit s = x.val.testBit s
      · left; intro i hi
        by_cases heq : i.val = s
        · rw [heq]; exact hbs
        · exact hy i (by omega)
      · right; intro i hi
        rw [hp_bit i]
        by_cases heq : i.val = s
        · rw [ite_eq_left heq, heq]
          cases h1 : y.val.testBit s <;> cases h2 : x.val.testBit s <;> simp_all
        · rw [ite_eq_right heq]; exact hy i (by omega)
    · rintro (hy | hy) i hi
      · exact hy i (by omega)
      · have := hy i (by omega); rw [hp_bit i, ite_eq_right (by omega)] at this; exact this
  have hterm_x : ∀ y ∈ S x,
      (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) =
      (if x.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) *
      (∏ i : Fin s, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) := by
    intro y hy
    rw [Fin.prod_univ_castSucc, mul_comm]
    have hbs := (mem_filter.mp hy).2 ⟨s, hs⟩ le_rfl
    simp only [Fin.val_last, Fin.val_castSucc, hbs, Bool.and_self]
  have hterm_p : ∀ y ∈ S p,
      (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) =
      (∏ i : Fin s, if p.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) := by
    intro y hy
    rw [Fin.prod_univ_castSucc]
    have hbs := (mem_filter.mp hy).2 ⟨s, hs⟩ le_rfl
    rw [hp_bit ⟨s, hs⟩, ite_eq_left rfl] at hbs
    have hlast : (if x.val.testBit s && y.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) = 1 := by
      rw [hbs]; cases x.val.testBit s <;> simp
    rw [Fin.val_last, hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : p.val.testBit i.val = x.val.testBit i.val := by
      have := hp_bit ⟨i.val, by omega⟩; simp only [ite_eq_right (by omega : i.val ≠ s)] at this; exact this
    simp only [Fin.val_castSucc, hi]
  unfold whtPartial whtStage
  change ∑ y ∈ S1, _ = _
  rw [hunion, Finset.sum_union hdisj]
  have hSx : ∑ y ∈ S x, (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y =
      (if x.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) * whtPartial s f x := by
    unfold whtPartial; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => by rw [hterm_x y hy, mul_assoc]
  have hSp : ∑ y ∈ S p, (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y =
      whtPartial s f p := by
    unfold whtPartial
    refine Finset.sum_congr rfl fun y hy => by rw [hterm_p y hy]
  rw [hSx, hSp]
  cases hx : x.val.testBit s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; rfl
  · simp only [↓reduceIte, neg_one_mul, sub_eq_add_neg, add_comm]; rfl

/-- Fast WHT butterfly circuit on `2^b` `k`-bit words: costs `b * 2^b * (12*k + 2)` gates. -/
theorem wht_fits {D : Type} {b k : ℕ} {U : Finset (Table D)}
    (arr : Fin (2 ^ b) → Word D k)
    (harr : ∀ x i, Has U (arr x i)) :
    ∃ out : Fin (2 ^ b) → Word D k,
      FitsExt U (univ.biUnion fun x => wordSet (out x)) (b * 2 ^ b * (12 * k + 2)) ∧
      ∀ x bg rg, wordZMod (out x) bg rg =
        whtPartial b (fun y => wordZMod (arr y) bg rg) x := by
  have hstage : ∀ (s : ℕ) (hs : s ≤ b),
      ∃ cur : Fin (2 ^ b) → Word D k,
        FitsExt U (univ.biUnion fun x => wordSet (cur x)) (s * 2 ^ b * (12 * k + 2)) ∧
        ∀ x bg rg, wordZMod (cur x) bg rg =
          whtPartial s (fun y => wordZMod (arr y) bg rg) x := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨arr, (FitsExt.refl fun g hg => ?_).mono_len (Nat.zero_le _),
        fun x bg rg => (whtPartial_zero (fun y => wordZMod (arr y) bg rg) x).symm⟩
      rcases mem_biUnion.mp hg with ⟨x, _, hgx⟩
      rcases mem_image.mp hgx with ⟨i, _, rfl⟩
      exact harr x i
    | succ s ih =>
      intro hs
      obtain ⟨cur, hcur_fit, hcur_val⟩ := ih (by omega)
      let U1 := U ∪ univ.biUnion fun x => wordSet (cur x)
      have hcur_has : ∀ x i, Has U1 (cur x i) := fun x i =>
        .inr (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))
      have hnext_ex : ∀ x : Fin (2 ^ b),
          ∃ w : Word D k, FitsExt U1 (wordSet w) (12 * k + 2) ∧
            ∀ bg rg, wordZMod w bg rg = whtStage s (by omega) (fun y => wordZMod (cur y) bg rg) x := by
        intro x
        let partner : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
        by_cases hb : x.val.testBit s
        · obtain ⟨w, hwf, hwv⟩ := subWord_fits (U := U1) (cur partner) (cur x)
            (hcur_has partner) (hcur_has x)
          exact ⟨w, hwf, fun bg rg => by simp only [whtStage, hb, ↓reduceIte]; exact hwv bg rg⟩
        · obtain ⟨w, hwf, hwv⟩ := addWord_fits (U := U1) (cur x) (cur partner)
            (hcur_has x) (hcur_has partner)
          exact ⟨w, hwf.mono_len (by omega), fun bg rg => by simp only [whtStage, hb, Bool.false_eq_true, ↓reduceIte]; exact hwv bg rg⟩
      choose nxt hnxt_fit hnxt_val using hnext_ex
      have hstep_fit : FitsExt U1 (univ.biUnion fun x => wordSet (nxt x)) (2 ^ b * (12 * k + 2)) :=
        FitsExt.fold_fin (2 ^ b) (fun x => wordSet (nxt x)) (12 * k + 2)
          fun x U' hU' => (hnxt_fit x).mono_base hU'
      refine ⟨nxt, (hcur_fit.trans' hstep_fit).mono_len (le_of_eq (by ring)), fun x bg rg => ?_⟩
      rw [hnxt_val, whtPartial_succ s (by omega)]
      simp only [whtStage, hcur_val]
  exact hstage b le_rfl

/-- Triple XOR count circuit via WHT:
    given Boolean arrays `f, g, h : Fin (2^b) → Table D` in `U`, and `3*b + 1 ≤ k`,
    computes a `k`-bit word whose unsigned value is `∑ a c, [f a ∧ g c ∧ h (a ⊕ c)]`,
    in at most `2^b * (24*k^2 + (36*b + 19)*k + 6*b + 12) + 8` gates. -/
theorem tripleXorCount_fits {D : Type} {b k : ℕ} (hk : 3 * b + 1 ≤ k)
    {U : Finset (Table D)} (f g h : Fin (2 ^ b) → Table D)
    (hf : ∀ x, Has U (f x)) (hg : ∀ x, Has U (g x)) (hh : ∀ x, Has U (h x)) :
    ∃ out : Word D k,
      FitsExt U (wordSet out) (2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) + 8) ∧
      ∀ bg rg, wordNat out bg rg =
        ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b),
          if f a bg rg ∧ g c bg rg ∧ h (xor2 a c) bg rg then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  -- Step 1: Convert `f, g, h` to `k`-bit words using a single shared `constFalse` (2 gates)
  have hcf := FitsExt.constFalse U
  let U0 := U ∪ {constFalse D}
  let toW (arr : Fin (2 ^ b) → Table D) (x : Fin (2 ^ b)) : Word D k :=
    fun i => if i.val = 0 then arr x else constFalse D
  have htoW_has : ∀ arr, (∀ x, Has U (arr x)) → ∀ x i, Has U0 (toW arr x i) := by
    intro arr harr x i; simp only [toW]; split_ifs
    · exact (harr x).mono subset_union_left
    · exact .inr (mem_union_right _ (mem_singleton_self _))
  have htoW_val : ∀ arr x bg rg, wordZMod (toW arr x) bg rg =
      ((if arr x bg rg then (1 : ℤ) else 0) : ZMod (2 ^ k)) := by
    intro arr x bg rg
    have hnat : wordNat (toW arr x) bg rg = if arr x bg rg then 1 else 0 := by
      unfold wordNat
      rw [Finset.sum_eq_single (⟨0, hk1⟩ : Fin k)]
      · simp [toW]
      · intro i _ hi; have hne : i.val ≠ 0 := fun h' => hi (Fin.ext h'); simp [toW, hne, constFalse]
      · intro hm; exact (hm (mem_univ _)).elim
    simp only [wordZMod, hnat]; split_ifs <;> simp
  -- Step 2: Three WHTs on `toW f`, `toW g`, `toW h`
  obtain ⟨wf, hwf_fit, hwf_val⟩ := wht_fits (U := U0) (toW f) (htoW_has f hf)
  let Vf := univ.biUnion fun x => wordSet (wf x)
  obtain ⟨wg, hwg_fit, hwg_val⟩ := wht_fits (U := U0 ∪ Vf) (toW g)
    (fun x i => (htoW_has g hg x i).mono subset_union_left)
  let Vg := univ.biUnion fun x => wordSet (wg x)
  obtain ⟨wh, hwh_fit, hwh_val⟩ := wht_fits (U := (U0 ∪ Vf) ∪ Vg) (toW h)
    (fun x i => (htoW_has h hh x i).mono (subset_union_left.trans subset_union_left))
  let Vh := univ.biUnion fun x => wordSet (wh x)
  have h3wht : FitsExt U0 (Vf ∪ Vg ∪ Vh) (3 * (b * 2 ^ b * (12 * k + 2))) := by
    have h12 := hwf_fit.trans hwg_fit
    have h12' : FitsExt (U0 ∪ (Vf ∪ Vg)) Vh (b * 2 ^ b * (12 * k + 2)) :=
      hwh_fit.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
    exact ((h12.trans h12').mono_target (by intro x hx; simp only [mem_union] at hx ⊢; tauto)).mono_len (le_of_eq (by ring))
  let U1 := U0 ∪ (Vf ∪ Vg ∪ Vh)
  -- Step 3: Pointwise triple products `p x = wf x * wg x * wh x`
  have hprod_ex : ∀ x : Fin (2 ^ b),
      ∃ p : Word D k, FitsExt U1 (wordSet p) (2 * (k * (12 * k + 4) + 2)) ∧
        ∀ bg rg, wordZMod p bg rg = wordZMod (wf x) bg rg * wordZMod (wg x) bg rg * wordZMod (wh x) bg rg := by
    intro x
    have hfx : ∀ i, Has U1 (wf x i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))))
    have hgx : ∀ i, Has U1 (wg x i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))))
    have hhx : ∀ i, Has U1 (wh x i) := fun i =>
      .inr (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩)))
    obtain ⟨fg, hfg_fit, hfg_val⟩ := mulWord_fits (U := U1) (wf x) (wg x) hfx hgx
    obtain ⟨fgh, hfgh_fit, hfgh_val⟩ := mulWord_fits (U := U1 ∪ wordSet fg) fg (wh x)
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      (fun i => (hhx i).mono subset_union_left)
    exact ⟨fgh, (hfg_fit.trans' hfgh_fit).mono_len (by omega), fun bg rg => by rw [hfgh_val, hfg_val]⟩
  choose prod hprod_fit hprod_val using hprod_ex
  have hall_prod : FitsExt U1 (univ.biUnion fun x => wordSet (prod x))
      (2 ^ b * (2 * (k * (12 * k + 4) + 2))) :=
    FitsExt.fold_fin (2 ^ b) (fun x => wordSet (prod x)) (2 * (k * (12 * k + 4) + 2))
      fun x U' hU' => (hprod_fit x).mono_base hU'
  let Vp := univ.biUnion fun x => wordSet (prod x)
  let U2 := U1 ∪ Vp
  -- Step 4: Sum all `2^b` triple products in `ZMod (2^k)`
  have hsum_prefix : ∀ (m : ℕ) (hm : m ≤ 2 ^ b),
      ∃ acc : Word D k, FitsExt U2 (wordSet acc) (m * (11 * k + 2) + 2) ∧
        ∀ bg rg, wordZMod acc bg rg = ∑ i : Fin m, wordZMod (prod ⟨i.val, by omega⟩) bg rg := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨z, hzf, hzv⟩ := zeroWord_fits k U2
      exact ⟨z, hzf.mono_len (by omega), fun bg rg => by simp [wordZMod, hzv]⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, hacc_fit, hacc_val⟩ := ih (by omega)
      obtain ⟨acc', hadd_fit, hadd_val⟩ := addWord_fits (U := U2 ∪ wordSet acc) acc (prod ⟨m, by omega⟩)
        (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
        (fun i => .inr (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨⟨m, by omega⟩, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))))
      refine ⟨acc', (hacc_fit.trans' hadd_fit).mono_len (by ring_nf; omega), fun bg rg => ?_⟩
      rw [hadd_val, hacc_val, Fin.sum_univ_castSucc]; rfl
  obtain ⟨tot, htot_fit, htot_val⟩ := hsum_prefix (2 ^ b) le_rfl
  -- Step 5: Right shift by `b` bits (2 gates)
  obtain ⟨out, hshr_fit, hshr_val⟩ := shrWord_fits (U := U2 ∪ wordSet tot) tot
    (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))) b
  have hfull_fit : FitsExt U (wordSet out)
      (2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) + 8) := by
    have htail : FitsExt (U0 ∪ ((Vf ∪ Vg ∪ Vh) ∪ Vp)) (wordSet out) (2 ^ b * (11 * k + 2) + 2 + 2) :=
      (htot_fit.trans' hshr_fit).mono_base (by intro x hx; simp only [U2, U1, mem_union] at hx ⊢; tauto)
    have h1 := hcf.trans' ((h3wht.trans hall_prod).trans' htail)
    refine h1.mono_len ?_
    have heq : 2 + (3 * (b * 2 ^ b * (12 * k + 2)) + 2 ^ b * (2 * (k * (12 * k + 4) + 2)) +
        (2 ^ b * (11 * k + 2) + 2 + 2)) =
        2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 6) + 6 := by ring
    rw [heq]
    have hle : 2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 6) ≤
        2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨out, hfull_fit, fun bg rg => ?_⟩
  -- Prove exact integer equality via `whtInt_triple_sum` and `2^b * count < 2^k`
  let fi : Fin (2 ^ b) → ℤ := fun x => if f x bg rg then 1 else 0
  let gi : Fin (2 ^ b) → ℤ := fun x => if g x bg rg then 1 else 0
  let hi : Fin (2 ^ b) → ℤ := fun x => if h x bg rg then 1 else 0
  let cnt : ℕ := ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b),
    if f a bg rg ∧ g c bg rg ∧ h (xor2 a c) bg rg then 1 else 0
  have hcnt_le : cnt ≤ 2 ^ b * 2 ^ b := by
    calc cnt ≤ ∑ _a : Fin (2 ^ b), ∑ _c : Fin (2 ^ b), (1 : ℕ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by split_ifs <;> omega
      _ = 2 ^ b * 2 ^ b := by simp
  have hmul_lt : 2 ^ b * cnt < 2 ^ k := by
    calc 2 ^ b * cnt ≤ 2 ^ b * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_left _ hcnt_le
      _ = 2 ^ (3 * b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htot_zmod : wordZMod tot bg rg = ((2 ^ b * cnt : ℕ) : ZMod (2 ^ k)) := by
    rw [htot_val]
    have hfi : (fun y => if f y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (fi y : ZMod (2 ^ k)) := funext fun y => by simp only [fi]; split_ifs <;> simp
    have hgi : (fun y => if g y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (gi y : ZMod (2 ^ k)) := funext fun y => by simp only [gi]; split_ifs <;> simp
    have hhi : (fun y => if h y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (hi y : ZMod (2 ^ k)) := funext fun y => by simp only [hi]; split_ifs <;> simp
    have hconv : ∑ i : Fin (2 ^ b), wordZMod (prod i) bg rg =
        ((∑ x : Fin (2 ^ b), whtInt fi x * whtInt gi x * whtInt hi x : ℤ) : ZMod (2 ^ k)) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hprod_val, hwf_val, hwg_val, hwh_val]
      simp only [htoW_val, Int.cast_mul, hfi, hgi, hhi]
      rw [whtPartial_full fi, whtPartial_full gi, whtPartial_full hi]
    rw [hconv, whtInt_triple_sum]
    have hcnt_int : (∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), fi a * gi c * hi (xor2 a c)) = (cnt : ℤ) := by
      simp only [cnt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [fi, gi, hi]
      by_cases h1 : f a bg rg <;> by_cases h2 : g c bg rg <;> by_cases h3 : h (xor2 a c) bg rg <;>
        simp [h1, h2, h3]
    rw [hcnt_int]; push_cast; rfl
  have htot_nat : wordNat tot bg rg = 2 ^ b * cnt := by
    have hlt1 := wordNat_lt tot bg rg
    have hmod : wordNat tot bg rg % 2 ^ k = (2 ^ b * cnt) % 2 ^ k := by
      have := congrArg ZMod.val htot_zmod
      simpa only [wordZMod, ZMod.val_natCast] using this
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hmul_lt] at hmod
  rw [hshr_val, htot_nat, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ b)]

/-! ### 4.4 Finite-Field Square Ordering, Quadtree Decomposition & `cheapCells` -/

private theorem bitsToFin_testBit (n : ℕ) (w : Fin n → ZMod 2) (k : ℕ) :
    (∑ j : Fin n, if w j = 1 then 2 ^ j.val else 0).testBit k =
    if h : k < n then decide (w ⟨k, h⟩ = 1) else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : (∑ j : Fin n, if w j.castSucc = 1 then 2 ^ j.val else 0) < 2 ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ n' ihn =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ihn (fun j => w j.castSucc)
        have h2 : (if w (Fin.last n').castSucc = 1 then 2 ^ n' else 0) ≤ 2 ^ n' := by
          split_ifs <;> omega
        have hpow : 2 ^ (n' + 1) = 2 ^ n' + 2 ^ n' := by ring
        rw [hpow]; omega
    by_cases hkn : k < n
    · rw [dite_eq_left (by omega : k < n + 1)]
      by_cases hlast : w (Fin.last n) = 1
      · rw [ite_eq_left hlast]
        have hbit_add : ∀ a : ℕ, (a + 2 ^ n).testBit k = a.testBit k := by
          intro a
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdvd : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 hkn.le
          have hq : (a + 2 ^ n) / 2 ^ k = a / 2 ^ k + 2 ^ (n - k) := by
            rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hkn.le (by norm_num)]
          have hev : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
          rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, add_zero, Nat.mod_mod]
        rw [hbit_add, ih, dite_eq_left hkn]; rfl
      · rw [ite_eq_right hlast, add_zero, ih, dite_eq_left hkn]; rfl
    · by_cases hkeq : k = n
      · subst hkeq
        rw [dite_eq_left (Nat.lt_succ_self k)]
        have hlast_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast_eq]
        by_cases hlast : w (Fin.last k) = 1
        · rw [ite_eq_left hlast, Nat.testBit_eq_decide_div_mod_eq,
            Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, decide_eq_true hlast]
          decide
        · rw [ite_eq_right hlast, add_zero, Nat.testBit_lt_two_pow hlt, decide_eq_false hlast]
      · rw [dite_eq_right (by omega : ¬ k < n + 1)]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        have htot : (∑ j : Fin n, if w j.castSucc = 1 then 2 ^ j.val else 0) +
            (if w (Fin.last n) = 1 then 2 ^ n else 0) < 2 ^ k := by
          have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          split_ifs <;> omega
        exact Nat.testBit_lt_two_pow htot

/-- Binary encoding `(Fin b → ZMod 2) ≃ Fin (2^b)` sending addition in `ZMod 2` to bitwise `xor2`. -/
private def bitsToFin (b : ℕ) : (Fin b → ZMod 2) ≃ Fin (2 ^ b) where
  toFun v := ⟨∑ i : Fin b, if v i = 1 then 2 ^ i.val else 0, by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (fun i => v i.castSucc)
      have h2 : (if v (Fin.last b) = 1 then 2 ^ b else 0) ≤ 2 ^ b := by split_ifs <;> omega
      have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
      rw [hpow]; omega⟩
  invFun x i := if x.val.testBit i.val then 1 else 0
  left_inv v := by
    funext i; dsimp only
    rw [bitsToFin_testBit b v i.val, dite_eq_left i.isLt]
    have hdec : ∀ x : ZMod 2, (if decide (x = 1) = true then (1 : ZMod 2) else 0) = x := by decide
    exact hdec (v i)
  right_inv x := by
    apply Fin.ext; dsimp only
    apply Nat.eq_of_testBit_eq
    intro k
    rw [bitsToFin_testBit]
    by_cases hkb : k < b
    · rw [dite_eq_left hkb]; cases hx : x.val.testBit k <;> simp
    · rw [dite_eq_right hkb]
      have hlt : x.val < 2 ^ k := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]

private theorem bitsToFin_add {b : ℕ} (u v : Fin b → ZMod 2) :
    bitsToFin b (u + v) = xor2 (bitsToFin b u) (bitsToFin b v) := by
  apply (bitsToFin b).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  have hu : (bitsToFin b u).val.testBit i.val = decide (u i = 1) := by
    change (∑ j : Fin b, if u j = 1 then 2 ^ j.val else 0).testBit i.val = _
    rw [bitsToFin_testBit, dite_eq_left i.isLt]
  have hv : (bitsToFin b v).val.testBit i.val = decide (v i = 1) := by
    change (∑ j : Fin b, if v j = 1 then 2 ^ j.val else 0).testBit i.val = _
    rw [bitsToFin_testBit, dite_eq_left i.isLt]
  change (u i + v i : ZMod 2) = if ((xor2 (bitsToFin b u) (bitsToFin b v)).val).testBit i.val then 1 else 0
  rw [xor2_val, Nat.testBit_xor, hu, hv]
  have hdec : ∀ a c : ZMod 2, a + c = if (decide (a = 1) ^^ decide (c = 1)) = true then 1 else 0 := by decide
  exact hdec (u i) (v i)

private theorem bitsToFin_zero (b : ℕ) : (bitsToFin b 0).val = 0 := by
  simp [bitsToFin]

/-- Finite-field structure on `Fin (4^j)` (for `j ≥ 1`) via `GaloisField 2 (2 * j)`:
    provides a bijection `toFin : GaloisField 2 (2*j) ≃ Fin (4^j)` respecting XOR,
    a multiplicative generator `γ`, and the finite-field square ordering `Fin (4^j * 4^j) ≃ Fin (4^j) × Fin (4^j)`. -/
structure FFSquare (j : ℕ) where
  mulγ : Fin (4 ^ j) → Fin (4 ^ j)
  order : Fin (4 ^ j * 4 ^ j) ≃ Fin (4 ^ j) × Fin (4 ^ j)
  mulγ_xor : ∀ a b, mulγ (xorFin a b) = xorFin (mulγ a) (mulγ b)
  run_step : ∀ (p : Fin (4 ^ j * 4 ^ j))
    (hp : p.val < 4 ^ j * (4 ^ j - 1)),
    p.val % (4 ^ j - 1) + 1 < 4 ^ j - 1 →
    order ⟨p.val + 1, by
      have h4pos : 0 < 4 ^ j := by positivity
      have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = 4 ^ j * 4 ^ j := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h4pos]
      omega⟩ = (mulγ (order p).1, mulγ (order p).2)
  mod3_of_fst : ∃ f3 : Fin (4 ^ j) → Fin 3, ∀ p : Fin (4 ^ j * 4 ^ j),
    p.val < 4 ^ j * (4 ^ j - 1) → (f3 (order p).1).val = p.val % 3
  run_end_of_fst : ∃ isEnd : Fin (4 ^ j) → Bool, ∀ p : Fin (4 ^ j * 4 ^ j),
    p.val < 4 ^ j * (4 ^ j - 1) →
    (isEnd (order p).1 = true ↔ p.val % (4 ^ j - 1) + 1 = 4 ^ j - 1)
  zero_row_iff : ∀ p : Fin (4 ^ j * 4 ^ j),
    (order p).1.val = 0 ↔ 4 ^ j * (4 ^ j - 1) ≤ p.val

/-- Existence of the finite-field square ordering for every `j ≥ 1`. -/
theorem exists_ffSquare {j : ℕ} (hj : 1 ≤ j) : Nonempty (FFSquare j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (2 * j)
  have : Fintype F := Fintype.ofFinite F
  have h2j_ne : 2 * j ≠ 0 := by omega
  have hcardF : Fintype.card F = 2 ^ (2 * j) :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card 2 (2 * j) h2j_ne)
  have hcardF4 : Fintype.card F = 4 ^ j := by rw [hcardF, ← four_pow_eq_two_pow]
  have hfr : Module.finrank (ZMod 2) F = 2 * j := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcardF] at h1
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm
  let B := (Module.finBasis (ZMod 2) F).reindex (finCongr hfr)
  let eAdd : F ≃+ (Fin (2 * j) → ZMod 2) := B.equivFun
  let eFin2 : Fin (2 ^ (2 * j)) ≃ Fin (4 ^ j) := finCongr (four_pow_eq_two_pow j).symm
  let eF : F ≃ Fin (4 ^ j) := eAdd.toEquiv.trans ((bitsToFin (2 * j)).trans eFin2)
  have heF_zero : (eF 0).val = 0 := by
    simp only [eF, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      map_zero, eFin2, finCongr_apply, Fin.val_cast, bitsToFin_zero]
  have heF_add : ∀ x y : F, eF (x + y) = xorFin (eF x) (eF y) := by
    intro x y
    apply Fin.ext
    simp only [eF, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      map_add, bitsToFin_add, eFin2, finCongr_apply, Fin.val_cast, xor2_val, xorFin_val]
  -- Multiplicative generator `γ` of `Fˣ`
  have hcardU : Fintype.card Fˣ = 4 ^ j - 1 := by
    rw [Fintype.card_units, hcardF4]
  have h4j_ge : 4 ≤ 4 ^ j := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hm_pos : 0 < 4 ^ j - 1 := by omega
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf γ = 4 ^ j - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hγ
  -- Bijection `powEquiv : Fin (4^j - 1) ≃ Fˣ` given by `i ↦ γ ^ i`
  have hpow_inj : Function.Injective (fun i : Fin (4 ^ j - 1) => γ ^ i.val) := by
    intro i₁ i₂ heq
    have hmod : i₁.val ≡ i₂.val [MOD orderOf γ] := pow_eq_pow_iff_modEq.mp heq
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact Fin.ext hmod
  let powEquiv : Fin (4 ^ j - 1) ≃ Fˣ :=
    Equiv.ofBijective (fun i : Fin (4 ^ j - 1) => γ ^ i.val)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpow_inj, by rw [Fintype.card_fin, hcardU]⟩)
  -- `mulγ : Fin (4^j) → Fin (4^j)`
  let mulγ : Fin (4 ^ j) → Fin (4 ^ j) := fun a => eF ((γ : F) * eF.symm a)
  have hmulγ_xor : ∀ a b, mulγ (xorFin a b) = xorFin (mulγ a) (mulγ b) := by
    intro a b
    have h1 : eF.symm (xorFin a b) = eF.symm a + eF.symm b := by
      apply eF.injective; rw [Equiv.apply_symm_apply, heF_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [mulγ, h1, mul_add, heF_add]
  -- Construct `order : Fin (4^j * 4^j) ≃ Fin (4^j) × Fin (4^j)`
  let L := 4 ^ j
  let M := 4 ^ j - 1
  have hLM : L * M + L = L * L := by
    have : M + 1 = L := by omega
    calc L * M + L = L * (M + 1) := by ring
      _ = L * L := by rw [this]
  let toPair (p : Fin (L * L)) : Fin L × Fin L :=
    if h : p.val < L * M then
      let z : F := eF.symm ⟨p.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h⟩
      let g : F := (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)
      (eF g, eF (z * g))
    else
      (⟨0, by positivity⟩, ⟨p.val - L * M, by omega⟩)
  have htoPair_inj : Function.Injective toPair := by
    intro p₁ p₂ heq
    by_cases h1 : p₁.val < L * M <;> by_cases h2 : p₂.val < L * M
    · simp only [toPair, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at heq
      have hg_eq : (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) =
          (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) := eF.injective heq.1
      have hg_u : powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ =
          powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ := Units.ext hg_eq
      have hmod : p₁.val % M = p₂.val % M := congrArg Fin.val (powEquiv.injective hg_u)
      have hzg : eF.symm ⟨p₁.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h1⟩ *
            (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) =
          eF.symm ⟨p₂.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h2⟩ *
            (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) := eF.injective heq.2
      rw [hg_eq] at hzg
      have hz_eq := mul_right_cancel₀ (Units.ne_zero _) hzg
      have hdiv : p₁.val / M = p₂.val / M := congrArg Fin.val (eF.symm.injective hz_eq)
      apply Fin.ext
      have d1 := Nat.div_add_mod p₁.val M
      have d2 := Nat.div_add_mod p₂.val M
      rw [hdiv, hmod] at d1; linarith
    · simp only [toPair, dite_eq_left h1, dite_eq_right h2, Prod.mk.injEq] at heq
      have h0 : (eF (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F)).val = 0 := congrArg Fin.val heq.1
      have h0' : (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
        eF.injective (Fin.ext (h0.trans heF_zero.symm))
      exact (Units.ne_zero _ h0').elim
    · simp only [toPair, dite_eq_right h1, dite_eq_left h2, Prod.mk.injEq] at heq
      have h0 : (eF (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F)).val = 0 := (congrArg Fin.val heq.1).symm
      have h0' : (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
        eF.injective (Fin.ext (h0.trans heF_zero.symm))
      exact (Units.ne_zero _ h0').elim
    · simp only [toPair, dite_eq_right h1, dite_eq_right h2, Prod.mk.injEq] at heq
      have hv := congrArg Fin.val heq.2; dsimp only at hv
      exact Fin.ext (by omega)
  let order : Fin (L * L) ≃ Fin L × Fin L :=
    Equiv.ofBijective toPair ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoPair_inj, by simp⟩)
  have h3dvd : 3 ∣ M := by
    have h4mod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ]; omega
    have := h4mod j; dsimp only [M]; omega
  refine ⟨⟨mulγ, order, hmulγ_xor, ?_, ?_, ?_, ?_⟩⟩
  · -- `run_step`
    intro p hp hmod
    have hpL : p.val < L * M := hp
    have hp1 : p.val + 1 < L * M := by
      have hd := Nat.div_add_mod p.val M
      have hq : p.val / M < L := (Nat.div_lt_iff_lt_mul hm_pos).mpr hpL
      have hle : (p.val / M + 1) * M ≤ L * M := Nat.mul_le_mul_right M (by omega)
      nlinarith
    have hdiv1 : (p.val + 1) / M = p.val / M := by
      have hd := Nat.div_add_mod p.val M
      have h1 : (p.val / M) * M ≤ p.val + 1 := by
        have := Nat.div_mul_le_self p.val M; omega
      have h2 : p.val + 1 < (p.val / M + 1) * M := by nlinarith
      have hge := (Nat.le_div_iff_mul_le hm_pos).mpr h1
      have hlt := (Nat.div_lt_iff_lt_mul hm_pos).mpr h2
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
    have hmod1 : (p.val + 1) % M = p.val % M + 1 := by
      have hd := Nat.div_add_mod p.val M
      have hd1 := Nat.div_add_mod (p.val + 1) M
      rw [hdiv1] at hd1; linarith
    change toPair ⟨p.val + 1, _⟩ = (mulγ (toPair p).1, mulγ (toPair p).2)
    simp only [toPair, dite_eq_left hpL, dite_eq_left hp1, mulγ, Equiv.symm_apply_apply]
    have hpow1 : (powEquiv ⟨(p.val + 1) % M, Nat.mod_lt _ hm_pos⟩ : F) =
        (γ : F) * (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      simp only [powEquiv, Equiv.ofBijective_apply, hmod1, pow_succ', Units.val_mul]
    have hzeq : (⟨(p.val + 1) / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr hp1⟩ : Fin L) =
        ⟨p.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr hpL⟩ := Fin.ext hdiv1
    refine Prod.ext ?_ ?_
    · rw [hpow1]
    · rw [hpow1, hzeq]; congr 1; ring
  · -- `mod3_of_fst`
    let f3 : Fin L → Fin 3 := fun a =>
      if h : eF.symm a ≠ 0 then ⟨(powEquiv.symm (Units.mk0 _ h)).val % 3, Nat.mod_lt _ (by norm_num)⟩
      else 0
    refine ⟨f3, fun p hp => ?_⟩
    have hpL : p.val < L * M := hp
    have hfst : (order p).1 = eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      change (toPair p).1 = _; simp only [toPair, dite_eq_left hpL]
    rw [hfst]
    have hne : eF.symm (eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)) ≠ 0 := by
      rw [Equiv.symm_apply_apply]; exact Units.ne_zero _
    simp only [f3, dite_eq_left hne]
    have hu : Units.mk0 _ hne = powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ := by
      apply Units.ext; simp
    rw [hu, Equiv.symm_apply_apply]
    dsimp only
    obtain ⟨q3, hq3⟩ := h3dvd
    have hd := Nat.div_add_mod p.val M
    have h3 : p.val = 3 * (q3 * (p.val / M)) + p.val % M := by
      calc p.val = M * (p.val / M) + p.val % M := hd.symm
        _ = 3 * (q3 * (p.val / M)) + p.val % M := by rw [hq3, mul_assoc]
    conv_rhs => rw [h3, Nat.mul_add_mod]
  · -- `run_end_of_fst`
    let isEnd : Fin L → Bool := fun a =>
      if h : eF.symm a ≠ 0 then decide ((powEquiv.symm (Units.mk0 _ h)).val + 1 = M) else false
    refine ⟨isEnd, fun p hp => ?_⟩
    have hpL : p.val < L * M := hp
    have hfst : (order p).1 = eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      change (toPair p).1 = _; simp only [toPair, dite_eq_left hpL]
    rw [hfst]
    have hne : eF.symm (eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)) ≠ 0 := by
      rw [Equiv.symm_apply_apply]; exact Units.ne_zero _
    simp only [isEnd, dite_eq_left hne]
    have hu : Units.mk0 _ hne = powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ := by
      apply Units.ext; simp
    rw [hu, Equiv.symm_apply_apply]
    simp; rfl
  · -- `zero_row_iff`
    intro p
    change (toPair p).1.val = 0 ↔ L * M ≤ p.val
    by_cases hp : p.val < L * M
    · simp only [toPair, dite_eq_left hp]
      constructor
      · intro h0
        have h0' : (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
          eF.injective (Fin.ext (h0.trans heF_zero.symm))
        exact (Units.ne_zero _ h0').elim
      · intro hge; omega
    · simp only [toPair, dite_eq_right hp]
      exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- Recursive base-16 quadtree bijection `Fin (4^m * 4^m) ≃ Grid m`. -/
def quadOrder : (m : ℕ) → Fin (4 ^ m * 4 ^ m) ≃ Grid m
  | 0 =>
    { toFun := fun _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
      invFun := fun _ => ⟨0, by norm_num⟩
      left_inv := fun p => Fin.ext (by omega)
      right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) }
  | m + 1 =>
    let ih := quadOrder m
    let S := 4 ^ m * 4 ^ m
    have hS_pos : 0 < S := by positivity
    have h16 : 4 ^ (m + 1) * 4 ^ (m + 1) = 16 * S := by dsimp only [S]; ring
      { toFun := fun p =>
          let q := p.val / S
          let rem := p.val % S
          let (ax, ay) := ih ⟨rem, Nat.mod_lt _ hS_pos⟩
          (⟨(q / 4) * 4 ^ m + ax.val, by
            have hplt : p.val < 16 * S := p.isLt.trans_eq h16
            have hq16 : q < 16 := (Nat.div_lt_iff_lt_mul hS_pos).mpr (by linarith)
            have hq4 : q / 4 < 4 := by omega
            have hax := ax.isLt; rw [pow_succ']; nlinarith⟩,
           ⟨(q % 4) * 4 ^ m + ay.val, by
            have hay := ay.isLt; have hm4 : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
            rw [pow_succ']; nlinarith⟩)
        invFun := fun ⟨x, y⟩ =>
          let qx := x.val / 4 ^ m
          let qy := y.val / 4 ^ m
          let rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                              ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
          ⟨(4 * qx + qy) * S + rem.val, by
            have hxlt : x.val < 4 * 4 ^ m := x.isLt.trans_eq (pow_succ' 4 m)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqx : qx < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hxlt
            have hqy : qy < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have h4' : 4 * qx + qy + 1 ≤ 16 := by omega
            have hremS : rem.val < S := rem.isLt
            rw [h16]; nlinarith⟩
        left_inv := fun p => by
          apply Fin.ext; dsimp only
          have hplt : p.val < 16 * S := p.isLt.trans_eq h16
          have hq16 : p.val / S < 16 := (Nat.div_lt_iff_lt_mul hS_pos).mpr hplt
          have hax := (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.isLt
          have hay := (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.isLt
          have h4m : 0 < 4 ^ m := by positivity
          have hxdiv : ((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) / 4 ^ m = p.val / S / 4 := by
            rw [mul_comm (p.val / S / 4), Nat.mul_add_div h4m, Nat.div_eq_of_lt hax, add_zero]
          have hydiv : ((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) / 4 ^ m = p.val / S % 4 := by
            rw [mul_comm (p.val / S % 4), Nat.mul_add_div h4m, Nat.div_eq_of_lt hay, add_zero]
          have hxmod : ((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m =
              (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hax]
          have hymod : ((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m =
              (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hay]
          have hrem_inv : (ih.symm
              (⟨((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩,
               ⟨((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩)).val = p.val % S := by
            have hpair : ((⟨((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩,
                ⟨((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩) : Grid m) = ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩ :=
              Prod.ext (Fin.ext hxmod) (Fin.ext hymod)
            rw [hpair, Equiv.symm_apply_apply]
          rw [hxdiv, hydiv, hrem_inv]
          have hdm4 := Nat.div_add_mod (p.val / S) 4
          have hdmS := Nat.div_add_mod p.val S
          nlinarith
        right_inv := fun ⟨x, y⟩ => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · set rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                                ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqy : y.val / 4 ^ m < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have hqdiv : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) / S =
                4 * (x.val / 4 ^ m) + y.val / 4 ^ m := by
              rw [mul_comm _ S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt rem.isLt, add_zero]
            have hqmod : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S = rem.val := by
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rem.isLt]
            have hrem_eq : (⟨((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S,
                Nat.mod_lt _ hS_pos⟩ : Fin S) = rem := Fin.ext hqmod
            rw [hqdiv, hrem_eq, Equiv.apply_symm_apply]
            dsimp only
            have hxdiv4 : (4 * (x.val / 4 ^ m) + y.val / 4 ^ m) / 4 = x.val / 4 ^ m := by
              rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hqy, add_zero]
            rw [hxdiv4, mul_comm, Nat.div_add_mod]
          · set rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                                ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqy : y.val / 4 ^ m < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have hqdiv : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) / S =
                4 * (x.val / 4 ^ m) + y.val / 4 ^ m := by
              rw [mul_comm _ S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt rem.isLt, add_zero]
            have hqmod : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S = rem.val := by
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rem.isLt]
            have hrem_eq : (⟨((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S,
                Nat.mod_lt _ hS_pos⟩ : Fin S) = rem := Fin.ext hqmod
            rw [hqdiv, hrem_eq, Equiv.apply_symm_apply]
            dsimp only
            have hymod4 : (4 * (x.val / 4 ^ m) + y.val / 4 ^ m) % 4 = y.val / 4 ^ m := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqy]
            rw [hymod4, mul_comm, Nat.div_add_mod] }

/-- Aligned square decomposition property of `quadOrder`:
    for `j ≤ m` and `q < 16^(m - j)` and `rem < 16^j`, the high bits `(hx, hy) = quadOrder (m - j) q`
    are fixed and the low `2*j` bits are `quadOrder j rem`. -/
theorem quadOrder_aligned (m j : ℕ) (hj : j ≤ m)
    (q : Fin (4 ^ (m - j) * 4 ^ (m - j))) (rem : Fin (4 ^ j * 4 ^ j)) :
    let hx := (quadOrder (m - j) q).1.val
    let hy := (quadOrder (m - j) q).2.val
    let ax := (quadOrder j rem).1.val
    let ay := (quadOrder j rem).2.val
    have hmul : 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j) = 4 ^ m * 4 ^ m := by
      have : m - j + j = m := Nat.sub_add_cancel hj
      calc 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j)
          = (4 ^ (m - j) * 4 ^ j) * (4 ^ (m - j) * 4 ^ j) := by ring
        _ = 4 ^ (m - j + j) * 4 ^ (m - j + j) := by rw [← pow_add]
        _ = 4 ^ m * 4 ^ m := by rw [this]
    have hlt : q.val * (4 ^ j * 4 ^ j) + rem.val < 4 ^ m * 4 ^ m := by
      have hq := q.isLt; have hr := rem.isLt; nlinarith
    (quadOrder m ⟨q.val * (4 ^ j * 4 ^ j) + rem.val, hlt⟩).1.val = hx * 4 ^ j + ax ∧
    (quadOrder m ⟨q.val * (4 ^ j * 4 ^ j) + rem.val, hlt⟩).2.val = hy * 4 ^ j + ay := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [quadOrder]
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm
      have hq1 : 4 ^ (m + 1 - (m + 1)) * 4 ^ (m + 1 - (m + 1)) = 1 := by simp
      have hq0 : q.val = 0 := by have := q.isLt; omega
      have hsub0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
      have hzero : (quadOrder (m + 1 - (m + 1)) q).1.val = 0 ∧ (quadOrder (m + 1 - (m + 1)) q).2.val = 0 := by
        have : ∀ (k : ℕ) (hk : k = 0) (x : Fin (4 ^ k * 4 ^ k)), (quadOrder k x).1.val = 0 ∧ (quadOrder k x).2.val = 0 := by
          intro k hk x; subst hk; exact ⟨by simp [quadOrder], by simp [quadOrder]⟩
        exact this _ hsub0 q
      have harg : (⟨q.val * (4 ^ (m + 1) * 4 ^ (m + 1)) + rem.val, by
          have := rem.isLt; rw [hq0, zero_mul, zero_add]; exact this⟩ : Fin (4 ^ (m + 1) * 4 ^ (m + 1))) = rem :=
        Fin.ext (by simp [hq0])
      dsimp only
      rw [hzero.1, hzero.2, zero_mul, zero_add, harg]
      exact ⟨rfl, by simp⟩
    · have hjle : j ≤ m := by omega
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      let S := 4 ^ m * 4 ^ m
      let Sj := 4 ^ j * 4 ^ j
      let S1 := 4 ^ (m - j) * 4 ^ (m - j)
      have hS_eq : S = S1 * Sj := by
        dsimp only [S, S1, Sj]
        have : m - j + j = m := Nat.sub_add_cancel hjle
        calc 4 ^ m * 4 ^ m = 4 ^ (m - j + j) * 4 ^ (m - j + j) := by rw [this]
          _ = (4 ^ (m - j) * 4 ^ j) * (4 ^ (m - j) * 4 ^ j) := by rw [pow_add]
          _ = 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j) := by ring
      have hS_pos : 0 < S := by positivity
      have hS1_pos : 0 < S1 := by positivity
      have hSj_pos : 0 < Sj := by positivity
      let q_hi := q.val / S1
      let q_lo : Fin S1 := ⟨q.val % S1, Nat.mod_lt _ hS1_pos⟩
      have hq_eq : q.val = S1 * q_hi + q_lo.val := (Nat.div_add_mod q.val S1).symm
      have hdiv : (q.val * Sj + rem.val) / S = q_hi := by
        have h1 : q_hi * S ≤ q.val * Sj + rem.val := by
          rw [hq_eq, hS_eq]; nlinarith
        have h2 : q.val * Sj + rem.val < (q_hi + 1) * S := by
          have hr : rem.val < Sj := rem.isLt
          have hql : q_lo.val + 1 ≤ S1 := q_lo.isLt
          rw [hq_eq, hS_eq]; nlinarith
        have hge := (Nat.le_div_iff_mul_le hS_pos).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul hS_pos).mpr h2
        omega
      have hmod : (q.val * Sj + rem.val) % S = q_lo.val * Sj + rem.val := by
        have hdm := Nat.div_add_mod (q.val * Sj + rem.val) S
        rw [hdiv] at hdm
        have hSq : S * q_hi = S1 * Sj * q_hi := by rw [hS_eq]
        have hqmul : q.val * Sj = (S1 * q_hi + q_lo.val) * Sj := by rw [hq_eq]
        nlinarith
      have hih := ih j hjle q_lo rem
      dsimp only at hih
      have hq_quad : (quadOrder (m + 1 - j) q).1.val = (q_hi / 4) * 4 ^ (m - j) + (quadOrder (m - j) q_lo).1.val ∧
          (quadOrder (m + 1 - j) q).2.val = (q_hi % 4) * 4 ^ (m - j) + (quadOrder (m - j) q_lo).2.val := by
        have hcast : ∀ (n : ℕ) (hn : n = (m - j) + 1) (x : Fin (4 ^ n * 4 ^ n)),
            (quadOrder n x).1.val = ((x.val / S1) / 4) * 4 ^ (m - j) + (quadOrder (m - j) ⟨x.val % S1, Nat.mod_lt _ hS1_pos⟩).1.val ∧
            (quadOrder n x).2.val = ((x.val / S1) % 4) * 4 ^ (m - j) + (quadOrder (m - j) ⟨x.val % S1, Nat.mod_lt _ hS1_pos⟩).2.val := by
          intro n hn x; subst hn; exact ⟨by simp [quadOrder, S1], by simp [quadOrder, S1]⟩
        exact hcast (m + 1 - j) hsub q
      have hpow_m : 4 ^ m = 4 ^ (m - j) * 4 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      dsimp only [quadOrder, Equiv.coe_fn_mk]
      have hrem_eq : (⟨(q.val * Sj + rem.val) % S, Nat.mod_lt _ hS_pos⟩ : Fin S) =
          ⟨q_lo.val * Sj + rem.val, by
            have hql : q_lo.val + 1 ≤ S1 := q_lo.isLt
            have hr : rem.val < Sj := rem.isLt
            rw [hS_eq]; nlinarith⟩ := Fin.ext hmod
      rw [hdiv, hrem_eq, hih.1, hih.2, hq_quad.1, hq_quad.2, hpow_m]
      exact ⟨by ring, by ring⟩

/-- XOR of high-and-low split coordinates equals high-XOR concatenated with low-XOR! -/
theorem xorFin_aligned (m j : ℕ) (hj : j ≤ m)
    (hx hy : Fin (4 ^ (m - j))) (ax ay : Fin (4 ^ j)) :
    let x : Fin (4 ^ m) := ⟨hx.val * 4 ^ j + ax.val, by
      have := hx.isLt; have := ax.isLt
      have : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
      nlinarith⟩
    let y : Fin (4 ^ m) := ⟨hy.val * 4 ^ j + ay.val, by
      have := hy.isLt; have := ay.isLt
      have : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
      nlinarith⟩
    (xorFin x y).val = (xorFin hx hy).val * 4 ^ j + (xorFin ax ay).val := by
  dsimp only [xorFin_val]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  have hshift : ∀ a b : ℕ, b < 2 ^ (2 * j) →
      (a * 4 ^ j + b).testBit k = if k < 2 * j then b.testBit k else a.testBit (k - 2 * j) := by
    intro a b hb
    rw [four_pow_eq_two_pow]
    by_cases hk : k < 2 * j
    · rw [ite_eq_left hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ k ∣ 2 ^ (2 * j) := Nat.pow_dvd_pow 2 hk.le
      have hq : (a * 2 ^ (2 * j) + b) / 2 ^ k = a * 2 ^ (2 * j - k) + b / 2 ^ k := by
        rw [Nat.add_comm, Nat.add_div_of_dvd_left (dvd_mul_of_dvd_right hdvd a),
          Nat.mul_div_assoc a hdvd, Nat.pow_div hk.le (by norm_num), add_comm]
      have hev : 2 ∣ a * 2 ^ (2 * j - k) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) a
      rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, zero_add, Nat.mod_mod]
    · rw [ite_eq_right hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ (2 * j) * 2 ^ (k - 2 * j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm a (2 ^ (2 * j)),
        Nat.mul_add_div (Nat.two_pow_pos (2 * j)), Nat.div_eq_of_lt hb, add_zero]
  have hax : ax.val < 2 ^ (2 * j) := ax.isLt.trans_eq (four_pow_eq_two_pow j)
  have hay : ay.val < 2 ^ (2 * j) := ay.isLt.trans_eq (four_pow_eq_two_pow j)
  have hxor_lt : ax.val ^^^ ay.val < 2 ^ (2 * j) := Nat.xor_lt_two_pow hax hay
  rw [hshift _ _ hax, hshift _ _ hay, hshift _ _ hxor_lt]
  by_cases hk : k < 2 * j
  · simp [hk, Nat.testBit_xor]
  · simp [hk, Nat.testBit_xor]

/-- Decomposition of any interval `[lo, hi) ⊆ [0, 16^m)` into disjoint aligned quadtree squares
    `(j, q)` with at most 30 squares at each scale `j ≤ m`. -/
theorem interval_quad_decomp : ∀ (m lo hi : ℕ), lo ≤ hi → hi ≤ 4 ^ m * 4 ^ m →
    ∃ sqs : Finset (Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))),
      (∀ s₁ ∈ sqs, ∀ s₂ ∈ sqs, s₁ ≠ s₂ →
        Disjoint (Ico (s₁.2.val * (4 ^ s₁.1.val * 4 ^ s₁.1.val))
                      ((s₁.2.val + 1) * (4 ^ s₁.1.val * 4 ^ s₁.1.val)))
                 (Ico (s₂.2.val * (4 ^ s₂.1.val * 4 ^ s₂.1.val))
                      ((s₂.2.val + 1) * (4 ^ s₂.1.val * 4 ^ s₂.1.val)))) ∧
      (sqs.biUnion fun s => Ico (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val))
                                ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val))) = Ico lo hi ∧
      (∀ j : Fin (m + 1), #{s ∈ sqs | s.1 = j} ≤ 30) := by
  intro m
  induction m with
  | zero =>
    intro lo hi hlo hhi
    by_cases hlt : lo < hi
    · have h0 : lo = 0 := by omega
      have h1 : hi = 1 := by omega
      subst h0; subst h1
      let sq0 : Σ j : Fin 1, Fin (4 ^ (0 - j.val) * 4 ^ (0 - j.val)) := ⟨⟨0, by omega⟩, ⟨0, by norm_num⟩⟩
      refine ⟨{sq0}, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne; rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne; exact (hne rfl).elim
      · simp [sq0]
      · intro j; calc _ ≤ ({sq0} : Finset _).card := card_filter_le _ _
          _ ≤ 30 := by simp
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    intro lo hi hlo hhi
    have h16 : 4 ^ (m + 1) * 4 ^ (m + 1) = 16 * (4 ^ m * 4 ^ m) := by ring
    have hhi16 : hi ≤ 16 * (4 ^ m * 4 ^ m) := by omega
    let liftSq : (Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))) →
        (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
      fun ⟨j, q⟩ => ⟨⟨j.val + 1, by omega⟩, ⟨q.val, by
        have : m + 1 - (j.val + 1) = m - j.val := by omega
        rw [this]; exact q.isLt⟩⟩
    have hlift_inj : Function.Injective liftSq := by
      rintro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ heq
      have hj : j₁ = j₂ := Fin.ext (by have := congrArg (fun s => s.1.val) heq; dsimp only [liftSq] at this; omega)
      subst hj
      have hq : q₁ = q₂ := Fin.ext (by have := congrArg (fun s => s.2.val) heq; exact this)
      rw [hq]
    have hlift_ico : ∀ s,
        Ico ((liftSq s).2.val * (4 ^ (liftSq s).1.val * 4 ^ (liftSq s).1.val))
            (((liftSq s).2.val + 1) * (4 ^ (liftSq s).1.val * 4 ^ (liftSq s).1.val)) =
        Ico (16 * (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val)))
            (16 * ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val))) := by
      intro ⟨j, q⟩; dsimp only [liftSq]
      congr 1 <;> (rw [pow_succ]; ring)
    have hpow0 : 4 ^ (m + 1 - 0) * 4 ^ (m + 1 - 0) = 16 * (4 ^ m * 4 ^ m) := by
      simp only [Nat.sub_zero, pow_succ]; ring
    by_cases hsame : lo / 16 = hi / 16
    · -- Entire interval lies within one block of 16: at most 15 unit squares (j = 0)
      let U : Finset (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
        (Ico lo hi).attach.image fun ⟨x, hx⟩ =>
          ⟨⟨0, by omega⟩, ⟨x, by have := (mem_Ico.mp hx).2; dsimp only; omega⟩⟩
      refine ⟨U, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne
        rcases mem_image.mp h₁ with ⟨⟨x₁, hx₁⟩, _, rfl⟩
        rcases mem_image.mp h₂ with ⟨⟨x₂, hx₂⟩, _, rfl⟩
        have hne' : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
        simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left, mem_singleton]
        exact hne'
      · ext y
        simp only [U, mem_biUnion, mem_image, mem_attach, true_and, Subtype.exists, mem_Ico]
        constructor
        · rintro ⟨_, ⟨x, ⟨hx1, hx2⟩, rfl⟩, hy1, hy2⟩
          simp only [pow_zero, mul_one] at hy1 hy2; omega
        · intro ⟨hy1, hy2⟩
          exact ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, by simp, by simp⟩
      · intro j
        by_cases hj0 : j.val = 0
        · calc #{s ∈ U | s.1 = j} ≤ U.card := card_filter_le _ _
            _ ≤ (Ico lo hi).attach.card := card_image_le
            _ = hi - lo := by rw [card_attach, Nat.card_Ico]
            _ ≤ 30 := by omega
        · have h0 : {s ∈ U | s.1 = j} = ∅ := by
            ext s; simp only [mem_filter, U, mem_image, mem_attach, true_and, Subtype.exists, notMem_empty, iff_false, not_and]
            rintro ⟨x, _, rfl⟩ heq; exact hj0 (congrArg Fin.val heq).symm
          rw [h0, card_empty]; omega
    · -- `lo / 16 < hi / 16`: strip prefix `[lo, lo16)` (≤ 15 unit sqs), suffix `[hi16, hi)` (≤ 15 unit sqs),
      -- and recurse on `[lo_q, hi_q)` at scale `m`.
      let lo_q := (lo + 15) / 16
      let hi_q := hi / 16
      have hlo_q : lo_q ≤ hi_q := by omega
      have hhi_q : hi_q ≤ 4 ^ m * 4 ^ m := by omega
      obtain ⟨sqs₀, hdisj₀, hunion₀, hcnt₀⟩ := ih lo_q hi_q hlo_q hhi_q
      let pre := Ico lo (16 * lo_q)
      let suf := Ico (16 * hi_q) hi
      let U0 : Finset (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
        (pre ∪ suf).attach.image fun ⟨x, hx⟩ =>
          ⟨⟨0, by omega⟩, ⟨x, by
            rcases mem_union.mp hx with h | h <;> (have := (mem_Ico.mp h).2; dsimp only; omega)⟩⟩
      let S_mid := sqs₀.image liftSq
      refine ⟨U0 ∪ S_mid, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne
        have hmid_range : ∀ s ∈ S_mid,
            Ico (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val))
                ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val)) ⊆ Ico (16 * lo_q) (16 * hi_q) := by
          intro s hs
          rcases mem_image.mp hs with ⟨t, ht, rfl⟩
          rw [hlift_ico]
          intro y hy
          have hmem : y / 16 ∈ Ico (t.2.val * (4 ^ t.1.val * 4 ^ t.1.val))
              ((t.2.val + 1) * (4 ^ t.1.val * 4 ^ t.1.val)) := by
            rw [mem_Ico] at hy ⊢; omega
          have hmem' : y / 16 ∈ Ico lo_q hi_q := by
            rw [← hunion₀]; exact mem_biUnion.mpr ⟨t, ht, hmem⟩
          rw [mem_Ico] at hmem' ⊢; omega
        rcases mem_union.mp h₁ with h1U | h1M <;> rcases mem_union.mp h₂ with h2U | h2M
        · rcases mem_image.mp h1U with ⟨⟨x₁, _⟩, _, rfl⟩
          rcases mem_image.mp h2U with ⟨⟨x₂, _⟩, _, rfl⟩
          have hne' : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left, mem_singleton]
          exact hne'
        · rcases mem_image.mp h1U with ⟨⟨x₁, hx₁⟩, _, rfl⟩
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left]
          intro hx1m
          have := mem_Ico.mp (hmid_range s₂ h2M hx1m)
          rcases mem_union.mp hx₁ with h | h <;> (have := mem_Ico.mp h; omega)
        · rcases mem_image.mp h2U with ⟨⟨x₂, hx₂⟩, _, rfl⟩
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_right]
          intro hx2m
          have := mem_Ico.mp (hmid_range s₁ h1M hx2m)
          rcases mem_union.mp hx₂ with h | h <;> (have := mem_Ico.mp h; omega)
        · rcases mem_image.mp h1M with ⟨t₁, ht₁, rfl⟩
          rcases mem_image.mp h2M with ⟨t₂, ht₂, rfl⟩
          have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
          rw [hlift_ico, hlift_ico]
          refine disjoint_left.mpr fun y hy1 hy2 => ?_
          rw [mem_Ico] at hy1 hy2
          exact disjoint_left.mp (hdisj₀ t₁ ht₁ t₂ ht₂ htne)
            (mem_Ico.mpr (by omega) : y / 16 ∈ _) (mem_Ico.mpr (by omega) : y / 16 ∈ _)
      · ext y
        simp only [mem_biUnion, mem_union, mem_Ico]
        constructor
        · rintro ⟨s, hsU | hsM, hy1, hy2⟩
          · rcases mem_image.mp hsU with ⟨⟨x, hx⟩, _, rfl⟩
            simp only [pow_zero, mul_one] at hy1 hy2
            rcases mem_union.mp hx with h | h <;> (have := mem_Ico.mp h; omega)
          · rcases mem_image.mp hsM with ⟨t, ht, rfl⟩
            have hsub : y ∈ Ico (16 * (t.2.val * (4 ^ t.1.val * 4 ^ t.1.val)))
                (16 * ((t.2.val + 1) * (4 ^ t.1.val * 4 ^ t.1.val))) := by
              rw [← hlift_ico]; exact mem_Ico.mpr ⟨hy1, hy2⟩
            have hdiv : y / 16 ∈ Ico lo_q hi_q := by
              rw [← hunion₀]
              exact mem_biUnion.mpr ⟨t, ht, mem_Ico.mpr (by have := mem_Ico.mp hsub; omega)⟩
            have := mem_Ico.mp hdiv; omega
        · intro ⟨hy1, hy2⟩
          by_cases hpre : y < 16 * lo_q
          · refine ⟨⟨⟨0, by omega⟩, ⟨y, by dsimp only; omega⟩⟩, .inl ?_, by simp, by simp⟩
            exact mem_image.mpr ⟨⟨y, mem_union_left _ (mem_Ico.mpr ⟨hy1, hpre⟩)⟩, mem_attach _ _, rfl⟩
          · by_cases hsuf : 16 * hi_q ≤ y
            · refine ⟨⟨⟨0, by omega⟩, ⟨y, by dsimp only; omega⟩⟩, .inl ?_, by simp, by simp⟩
              exact mem_image.mpr ⟨⟨y, mem_union_right _ (mem_Ico.mpr ⟨hsuf, hy2⟩)⟩, mem_attach _ _, rfl⟩
            · have hqmem : y / 16 ∈ Ico lo_q hi_q := mem_Ico.mpr (by omega)
              rw [← hunion₀] at hqmem
              rcases mem_biUnion.mp hqmem with ⟨t, ht, hyt⟩
              refine ⟨liftSq t, .inr (mem_image_of_mem _ ht), ?_⟩
              rw [← mem_Ico, hlift_ico, mem_Ico]
              have := mem_Ico.mp hyt; omega
      · intro j
        by_cases hj0 : j.val = 0
        · have hsub : {s ∈ U0 ∪ S_mid | s.1 = j} ⊆ U0 := fun s hs => by
            obtain ⟨hmem, hsj⟩ := mem_filter.mp hs
            rcases mem_union.mp hmem with hU | hM
            · exact hU
            · rcases mem_image.mp hM with ⟨t, _, rfl⟩
              have := congrArg Fin.val hsj; dsimp only [liftSq] at this; omega
          calc #{s ∈ U0 ∪ S_mid | s.1 = j} ≤ U0.card := card_le_card hsub
            _ ≤ (pre ∪ suf).attach.card := card_image_le
            _ = (pre ∪ suf).card := card_attach
            _ ≤ pre.card + suf.card := card_union_le pre suf
            _ = (16 * lo_q - lo) + (hi - 16 * hi_q) := by rw [Nat.card_Ico, Nat.card_Ico]
            _ ≤ 30 := by omega
        · let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
          have hsub : {s ∈ U0 ∪ S_mid | s.1 = j} ⊆ ({t ∈ sqs₀ | t.1 = j'}).image liftSq := by
            intro s hs
            obtain ⟨hmem, hsj⟩ := mem_filter.mp hs
            rcases mem_union.mp hmem with hU | hM
            · rcases mem_image.mp hU with ⟨⟨_, _⟩, _, rfl⟩
              have := congrArg Fin.val hsj; dsimp only at this; omega
            · rcases mem_image.mp hM with ⟨t, ht, rfl⟩
              refine mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, Fin.ext ?_⟩, rfl⟩
              have := congrArg Fin.val hsj; dsimp only [liftSq, j'] at this ⊢; omega
          exact ((card_le_card hsub).trans card_image_le).trans (hcnt₀ j')

/-- Existence of a fixed cell assignment `cheapCells : Vertex r η → Grid m` (independent of `d`)
    that agrees with `quadOrder m` on all but at most `4 * 4^m` ordinary blocks, is valid
    (`ValidCells`), and includes the first two rows and columns (so every inner name occurs in at
    least 2 vertices of each colour). -/
theorem exists_cheapCells {r m : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m) :
    ∃ cell : Vertex r η → Grid m,
      ValidCells cell ∧
      (∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)),
        2 ≤ #{v : Vertex r η | colour v = c ∧ gridCoord cell t v = x}) ∧
      (∀ (p : Fin r) (c : Fin 4), cell (.inl (p, c)) = cell (.inl (p, 0))) ∧
      #{p : Fin r | cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩} ≤ 4 * 4 ^ m := by
  let q := 4 ^ m
  have hq4 : 4 ≤ q := by
    calc 4 ≤ 4 ^ 2 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let R2C : Finset (Grid m) := univ.filter fun g => g.1.val < 2 ∨ g.2.val < 2
  have hR2C_card : R2C.card ≤ 4 * q := by
    let rows := univ.filter fun g : Grid m => g.1.val < 2
    let cols := univ.filter fun g : Grid m => g.2.val < 2
    have hsub : R2C ⊆ rows ∪ cols := fun g hg => by
      rcases (mem_filter.mp hg).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    have hrows : rows.card = 2 * q := by
      have hbij : rows.card = (univ : Finset (Fin 2 × Fin q)).card := by
        refine card_bij (fun g hg => (⟨g.1.val, (mem_filter.mp hg).2⟩, g.2))
          (fun _ _ => mem_univ _)
          (fun g₁ _ g₂ _ heq => by
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (Fin.ext (congrArg (fun x : Fin 2 => x.val) heq.1)) heq.2)
          (fun ⟨i, y⟩ _ => ⟨(⟨i.val, by omega⟩, y), mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩)
      simpa [q] using hbij
    have hcols : cols.card = 2 * q := by
      have hbij : cols.card = (univ : Finset (Fin q × Fin 2)).card := by
        refine card_bij (fun g hg => (g.1, ⟨g.2.val, (mem_filter.mp hg).2⟩))
          (fun _ _ => mem_univ _)
          (fun g₁ _ g₂ _ heq => by
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (Fin.ext (congrArg (fun x : Fin 2 => x.val) heq.2)))
          (fun ⟨x, j⟩ _ => ⟨(x, ⟨j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    calc R2C.card ≤ (rows ∪ cols).card := card_le_card hsub
      _ ≤ rows.card + cols.card := card_union_le rows cols
      _ = 4 * q := by rw [hrows, hcols]; ring
  let initCells : Finset (Grid m) := univ.image fun p : Fin r => quadOrder m ⟨p.val, by omega⟩
  have hinit_card : initCells.card = r := by
    dsimp only [initCells]
    rw [card_image_of_injective univ (f := fun p : Fin r => quadOrder m ⟨p.val, by omega⟩)
        (fun p₁ p₂ h => Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective h))),
      card_univ, Fintype.card_fin]
  let missing : Finset (Grid m) := R2C \ initCells
  let expendable : Finset (Grid m) := initCells \ R2C
  have hmiss_le : missing.card ≤ expendable.card := by
    have h1 : missing.card + (R2C ∩ initCells).card = R2C.card := card_sdiff_add_card_inter R2C initCells
    have h2 : expendable.card + (R2C ∩ initCells).card = initCells.card := by
      rw [inter_comm]; exact card_sdiff_add_card_inter initCells R2C
    omega
  obtain ⟨drop, hdrop_sub, hdrop_card⟩ := exists_subset_card_eq hmiss_le
  -- Bijection `swap : drop ≃ missing` (using `Finset.equivOfCardEq`)
  let swap : {g // g ∈ drop} ≃ {g // g ∈ missing} :=
    Fintype.equivOfCardEq (by simp [hdrop_card])
  -- Define `ordCell : Fin r → Grid m` replacing `drop` by `missing`
  let ordCell (p : Fin r) : Grid m :=
    let g := quadOrder m ⟨p.val, by omega⟩
    if h : g ∈ drop then (swap ⟨g, h⟩).val else g
  have hord_inj : Function.Injective ordCell := by
    intro p₁ p₂ heq
    set g₁ := quadOrder m ⟨p₁.val, by omega⟩
    set g₂ := quadOrder m ⟨p₂.val, by omega⟩
    have hg1 : g₁ ∈ initCells := mem_image_of_mem _ (mem_univ p₁)
    have hg2 : g₂ ∈ initCells := mem_image_of_mem _ (mem_univ p₂)
    dsimp only [ordCell] at heq
    by_cases h1 : g₁ ∈ drop <;> by_cases h2 : g₂ ∈ drop
    · rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hsub := swap.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective (congrArg Subtype.val hsub)))
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      have hmem := (swap ⟨g₁, h1⟩).2
      rw [heq] at hmem
      exact ((mem_sdiff.mp hmem).2 hg2).elim
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      have hmem := (swap ⟨g₂, h2⟩).2
      rw [← heq] at hmem
      exact ((mem_sdiff.mp hmem).2 hg1).elim
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      exact Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective heq))
  have hR2C_sub : R2C ⊆ univ.image ordCell := by
    intro g hg
    by_cases hgi : g ∈ initCells
    · rcases mem_image.mp hgi with ⟨p, _, rfl⟩
      have hndrop : quadOrder m ⟨p.val, by omega⟩ ∉ drop := fun hd =>
        (mem_sdiff.mp (hdrop_sub hd)).2 hg
      exact mem_image.mpr ⟨p, mem_univ p, by simp [ordCell, hndrop]⟩
    · have hgm : g ∈ missing := mem_sdiff.mpr ⟨hg, hgi⟩
      let d := (swap.symm ⟨g, hgm⟩).val
      have hd_drop : d ∈ drop := (swap.symm ⟨g, hgm⟩).2
      have hd_init : d ∈ initCells := (mem_sdiff.mp (hdrop_sub hd_drop)).1
      rcases mem_image.mp hd_init with ⟨p, _, hp⟩
      refine mem_image.mpr ⟨p, mem_univ p, ?_⟩
      simp only [ordCell]
      have hp' : quadOrder m ⟨p.val, by omega⟩ ∈ drop := hp ▸ hd_drop
      rw [dite_eq_left hp']
      have hsub : (⟨quadOrder m ⟨p.val, by omega⟩, hp'⟩ : {x // x ∈ drop}) = swap.symm ⟨g, hgm⟩ :=
        Subtype.ext hp
      rw [hsub, Equiv.apply_symm_apply]
  -- Pick 6 unused cells for the optional 6 extra vertices
  let usedCells : Finset (Grid m) := univ.image ordCell
  have hused_card : usedCells.card = r := by
    rw [card_image_of_injective _ hord_inj, card_univ, Fintype.card_fin]
  have hunused_ge : 6 ≤ (univ \ usedCells).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin, hused_card]
    omega
  obtain ⟨extraSet, hextra_sub, hextra_card⟩ := exists_subset_card_eq hunused_ge
  let extraEquiv : Fin 6 ≃ {g // g ∈ extraSet} :=
    Fintype.equivOfCardEq (by simp [hextra_card])
  let cell : Vertex r η → Grid m
    | .inl (p, _) => ordCell p
    | .inr k => (extraEquiv ⟨k.val, by cases η <;> (have := k.isLt; simp_all)⟩).val
  refine ⟨cell, ?_, ?_, fun p c => rfl, ?_⟩
  · -- `ValidCells cell`
    intro u v hcol hcell
    cases u with
    | inl pu =>
      cases v with
      | inl pv =>
        have hp : pu.1 = pv.1 := hord_inj hcell
        have hc : pu.2 = pv.2 := hcol
        rw [Prod.ext hp hc]
      | inr kv =>
        exfalso
        have hkv6 : kv.val < 6 := by cases η <;> (have := kv.isLt; simp_all)
        have hmem1 : ordCell pu.1 ∈ usedCells := mem_image_of_mem _ (mem_univ _)
        have hmem2 : (extraEquiv ⟨kv.val, hkv6⟩).val ∈ univ \ usedCells := hextra_sub (extraEquiv ⟨kv.val, hkv6⟩).2
        dsimp only [cell] at hcell
        rw [← hcell] at hmem2
        exact (mem_sdiff.mp hmem2).2 hmem1
    | inr ku =>
      cases v with
      | inl pv =>
        exfalso
        have hku6 : ku.val < 6 := by cases η <;> (have := ku.isLt; simp_all)
        have hmem1 : ordCell pv.1 ∈ usedCells := mem_image_of_mem _ (mem_univ _)
        have hmem2 : (extraEquiv ⟨ku.val, hku6⟩).val ∈ univ \ usedCells := hextra_sub (extraEquiv ⟨ku.val, hku6⟩).2
        dsimp only [cell] at hcell
        rw [hcell] at hmem2
        exact (mem_sdiff.mp hmem2).2 hmem1
      | inr kv =>
        have heq := extraEquiv.injective (Subtype.ext hcell)
        have hval := congrArg Fin.val heq; dsimp only at hval
        exact congrArg Sum.inr (Fin.ext hval)
  · -- Every inner name occurs in ≥ 2 vertices of each colour `c` (from the two full rows & columns)
    intro c t x
    have hq2 : 2 ≤ 4 ^ m := by omega
    let g₁ : Grid m :=
      if t = 0 then (x, ⟨0, by omega⟩)
      else if t = 1 then (⟨0, by omega⟩, x)
      else (⟨0, by omega⟩, x)
    let g₂ : Grid m :=
      if t = 0 then (x, ⟨1, by omega⟩)
      else if t = 1 then (⟨1, by omega⟩, x)
      else (⟨1, by omega⟩, xorFin ⟨1, by omega⟩ x)
    have hg1_mem : g₁ ∈ R2C := by
      fin_cases t <;> simp [g₁, R2C]
    have hg2_mem : g₂ ∈ R2C := by
      fin_cases t <;> simp [g₂, R2C]
    have hg_ne : g₁ ≠ g₂ := by
      intro heq
      have h1 := congrArg (fun p : Grid m => p.1.val) heq
      have h2 := congrArg (fun p : Grid m => p.2.val) heq
      fin_cases t <;> simp [g₁, g₂] at h1 h2
    obtain ⟨p₁, _, hp₁⟩ := mem_image.mp (hR2C_sub hg1_mem)
    obtain ⟨p₂, _, hp₂⟩ := mem_image.mp (hR2C_sub hg2_mem)
    have hp_ne : p₁ ≠ p₂ := fun h => hg_ne (by rw [← hp₁, ← hp₂, h])
    let v₁ : Vertex r η := .inl (p₁, c)
    let v₂ : Vertex r η := .inl (p₂, c)
    have hv_ne : v₁ ≠ v₂ := fun h => hp_ne (by injection h with h'; exact congrArg Prod.fst h')
    have hcoord : ∀ (p : Fin r) (g : Grid m), ordCell p = g →
        (t = 0 → g.1 = x) → (t = 1 → g.2 = x) → (t = 2 → xorFin g.1 g.2 = x) →
        gridCoord cell t (.inl (p, c)) = x := by
      intro p g hpg h0 h1 h2
      fin_cases t
      · simp [gridCoord, cell, hpg, h0 rfl]
      · simp [gridCoord, cell, hpg, h1 rfl]
      · simp [gridCoord, cell, hpg, h2 rfl]
    have hv1_mem : v₁ ∈ univ.filter fun v : Vertex r η => colour v = c ∧ gridCoord cell t v = x := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, hcoord p₁ g₁ hp₁ ?_ ?_ ?_⟩
      · intro h; simp [g₁, h]
      · intro h; simp [g₁, h]
      · intro h; simp only [g₁, h, Fin.reduceEq, ↓reduceIte]; apply Fin.ext; simp
    have hv2_mem : v₂ ∈ univ.filter fun v : Vertex r η => colour v = c ∧ gridCoord cell t v = x := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, hcoord p₂ g₂ hp₂ ?_ ?_ ?_⟩
      · intro h; simp [g₂, h]
      · intro h; simp [g₂, h]
      · intro h; simp only [g₂, h, Fin.reduceEq, ↓reduceIte]
        rw [← xorFin_assoc]; apply Fin.ext; simp
    calc 2 = ({v₁, v₂} : Finset (Vertex r η)).card := (card_pair hv_ne).symm
      _ ≤ _ := card_le_card (insert_subset_iff.mpr ⟨hv1_mem, singleton_subset_iff.mpr hv2_mem⟩)
  · -- At most `4 * 4^m` displaced ordinary blocks
    let disp : Finset (Fin r) := univ.filter fun p : Fin r => ordCell p ≠ quadOrder m ⟨p.val, by omega⟩
    have hsub : disp.image (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩) ⊆ drop := by
      intro g hg
      rcases mem_image.mp hg with ⟨p, hp, rfl⟩
      have hne := (mem_filter.mp hp).2
      by_contra hnd
      exact hne (by simp [ordCell, hnd])
    have hinj : Function.Injective (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩) :=
      fun p₁ p₂ h => Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective h))
    calc disp.card
        = (disp.image (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩)).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ drop.card := card_le_card hsub
      _ = missing.card := hdrop_card
      _ ≤ R2C.card := card_le_card sdiff_subset
      _ ≤ 4 * q := hR2C_card

end
end Multi.AdjacentReversal
