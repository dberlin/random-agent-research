module

public import SketchFourier

@[expose] public section

/-!
# Binary elimination, the decoder and optimality (Theorem 4, last paragraph)

Rows are kept in reduced echelon form: each row carries its pivot coordinate, has a one there,
and every other row has a zero there. This is the basis `B = C_I⁻¹ C` of the paper.
-/

namespace ThresholdCounting.Sketch
open Finset

variable {n : ℕ}

/-- A basis row together with its pivot coordinate. -/
abbrev Row (n : ℕ) := Fin n × (Fin n → Bool)

/-- Clear the pivot coordinates of `v` using the rows of `B`. -/
def reduce (B : List (Row n)) (v : Fin n → Bool) : Fin n → Bool :=
  B.foldl (fun v pr => if v pr.1 then sh v pr.2 else v) v

/-- The first nonzero coordinate. -/
def pivot? (v : Fin n → Bool) : Option (Fin n) := (List.finRange n).find? fun i => v i

/-- Insert one label: reduce it, and if it is nonzero use it to clear its pivot elsewhere. -/
def insertRow (B : List (Row n)) (v : Fin n → Bool) : List (Row n) :=
  match pivot? (reduce B v) with
  | none => B
  | some q => (q, reduce B v) ::
      B.map fun pr => (pr.1, if pr.2 q then sh pr.2 (reduce B v) else pr.2)

/-- Binary elimination of a list of labels. -/
def eliminate (L : List (Fin n → Bool)) : List (Row n) := L.foldl insertRow []

/-- Reduced echelon form. -/
def Reduced (B : List (Row n)) : Prop :=
  (B.map Prod.fst).Nodup ∧ ∀ pr ∈ B, ∀ pr' ∈ B, pr.2 pr'.1 = decide (pr.1 = pr'.1)

/-- The common kernel of the rows. -/
def Ker (B : List (Row n)) (z : Fin n → Bool) : Prop := ∀ pr ∈ B, dotZ pr.2 z = 0

lemma reduce_cons (p : Row n) (B : List (Row n)) (v : Fin n → Bool) :
    reduce (p :: B) v = reduce B (if v p.1 then sh v p.2 else v) := rfl

lemma reduce_apply_of_zero (i : Fin n) : ∀ (B : List (Row n)) (v : Fin n → Bool),
    (∀ pr ∈ B, pr.2 i = false) → reduce B v i = v i
  | [], _, _ => rfl
  | p :: B, v, h => by
    rw [reduce_cons, reduce_apply_of_zero i B _ fun pr hpr => h pr (List.mem_cons_of_mem _ hpr)]
    split
    · simp [sh, h p List.mem_cons_self]
    · rfl

lemma Reduced.tail {p : Row n} {B : List (Row n)} (h : Reduced (p :: B)) : Reduced B :=
  ⟨(List.nodup_cons.mp h.1).2, fun pr hpr pr' hpr' =>
    h.2 pr (List.mem_cons_of_mem _ hpr) pr' (List.mem_cons_of_mem _ hpr')⟩

lemma reduce_pivot : ∀ (B : List (Row n)) (v : Fin n → Bool), Reduced B →
    ∀ pr ∈ B, reduce B v pr.1 = false
  | [], _, _, _, h => by simp at h
  | p :: B, v, hB, pr, hpr => by
    rw [reduce_cons]
    rcases List.mem_cons.mp hpr with rfl | hpr'
    · rw [reduce_apply_of_zero]
      · have hpp : pr.2 pr.1 = true := by
          simpa using hB.2 pr List.mem_cons_self pr List.mem_cons_self
        cases hv : v pr.1
        · simp [hv]
        · simp [hv, sh, hpp]
      · intro pr' hpr'
        rw [hB.2 pr' (List.mem_cons_of_mem _ hpr') pr List.mem_cons_self]
        have hnd := (List.nodup_cons.mp hB.1).1
        have : pr'.1 ≠ pr.1 := fun e => hnd (e ▸ List.mem_map_of_mem hpr')
        simp [this]
    · exact reduce_pivot B _ hB.tail pr hpr'

lemma reduce_dot (z : Fin n → Bool) : ∀ (B : List (Row n)) (v : Fin n → Bool), Ker B z →
    dotZ (reduce B v) z = dotZ v z
  | [], _, _ => rfl
  | p :: B, v, h => by
    rw [reduce_cons, reduce_dot z B _ fun pr hpr => h pr (List.mem_cons_of_mem _ hpr)]
    split
    · rw [dotZ_sh_left, h p List.mem_cons_self, add_zero]
    · rfl

lemma pivot?_none {v : Fin n → Bool} (h : pivot? v = none) : v = zero := by
  funext i
  have := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa [zero] using this

lemma pivot?_some {v : Fin n → Bool} {q : Fin n} (h : pivot? v = some q) : v q = true := by
  simpa using List.find?_some h

private lemma add_eq_zero_two (a b : ZMod 2) (hb : b = 0) : a + b = 0 ↔ a = 0 := by
  rw [hb, add_zero]

theorem insertRow_ker (B : List (Row n)) (v z : Fin n → Bool) :
    Ker (insertRow B v) z ↔ Ker B z ∧ dotZ v z = 0 := by
  unfold insertRow
  cases hq : pivot? (reduce B v) with
  | none =>
    simp only
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rw [← reduce_dot z B v h, pivot?_none hq, dotZ_zero_left]
  | some q =>
    simp only
    constructor
    · intro h
      have hv' : dotZ (reduce B v) z = 0 := h _ List.mem_cons_self
      have hB : Ker B z := by
        intro pr hpr
        have := h (pr.1, if pr.2 q then sh pr.2 (reduce B v) else pr.2)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hpr))
        simp only at this
        split at this
        · rwa [dotZ_sh_left, hv', add_zero] at this
        · exact this
      exact ⟨hB, by rw [← reduce_dot z B v hB]; exact hv'⟩
    · rintro ⟨hB, hv⟩
      have hv' : dotZ (reduce B v) z = 0 := by rw [reduce_dot z B v hB]; exact hv
      intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact hv'
      · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp hpr'
        simp only
        split
        · rw [dotZ_sh_left, hv', add_zero]; exact hB pr0 hpr0
        · exact hB pr0 hpr0

theorem insertRow_reduced (B : List (Row n)) (v : Fin n → Bool) (hB : Reduced B) :
    Reduced (insertRow B v) := by
  unfold insertRow
  cases hq : pivot? (reduce B v) with
  | none => exact hB
  | some q =>
    simp only
    have hvq : reduce B v q = true := pivot?_some hq
    have hpiv : ∀ pr ∈ B, reduce B v pr.1 = false := reduce_pivot B v hB
    have hqB : ∀ pr ∈ B, pr.1 ≠ q := fun pr hpr e => by
      have := hpiv pr hpr
      rw [e, hvq] at this
      exact Bool.noConfusion this
    constructor
    · rw [List.map_cons, List.map_map]
      have e : (Prod.fst ∘ fun pr : Row n => (pr.1, if pr.2 q then sh pr.2 (reduce B v) else pr.2))
          = Prod.fst := rfl
      rw [e, List.nodup_cons]
      refine ⟨fun hmem => ?_, hB.1⟩
      obtain ⟨pr, hpr, e⟩ := List.mem_map.mp hmem
      exact hqB pr hpr e
    · have row (pr0 : Row n) (hpr0 : pr0 ∈ B) (i : Fin n) (hi : reduce B v i = false) :
          (if pr0.2 q then sh pr0.2 (reduce B v) else pr0.2) i = pr0.2 i := by
        split
        · simp [sh, hi]
        · rfl
      intro pr hpr pr' hpr'
      rcases List.mem_cons.mp hpr with rfl | hpr
      · rcases List.mem_cons.mp hpr' with rfl | hpr'
        · simpa using hvq
        · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp hpr'
          simp only
          rw [hpiv pr0 hpr0]
          have := hqB pr0 hpr0
          simp [Ne.symm this]
      · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp hpr
        rcases List.mem_cons.mp hpr' with rfl | hpr'
        · simp only
          have := hqB pr0 hpr0
          cases h0 : pr0.2 q
          · simp [this, h0]
          · simp [sh, h0, hvq, this]
        · obtain ⟨pr1, hpr1, rfl⟩ := List.mem_map.mp hpr'
          simp only
          rw [row pr0 hpr0 pr1.1 (hpiv pr1 hpr1)]
          exact hB.2 pr0 hpr0 pr1 hpr1

private lemma foldl_spec : ∀ (L : List (Fin n → Bool)) (B : List (Row n)), Reduced B →
    Reduced (L.foldl insertRow B) ∧
      ∀ z, Ker (L.foldl insertRow B) z ↔ Ker B z ∧ ∀ u ∈ L, dotZ u z = 0
  | [], B, hB => ⟨hB, fun z => by simp⟩
  | v :: L, B, hB => by
    obtain ⟨h1, h2⟩ := foldl_spec L (insertRow B v) (insertRow_reduced B v hB)
    refine ⟨h1, fun z => ?_⟩
    rw [List.foldl_cons, h2 z, insertRow_ker]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- The output of the elimination is in reduced echelon form. -/
theorem eliminate_reduced (L : List (Fin n → Bool)) : Reduced (eliminate L) :=
  (foldl_spec L [] ⟨by simp, by simp⟩).1

/-- The output rows have the same common kernel as the input labels. -/
theorem eliminate_ker (L : List (Fin n → Bool)) (z : Fin n → Bool) :
    Ker (eliminate L) z ↔ ∀ u ∈ L, dotZ u z = 0 := by
  have := (foldl_spec L [] ⟨by simp, by simp⟩).2 z
  simpa [Ker, eliminate] using this

/-- The span of a list of labels over `𝔽₂`. -/
inductive XorSpan (L : List (Fin n → Bool)) : (Fin n → Bool) → Prop
  | zero : XorSpan L zero
  | mem {u : Fin n → Bool} : u ∈ L → XorSpan L u
  | add {u v : Fin n → Bool} : XorSpan L u → XorSpan L v → XorSpan L (sh u v)

section Span
variable (S : (Fin n → Bool) → Prop) (hS : ∀ u v, S u → S v → S (sh u v))
include hS

lemma reduce_closed : ∀ (B : List (Row n)) (v : Fin n → Bool), (∀ pr ∈ B, S pr.2) → S v →
    S (reduce B v)
  | [], _, _, hv => hv
  | p :: B, v, hB, hv => by
    rw [reduce_cons]
    refine reduce_closed B _ (fun pr hpr => hB pr (List.mem_cons_of_mem _ hpr)) ?_
    split
    · exact hS _ _ hv (hB p List.mem_cons_self)
    · exact hv

lemma insertRow_closed (B : List (Row n)) (v : Fin n → Bool) (hB : ∀ pr ∈ B, S pr.2) (hv : S v) :
    ∀ pr ∈ insertRow B v, S pr.2 := by
  have hr := reduce_closed S hS B v hB hv
  unfold insertRow
  cases pivot? (reduce B v) with
  | none => exact hB
  | some q =>
    intro pr hpr
    rcases List.mem_cons.mp hpr with rfl | hpr
    · exact hr
    · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp hpr
      simp only
      split
      · exact hS _ _ (hB pr0 hpr0) hr
      · exact hB pr0 hpr0

lemma foldl_closed : ∀ (L : List (Fin n → Bool)) (B : List (Row n)), (∀ pr ∈ B, S pr.2) →
    (∀ v ∈ L, S v) → ∀ pr ∈ L.foldl insertRow B, S pr.2
  | [], _, hB, _ => hB
  | v :: L, B, hB, hL => by
    rw [List.foldl_cons]
    exact foldl_closed L _ (insertRow_closed S hS B v hB (hL v List.mem_cons_self))
      fun w hw => hL w (List.mem_cons_of_mem _ hw)

end Span

/-- Every output row is a sum of input labels. -/
theorem eliminate_span (L : List (Fin n → Bool)) : ∀ pr ∈ eliminate L, XorSpan L pr.2 :=
  foldl_closed (XorSpan L) (fun _ _ => XorSpan.add) L [] (by simp) fun _ => XorSpan.mem

/-- The output has at most one row per coordinate and per input label. -/
theorem Reduced.length_le {B : List (Row n)} (hB : Reduced B) : B.length ≤ n := by
  have := hB.1.length_le_card
  simpa using this

/-- Against a word supported on the pivots, each row reads only its own pivot. -/
lemma Reduced.dot_supported {B : List (Row n)} (hB : Reduced B) (z : Fin n → Bool)
    (hz : ∀ i, z i = true → i ∈ B.map Prod.fst) (pr : Row n) (hpr : pr ∈ B) :
    dotZ pr.2 z = if z pr.1 then 1 else 0 := by
  unfold dotZ
  rw [sum_eq_single pr.1]
  · have : pr.2 pr.1 = true := by simpa using hB.2 pr hpr pr hpr
    simp [this]
  · intro i _ hi
    cases hzi : z i
    · simp
    · obtain ⟨pr', hpr', e⟩ := List.mem_map.mp (hz i hzi)
      have := hB.2 pr hpr pr' hpr'
      rw [e] at this
      simp [this, Ne.symm hi]
  · intro h; exact absurd (mem_univ _) h

/-- **Decoder**: put the answer of each basis query at its pivot position and zero elsewhere. -/
def place (B : List (Row n)) (ans : (Fin n → Bool) → ZMod 2) : Fin n → Bool := fun i =>
  match B.find? fun pr => decide (pr.1 = i) with
  | some pr => decide (ans pr.2 = 1)
  | none => false

lemma place_supported (B : List (Row n)) (ans : (Fin n → Bool) → ZMod 2) (i : Fin n)
    (h : place B ans i = true) : i ∈ B.map Prod.fst := by
  unfold place at h
  cases hf : B.find? fun pr => decide (pr.1 = i) with
  | none => rw [hf] at h; exact Bool.noConfusion h
  | some pr =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    exact List.mem_map.mpr ⟨pr, h2, h1⟩

lemma Reduced.place_pivot {B : List (Row n)} (hB : Reduced B) (ans : (Fin n → Bool) → ZMod 2)
    (pr : Row n) (hpr : pr ∈ B) : place B ans pr.1 = decide (ans pr.2 = 1) := by
  unfold place
  cases hf : B.find? fun pr' => decide (pr'.1 = pr.1) with
  | none =>
    have := List.find?_eq_none.mp hf pr hpr
    simp at this
  | some pr' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    have : pr' = pr := List.inj_on_of_nodup_map hB.1 h2 hpr h1
    rw [this]

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The decoded word gives the same answers to all basis queries. -/
theorem Reduced.dot_place {B : List (Row n)} (hB : Reduced B) (ans : (Fin n → Bool) → ZMod 2)
    (pr : Row n) (hpr : pr ∈ B) : dotZ pr.2 (place B ans) = ans pr.2 := by
  rw [hB.dot_supported _ (place_supported B ans) pr hpr, hB.place_pivot ans pr hpr]
  rcases zmod_two_cases (ans pr.2) with e | e <;> simp [e]

section Decode
variable {α : Type} (f : (Fin n → Bool) → α) {B : List (Row n)}

/-- If the common kernel consists of periods, the answers determine `f`. -/
theorem determined (hker : ∀ z, Ker B z → ∀ x, f (sh x z) = f x) (x y : Fin n → Bool)
    (h : ∀ pr ∈ B, dotZ pr.2 x = dotZ pr.2 y) : f x = f y := by
  have hz : Ker B (sh x y) := fun pr hpr => by
    rw [dotZ_sh_right, h pr hpr]
    exact CharTwo.add_self_eq_zero _
  have := hker _ hz x
  rw [sh_sh_cancel_left] at this
  exact this.symm

/-- The decoder: `f` is the original function evaluated on the word that carries the answers
at the pivot positions and zeros elsewhere. -/
theorem decode (hB : Reduced B) (hker : ∀ z, Ker B z → ∀ x, f (sh x z) = f x)
    (x : Fin n → Bool) : f (place B fun r => dotZ r x) = f x :=
  determined f hker _ _ fun pr hpr => hB.dot_place (fun r => dotZ r x) pr hpr

/-- **Optimality.** Any family of parity queries whose answers determine `f` produces at least
`2^|B|` distinct answer vectors, when every period lies in the common kernel of `B`. -/
theorem answers_lower_bound [DecidableEq α] {M : Type} [Fintype M] (hB : Reduced B)
    (hper : ∀ z, (∀ x, f (sh x z) = f x) → Ker B z) (Q : M → Fin n → Bool)
    (hQ : ∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → f x = f y) :
    2 ^ B.length ≤ (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card := by
  classical
  let S : Finset (Fin n) := (B.map Prod.fst).toFinset
  have hS : S.card = B.length := by
    rw [List.toFinset_card_of_nodup hB.1, List.length_map]
  let e : (S → Bool) → (Fin n → Bool) := fun y i => if h : i ∈ S then y ⟨i, h⟩ else false
  have hinj : Function.Injective fun y : S → Bool => fun m => dotZ (Q m) (e y) := by
    intro y y' hyy
    have hz : ∀ m, dotZ (Q m) (sh (e y) (e y')) = 0 := fun m => by
      have hm : dotZ (Q m) (e y) = dotZ (Q m) (e y') := congrFun hyy m
      rw [dotZ_sh_right, hm]
      exact CharTwo.add_self_eq_zero _
    have hperiod : ∀ x, f (sh x (sh (e y) (e y'))) = f x := fun x =>
      hQ _ _ fun m => by rw [dotZ_sh_right, hz m, add_zero]
    have hk := hper _ hperiod
    funext ⟨i, hi⟩
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have hsupp : ∀ i, sh (e y) (e y') i = true → i ∈ B.map Prod.fst := by
      intro i h
      by_contra hne
      have : i ∉ S := fun hh => hne (List.mem_toFinset.mp hh)
      simp [sh, e, this] at h
    have := hB.dot_supported _ hsupp pr hpr
    rw [hk pr hpr] at this
    have hzero : sh (e y) (e y') pr.1 = false := by
      by_contra hne
      rw [Bool.not_eq_false] at hne
      rw [hne] at this
      simp at this
    simpa [sh, e, hi] using hzero
  have hcard := Finset.card_le_card_of_injOn
    (s := (univ : Finset (S → Bool)))
    (t := univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x)
    (fun y : S → Bool => fun m => dotZ (Q m) (e y))
    (fun y _ => mem_coe.mpr (mem_image.mpr ⟨e y, mem_univ _, rfl⟩))
    (fun a _ b _ h => hinj h)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hS] at hcard
  exact hcard

/-- In particular no family of fewer than `|B|` parity queries determines `f`. -/
theorem queries_lower_bound [DecidableEq α] {M : Type} [Fintype M] (hB : Reduced B)
    (hper : ∀ z, (∀ x, f (sh x z) = f x) → Ker B z) (Q : M → Fin n → Bool)
    (hQ : ∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → f x = f y) :
    B.length ≤ Fintype.card M := by
  classical
  have h1 := answers_lower_bound f hB hper Q hQ
  have h2 : (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card ≤
      Fintype.card (M → ZMod 2) := card_le_univ _
  rw [Fintype.card_fun, ZMod.card] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)

private lemma bit_mul : ∀ (a : ZMod 2) (b : Bool),
    (if decide (a = 1) && b then (1 : ZMod 2) else 0) = a * (if b then 1 else 0) := by decide

/-- Rank form of optimality: if `f(x)` is a function of `A x` for a matrix `A` over `𝔽₂`,
then `A` has rank at least `|B|`. -/
theorem rank_lower_bound [DecidableEq α] {m : ℕ} (hB : Reduced B)
    (hper : ∀ z, (∀ x, f (sh x z) = f x) → Ker B z) (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hA : ∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
      A.mulVec (fun i => if y i then 1 else 0) → f x = f y) :
    B.length ≤ A.rank := by
  classical
  let Q : Fin m → Fin n → Bool := fun k i => decide (A k i = 1)
  have hdot (x : Fin n → Bool) (k : Fin m) :
      dotZ (Q k) x = A.mulVec (fun i => if x i then 1 else 0) k := by
    simp only [dotZ, Matrix.mulVec, dotProduct, Q]
    exact sum_congr rfl fun i _ => bit_mul _ _
  have hQ : ∀ x y, (∀ k, dotZ (Q k) x = dotZ (Q k) y) → f x = f y := fun x y h =>
    hA x y (funext fun k => by rw [← hdot, ← hdot, h k])
  have h1 := answers_lower_bound f hB hper Q hQ
  let R := LinearMap.range A.mulVecLin
  have : Fintype R := Fintype.ofFinite R
  have h2 : (univ.image fun x : Fin n → Bool => fun k => dotZ (Q k) x).card ≤ Fintype.card R := by
    have hsub : (univ.image fun x : Fin n → Bool => fun k => dotZ (Q k) x) ⊆
        (univ : Finset R).image Subtype.val := by
      intro v hv
      obtain ⟨x, -, rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨⟨_, ⟨fun i => if x i then 1 else 0, rfl⟩⟩, mem_univ _, ?_⟩
      funext k
      exact (hdot x k).symm
    exact (card_le_card hsub).trans card_image_le
  have h3 : Fintype.card R = 2 ^ A.rank := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := R), ZMod.card, Matrix.rank]
  rw [h3] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)

end Decode

end ThresholdCounting.Sketch
