module

public import AdjacentReversal.Base

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! ## Section 2: Exact-Level Connected Properly-4-Coloured Simple Cubic Graphs -/

/-- General graph from a Hamiltonian cycle `pos : Fin n ≃ Vertex r η` and a matching
    involution `σ : Equiv.Perm (Fin n)`. -/
def cycleEdge {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η) (i : Fin n) :
    Finset (Vertex r η) :=
  {pos i, pos ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩}

def matchEdge {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Vertex r η) :=
  {pos i, pos (σ i)}

def cycleMatchingGraph {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) : Finset (Finset (Vertex r η)) :=
  univ.image (cycleEdge pos) ∪ univ.image (matchEdge pos σ)

/-- Conditions for `σ` to give a simple, cubic, properly 4-coloured graph with `pos`. -/
structure ValidMatching {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) : Prop where
  involution : ∀ i, σ (σ i) = i
  no_fix : ∀ i, σ i ≠ i
  no_next : ∀ i, (σ i).val ≠ (i.val + 1) % n
  no_prev : ∀ i, ((σ i).val + 1) % n ≠ i.val
  proper_match : ∀ i, colour (pos i) ≠ colour (pos (σ i))

theorem cycleMatchingGraph_props {r : ℕ} {η : Bool} {n : ℕ} (hn : 3 ≤ n)
    (pos : Fin n ≃ Vertex r η) (σ : Equiv.Perm (Fin n))
    (hcyc_proper : ∀ i : Fin n,
      colour (pos i) ≠ colour (pos ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hvm : ValidMatching pos σ) :
    let E := cycleMatchingGraph pos σ
    Graph E ∧ Prism.Connected E ∧ Proper E ∧ (∀ v, #{e ∈ E | v ∈ e} = 3) := by
  intro E
  have hpos : 0 < n := by omega
  let next (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
  let prev (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hpos⟩
  have hnext_ne : ∀ i : Fin n, next i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [next] at hv
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self] at hv; omega
  have hnext_prev : ∀ i : Fin n, next (prev i) = i := by
    intro i; ext; simp only [next, prev]
    by_cases hi : i.val = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    · rw [show i.val + n - 1 = n + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
        Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
  have hprev_next : ∀ i : Fin n, prev (next i) = i := by
    intro i; ext; simp only [next, prev]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + n - 1 = n + i.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  have hnext_ne_prev : ∀ i : Fin n, next i ≠ prev i := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [next, prev] at hv
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
    · by_cases hi1 : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi1, show i.val + n - 1 = n + (i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv; omega
      · have hi : i.val + 1 = n := by omega
        rw [hi, Nat.mod_self, show i.val + n - 1 = n + (i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv; omega
  have hgraph : Graph E := by
    intro e he
    rcases mem_union.mp he with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact card_pair (fun h => hnext_ne i (pos.injective h).symm)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact card_pair (fun h => hvm.no_fix i (pos.injective h).symm)
  have hconn : Prism.Connected E := by
    have hstep : ∀ i : Fin n, Prism.Reach E (pos i) (pos (next i)) := fun i =>
      Prism.reach_of_eq_or_edge (.inr (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    have hreach0 : ∀ k (hk : k < n), Prism.Reach E (pos ⟨0, hpos⟩) (pos ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        have hstepk := hstep ⟨k, by omega⟩
        have hnxt : next ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          ext; exact Nat.mod_eq_of_lt hk
        rw [hnxt] at hstepk
        exact (ih (by omega)).trans hstepk
    intro x y
    have hx := hreach0 (pos.symm x).val (pos.symm x).isLt
    have hy := hreach0 (pos.symm y).val (pos.symm y).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply] at hx hy
    exact (Prism.reach_symm hx).trans hy
  have hprop : Proper E := by
    intro e he u hu v hv huv
    rcases mem_union.mp he with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      simp only [cycleEdge, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hcyc_proper i
      · exact (hcyc_proper i).symm
      · exact (huv rfl).elim
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      simp only [matchEdge, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hvm.proper_match i
      · exact (hvm.proper_match i).symm
      · exact (huv rfl).elim
  have hcubic : ∀ v, #{e ∈ E | v ∈ e} = 3 := by
    intro v
    obtain ⟨i, rfl⟩ := pos.surjective v
    have hinc : {e ∈ E | pos i ∈ e} =
        {cycleEdge pos i, cycleEdge pos (prev i), matchEdge pos σ i} := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he, hi⟩
        rcases mem_union.mp he with hc | hm
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hc
          simp only [cycleEdge, mem_insert, mem_singleton] at hi
          rcases hi with h | h
          · left; rw [pos.injective h]
          · right; left
            have hj : next j = i := pos.injective h.symm
            rw [← hj, hprev_next]
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hm
          simp only [matchEdge, mem_insert, mem_singleton] at hi
          rcases hi with h | h
          · right; right; rw [pos.injective h]
          · right; right
            have hj : σ j = i := pos.injective h.symm
            rw [← hj, matchEdge, matchEdge, hvm.involution, pair_comm]
      · rintro (rfl | rfl | rfl)
        · exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)), by simp [cycleEdge]⟩
        · refine ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ (prev i))), ?_⟩
          simp only [cycleEdge, mem_insert, mem_singleton]
          right; exact congrArg pos (hnext_prev i).symm
        · exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ i)), by simp [matchEdge]⟩
    rw [hinc]
    have h12 : cycleEdge pos i ≠ cycleEdge pos (prev i) := by
      intro h
      have hmem : pos (next i) ∈ cycleEdge pos (prev i) := by
        rw [← h]; simp [cycleEdge, next]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hnext_ne_prev i (pos.injective h1)
      · exact hnext_ne i (pos.injective h2 |>.trans (hnext_prev i))
    have h13 : cycleEdge pos i ≠ matchEdge pos σ i := by
      intro h
      have hmem : pos (σ i) ∈ cycleEdge pos i := by rw [h]; simp [matchEdge]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hvm.no_fix i (pos.injective h1)
      · exact hvm.no_next i (congrArg Fin.val (pos.injective h2))
    have h23 : cycleEdge pos (prev i) ≠ matchEdge pos σ i := by
      intro h
      have hmem : pos (σ i) ∈ cycleEdge pos (prev i) := by rw [h]; simp [matchEdge]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have heq : σ i = prev i := pos.injective h1
        have := congrArg (fun x => (next x).val) heq
        simp only [hnext_prev] at this
        exact hvm.no_prev i this
      · exact hvm.no_fix i ((pos.injective h2).trans (hnext_prev i))
    rw [card_insert_of_notMem (by simp [h12, h13]),
      card_insert_of_notMem (by simp [h23]), card_singleton]
  exact ⟨hgraph, hconn, hprop, hcubic⟩

/-- Canonical Hamiltonian cycle ordering `Fin n ≃ Vertex r η`:
    optional 6-vertex part first, then `r` blocks of `0, 1, 2, 3`. -/
def canonPos (r : ℕ) (η : Bool) : Fin (4 * r + if η then 6 else 0) ≃ Vertex r η where
  toFun i :=
    if h : i.val < (if η then 6 else 0) then .inr ⟨i.val, h⟩
    else .inl (⟨(i.val - if η then 6 else 0) / 4, by omega⟩,
               ⟨(i.val - if η then 6 else 0) % 4, Nat.mod_lt _ (by omega)⟩)
  invFun
    | .inr k => ⟨k.val, by omega⟩
    | .inl (j, c) => ⟨(if η then 6 else 0) + 4 * j.val + c.val, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < (if η then 6 else 0)
    · simp [h]
    · simp only [dite_eq_right h]
      have := Nat.div_add_mod (i.val - if η then 6 else 0) 4
      omega
  right_inv v := by
    rcases v with ⟨j, c⟩ | k
    · have h : ¬ (if η then 6 else 0) + 4 * j.val + c.val < (if η then 6 else 0) := by omega
      simp only [dite_eq_right h, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · change ((if η then 6 else 0) + 4 * j.val + c.val - (if η then 6 else 0)) / 4 = j.val
        omega
      · change ((if η then 6 else 0) + 4 * j.val + c.val - (if η then 6 else 0)) % 4 = c.val
        omega
    · simp [k.isLt]

theorem canonPos_colour {r : ℕ} {η : Bool} (i : Fin (4 * r + if η then 6 else 0)) :
    (colour (canonPos r η i)).val =
      if i.val < (if η then 6 else 0) then
        match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else (i.val - if η then 6 else 0) % 4 := by
  by_cases h : i.val < (if η then 6 else 0)
  · simp only [canonPos, Equiv.coe_fn_mk, dite_eq_left h, ite_eq_left h, colour]
    have h6 : i.val < 6 := by cases η <;> simp at h; omega
    interval_cases i.val <;> rfl
  · simp [canonPos, dite_eq_right h, ite_eq_right h, colour]

theorem canonPos_cycle_proper {r : ℕ} {η : Bool} (hr : 1 ≤ r)
    (i : Fin (4 * r + if η then 6 else 0)) :
    colour (canonPos r η i) ≠
      colour (canonPos r η ⟨(i.val + 1) % (4 * r + if η then 6 else 0),
        Nat.mod_lt _ (by omega)⟩) := by
  cases η
  · intro h
    have hv := congrArg Fin.val h
    rw [canonPos_colour, canonPos_colour] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.not_lt_zero, Nat.sub_zero] at hv
    have hi := i.isLt
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
    by_cases hlt : i.val + 1 < 4 * r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hlast : i.val + 1 = 4 * r := by omega
      rw [hlast, Nat.mod_self] at hv; omega
  · intro h
    have hv := congrArg Fin.val h
    have hc1 := canonPos_colour i
    have hc2 := canonPos_colour (r := r) (η := true)
      ⟨(i.val + 1) % (4 * r + if true then 6 else 0), Nat.mod_lt _ (by omega)⟩
    rw [hc1, hc2] at hv
    clear hc1 hc2 h
    have hv' : (if i.val < 6 then
        match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else (i.val - 6) % 4) =
      (if (i.val + 1) % (4 * r + 6) < 6 then
        match (i.val + 1) % (4 * r + 6) with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else ((i.val + 1) % (4 * r + 6) - 6) % 4) := hv
    have hi : i.val < 4 * r + 6 := i.isLt
    by_cases h6 : i.val < 6
    · have hlt : i.val + 1 < 4 * r + 6 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv'
      interval_cases i.val <;> simp at hv'
    · by_cases hlt : i.val + 1 < 4 * r + 6
      · rw [Nat.mod_eq_of_lt hlt, ite_eq_right h6, ite_eq_right (by omega : ¬ i.val + 1 < 6)] at hv'
        omega
      · have hlast : i.val + 1 = 4 * r + 6 := by omega
        have hmod : (i.val + 1) % (4 * r + 6) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod, ite_eq_right h6, ite_eq_left (by omega : 0 < 6)] at hv'
        norm_num at hv'; omega

/-- Parameters `(e, t, h, s)` for the exact-level construction at cover size `n/2 + D`. -/
def exactParams (r : ℕ) (η : Bool) (D : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let e := min (if η then 1 else 0) D
  let D₀ := D - e
  let t₀ := D₀ / 2
  let h₀ := D₀ % 2
  let s₀ := r - 3 * t₀ - 2 * h₀
  if s₀ = 1 then (e, t₀ - 1, h₀ + 2, 0) else (e, t₀, h₀, s₀)

theorem exactParams_spec {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let (e, t, h, s) := exactParams r η D
    e ≤ (if η then 1 else 0) ∧ e ≤ D ∧
    3 * t + 2 * h + s = r ∧ 2 * t + h = D - e ∧ (s = 0 ∨ 2 ≤ s) := by
  unfold exactParams
  dsimp only
  set e := min (if η then 1 else 0) D with he_def
  set D₀ := D - e with hD0_def
  set t₀ := D₀ / 2
  set h₀ := D₀ % 2
  set s₀ := r - 3 * t₀ - 2 * h₀
  have he1 : e ≤ (if η then 1 else 0) := Nat.min_le_left _ _
  have he2 : e ≤ D := Nat.min_le_right _ _
  have hD0 : 3 * D₀ ≤ 2 * r := by
    cases η
    · simp only [Bool.false_eq_true, ↓reduceIte] at hD he_def
      have : e = 0 := by omega
      omega
    · simp only [↓reduceIte] at hD he_def
      by_cases h0 : D = 0
      · omega
      · have : e = 1 := by omega
        omega
  have h3t2h : 3 * t₀ + 2 * h₀ ≤ r := by omega
  by_cases hs1 : s₀ = 1
  · simp only [ite_eq_left hs1]
    have ht0 : 1 ≤ t₀ := by omega
    exact ⟨he1, he2, by omega, by omega, .inl trivial⟩
  · simp only [ite_eq_right hs1]
    exact ⟨he1, he2, by omega, by omega, by omega⟩

/-- The exact-level matching involution on `Fin (4*r + 6*η)` as a natural-number function. -/
def exactMatchFun (r : ℕ) (η : Bool) (D : ℕ) (i : ℕ) : ℕ :=
  let (e, t, h, s) := exactParams r η D
  let b := if η then 6 else 0
  if i < b then
    if e = 0 then
      match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
    else
      match i with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3
  else
    let j := i - b
    if j < 12 * t then
      let g := j / 12
      let k := j % 12
      b + 12 * g +
        match k with
        | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
        | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9
    else if j < 12 * t + 8 * h then
      let k := (j - 12 * t) % 4
      let blk := (j - 12 * t) / 4
      b + 12 * t + 4 * blk + (if k < 2 then k + 2 else k - 2)
    else
      let rem := j - 12 * t - 8 * h
      let blk := rem / 4
      let c := rem % 4
      if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
      else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
      else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
      else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2

/-- Independent set predicate. -/
def Indep {V : Type} (E : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ I

theorem indep_iff_cover_compl {V : Type} [Fintype V] {E : Finset (Finset V)} (I : Finset V) :
    Indep E I ↔ Cover E Iᶜ := by
  constructor
  · intro h e he
    by_contra hno
    push Not at hno
    refine h e he fun v hv => ?_
    have := hno v hv
    simpa [mem_compl] using this
  · intro h e he hsub
    obtain ⟨v, hv, hvc⟩ := h e he
    exact (mem_compl.mp hvc) (hsub hv)

theorem exactMatchFun_lt {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) {i : ℕ}
    (hi : i < 4 * r + if η then 6 else 0) :
    exactMatchFun r η D i < 4 * r + if η then 6 else 0 := by
  have hp := exactParams_spec hr hD
  unfold exactMatchFun
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  dsimp only at hp ⊢
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  change i < 4 * r + b at hi
  change _ < 4 * r + b
  by_cases h1 : i < b
  · rw [ite_eq_left h1]
    have hi6 : i < 6 := by omega
    by_cases he : e = 0
    · rw [ite_eq_left he]; interval_cases i <;> simp <;> omega
    · rw [ite_eq_right he]; interval_cases i <;> simp <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : i - b < 12 * t
    · rw [ite_eq_left h2]
      have hk : (i - b) % 12 < 12 := Nat.mod_lt _ (by omega)
      have hg : 12 * ((i - b) / 12) + (i - b) % 12 = i - b := Nat.div_add_mod _ _
      interval_cases ((i - b) % 12) <;> simp <;> omega
    · rw [ite_eq_right h2]
      by_cases h3 : i - b < 12 * t + 8 * h
      · rw [ite_eq_left h3]
        have hk : (i - b - 12 * t) % 4 < 4 := Nat.mod_lt _ (by omega)
        have hblk : 4 * ((i - b - 12 * t) / 4) + (i - b - 12 * t) % 4 = i - b - 12 * t :=
          Nat.div_add_mod _ _
        by_cases hk2 : (i - b - 12 * t) % 4 < 2
        · rw [ite_eq_left hk2]; omega
        · rw [ite_eq_right hk2]; omega
      · rw [ite_eq_right h3]
        have hspos : 0 < s := by omega
        have hmod1 := Nat.mod_lt ((i - b - 12 * t - 8 * h) / 4 + 1) hspos
        have hmod2 := Nat.mod_lt ((i - b - 12 * t - 8 * h) / 4 + s - 1) hspos
        split_ifs <;> omega

theorem exactMatchFun_inv {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) {i : ℕ}
    (hi : i < 4 * r + if η then 6 else 0) :
    exactMatchFun r η D (exactMatchFun r η D i) = i := by
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  change i < 4 * r + b at hi
  have eval_lt_b : ∀ x, x < b → exactMatchFun r η D x =
      if e = 0 then
        match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
      else
        match x with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3 := fun x hx => by
    simp only [exactMatchFun, hpar]; rw [ite_eq_left (by exact hx)]
  have eval_tri : ∀ x, ¬ x < b → x - b < 12 * t → exactMatchFun r η D x =
      b + 12 * ((x - b) / 12) +
        match (x - b) % 12 with
        | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
        | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9 := fun x hx1 hx2 => by
    simp only [exactMatchFun, hpar]; rw [ite_eq_right (by exact hx1), ite_eq_left (by exact hx2)]
  have eval_dia : ∀ x, ¬ x < b → ¬ x - b < 12 * t → x - b < 12 * t + 8 * h →
      exactMatchFun r η D x =
      b + 12 * t + 4 * ((x - b - 12 * t) / 4) +
        (if (x - b - 12 * t) % 4 < 2 then (x - b - 12 * t) % 4 + 2 else (x - b - 12 * t) % 4 - 2) :=
    fun x hx1 hx2 hx3 => by
      simp only [exactMatchFun, hpar]
      rw [ite_eq_right (by exact hx1), ite_eq_right (by exact hx2), ite_eq_left (by exact hx3)]
  have eval_suf : ∀ x, ¬ x < b → ¬ x - b < 12 * t → ¬ x - b < 12 * t + 8 * h →
      exactMatchFun r η D x =
      let rem := x - b - 12 * t - 8 * h
      let blk := rem / 4
      let c := rem % 4
      if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
      else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
      else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
      else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 :=
    fun x hx1 hx2 hx3 => by
      simp only [exactMatchFun, hpar]
      rw [ite_eq_right (by exact hx1), ite_eq_right (by exact hx2), ite_eq_right (by exact hx3)]
  by_cases h1 : i < b
  · have hi6 : i < 6 := by omega
    rw [eval_lt_b i h1]
    by_cases he : e = 0
    · rw [ite_eq_left he]
      interval_cases i <;>
        (simp only []; rw [eval_lt_b _ (by omega), ite_eq_left he]; rfl)
    · rw [ite_eq_right he]
      interval_cases i <;>
        (simp only []; rw [eval_lt_b _ (by omega), ite_eq_right he]; rfl)
  · set j := i - b
    by_cases h2 : j < 12 * t
    · rw [eval_tri i h1 h2]
      set g := j / 12
      set k := j % 12
      have hgk : 12 * g + k = j := Nat.div_add_mod j 12
      have hk : k < 12 := Nat.mod_lt j (by omega)
      have hdiv : ∀ c < 12, (b + 12 * g + c - b) / 12 = g ∧ (b + 12 * g + c - b) % 12 = c :=
        fun c hc => ⟨by omega, by omega⟩
      interval_cases k <;>
        · simp only []
          rw [eval_tri _ (by omega) (by omega), (hdiv _ (by omega)).1, (hdiv _ (by omega)).2]
          simp only []; omega
    · by_cases h3 : j < 12 * t + 8 * h
      · rw [eval_dia i h1 h2 h3]
        set blk := (j - 12 * t) / 4
        set k := (j - 12 * t) % 4
        have hbk : 4 * blk + k = j - 12 * t := Nat.div_add_mod _ 4
        have hk : k < 4 := Nat.mod_lt _ (by omega)
        have hdiv4 : ∀ c < 4,
            (b + 12 * t + 4 * blk + c - b - 12 * t) / 4 = blk ∧
            (b + 12 * t + 4 * blk + c - b - 12 * t) % 4 = c := fun c hc => ⟨by omega, by omega⟩
        interval_cases k <;>
          · simp only [show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
              show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide, ↓reduceIte]
            rw [eval_dia _ (by omega) (by omega) (by omega),
              (hdiv4 _ (by omega)).1, (hdiv4 _ (by omega)).2]
            norm_num; omega
      · rw [eval_suf i h1 h2 h3]
        have hs2 : 2 ≤ s := by omega
        set rem := j - 12 * t - 8 * h
        set blk := rem / 4
        set c := rem % 4
        have hbc : 4 * blk + c = rem := Nat.div_add_mod _ 4
        have hblks : blk < s := by omega
        have hc : c < 4 := Nat.mod_lt _ (by omega)
        have hstep1 : ((blk + 1) % s + s - 1) % s = blk := by
          by_cases hlt : blk + 1 < s
          · rw [Nat.mod_eq_of_lt hlt, show blk + 1 + s - 1 = s + blk by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hblks]
          · have hlast : blk + 1 = s := by omega
            rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
        have hstep2 : ((blk + s - 1) % s + 1) % s = blk := by
          by_cases h0 : blk = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s),
              Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mod_self]
          · rw [show blk + s - 1 = s + (blk - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : blk - 1 < s),
              Nat.sub_add_cancel (by omega : 1 ≤ blk), Nat.mod_eq_of_lt hblks]
        have hm1 : (blk + 1) % s < s := Nat.mod_lt _ (by omega)
        have hm2 : (blk + s - 1) % s < s := Nat.mod_lt _ (by omega)
        dsimp only
        interval_cases hcv : c
        · rw [show rem % 4 = 0 from hcv, ite_eq_left rfl,
            eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1 - b - 12 * t - 8 * h =
              4 * ((blk + 1) % s) + 1 := by omega
          have hd : (4 * ((blk + 1) % s) + 1) / 4 = (blk + 1) % s := by omega
          have hm : (4 * ((blk + 1) % s) + 1) % 4 = 1 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_left rfl, hstep1]; omega
        · rw [show rem % 4 = 1 from hcv, ite_eq_right (by decide), ite_eq_left rfl,
            eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0 - b - 12 * t - 8 * h =
              4 * ((blk + s - 1) % s) := by omega
          have hd : (4 * ((blk + s - 1) % s)) / 4 = (blk + s - 1) % s := by omega
          have hm : (4 * ((blk + s - 1) % s)) % 4 = 0 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_left rfl, hstep2]; omega
        · rw [show rem % 4 = 2 from hcv, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3 - b - 12 * t - 8 * h =
              4 * ((blk + 1) % s) + 3 := by omega
          have hd : (4 * ((blk + 1) % s) + 3) / 4 = (blk + 1) % s := by omega
          have hm : (4 * ((blk + 1) % s) + 3) % 4 = 3 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), hstep1]; omega
        · rw [show rem % 4 = 3 from hcv, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 - b - 12 * t - 8 * h =
              4 * ((blk + s - 1) % s) + 2 := by omega
          have hd : (4 * ((blk + s - 1) % s) + 2) / 4 = (blk + s - 1) % s := by omega
          have hm : (4 * ((blk + s - 1) % s) + 2) % 4 = 2 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, hstep2]; omega

/-- The exact-level matching as a permutation of `Fin n`. -/
def exactMatching {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    Equiv.Perm (Fin (4 * r + if η then 6 else 0)) where
  toFun i := ⟨exactMatchFun r η D i.val, exactMatchFun_lt hr hD i.isLt⟩
  invFun i := ⟨exactMatchFun r η D i.val, exactMatchFun_lt hr hD i.isLt⟩
  left_inv i := Fin.ext (exactMatchFun_inv hr hD i.isLt)
  right_inv i := Fin.ext (exactMatchFun_inv hr hD i.isLt)

/-- The exact-level graph `G_exact(r, η, D)` with cover size `n/2 + D`. -/
def exactGraph {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    Finset (Finset (Vertex r η)) :=
  cycleMatchingGraph (canonPos r η) (exactMatching hr hD)

theorem exactMatching_valid {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    ValidMatching (canonPos r η) (exactMatching hr hD) := by
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hn : 16 ≤ n := by omega
  have hinv : ∀ i : Fin n, exactMatching hr hD (exactMatching hr hD i) = i := fun i =>
    Fin.ext (exactMatchFun_inv hr hD i.isLt)
  -- Helper: check `σ(i) ≠ i`, `σ(i) ≠ (i+1)%n`, and `colour(i) ≠ colour(σ(i))` for all i.
  have hcore : ∀ i : Fin n,
      (exactMatching hr hD i).val ≠ i.val ∧
      (exactMatching hr hD i).val ≠ (i.val + 1) % n ∧
      colour (canonPos r η i) ≠ colour (canonPos r η (exactMatching hr hD i)) := by
    intro i
    have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
    have hi_lt : i.val < n := i.isLt
    have h123 : ∀ y : ℕ, (exactMatching hr hD i).val = y →
        y ≠ i.val → y ≠ (i.val + 1) % n →
        (if i.val < b then match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
         else (i.val - b) % 4) ≠
        (if y < b then match y with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
         else (y - b) % 4) →
        (exactMatching hr hD i).val ≠ i.val ∧
        (exactMatching hr hD i).val ≠ (i.val + 1) % n ∧
        colour (canonPos r η i) ≠ colour (canonPos r η (exactMatching hr hD i)) := by
      intro y hy hne1 hne2 hcol'
      refine ⟨hy.symm ▸ hne1, hy.symm ▸ hne2, fun heq => hcol' ?_⟩
      have hv := congrArg Fin.val heq
      rw [canonPos_colour, canonPos_colour, hy] at hv
      exact hv
    have hval : (exactMatching hr hD i).val = exactMatchFun r η D i.val := rfl
    have hb_rw : (if η = true then 6 else 0) = b := rfl
    have hnext_ne : ∀ y : ℕ, y ≠ i.val + 1 → (i.val + 1 = n → y ≠ 0) → y ≠ (i.val + 1) % n := by
      intro y h1 h2
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]; exact h1
      · have hlast : i.val + 1 = n := by omega
        rw [hlast, Nat.mod_self]; exact h2 hlast
    by_cases h1 : i.val < b
    · have hb : b = 6 := by omega
      have hi6 : i.val < 6 := by omega
      by_cases he : e = 0
      · have hy : (exactMatching hr hD i).val =
            match i.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2 := by
          rw [hval]; simp only [exactMatchFun, hpar, hb_rw, ite_eq_left h1, ite_eq_left he]
        refine h123 _ hy ?_ (hnext_ne _ ?_ (fun _ => by omega)) ?_ <;>
          (interval_cases i.val <;> simp only [hb] <;> decide)
      · have hy : (exactMatching hr hD i).val =
            match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3 := by
          rw [hval]; simp only [exactMatchFun, hpar, hb_rw, ite_eq_left h1, ite_eq_right he]
        refine h123 _ hy ?_ (hnext_ne _ ?_ (fun _ => by omega)) ?_ <;>
          (interval_cases i.val <;> simp only [hb] <;> decide)
    · set j := i.val - b
      by_cases h2 : j < 12 * t
      · set g := j / 12
        set k := j % 12
        have hy : (exactMatching hr hD i).val = b + 12 * g +
            match k with
            | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
            | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9 := by
          rw [hval]
          simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
          rw [ite_eq_left (by exact h2)]
        have hgk : 12 * g + k = j := Nat.div_add_mod j 12
        have hk : k < 12 := Nat.mod_lt j (by omega)
        refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
        · interval_cases k <;> norm_num <;> omega
        · interval_cases k <;> norm_num <;> omega
        · intro _; interval_cases k <;> (first | (norm_num; done) | (norm_num; omega))
        · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ _ < b)]
          interval_cases k <;> norm_num <;> omega
      · by_cases h3 : j < 12 * t + 8 * h
        · set blk := (j - 12 * t) / 4
          set k := (j - 12 * t) % 4
          have hbk : 4 * blk + k = j - 12 * t := Nat.div_add_mod _ 4
          have hk : k < 4 := Nat.mod_lt _ (by omega)
          have hy : (exactMatching hr hD i).val =
              b + 12 * t + 4 * blk + (if k < 2 then k + 2 else k - 2) := by
            rw [hval]
            simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
            rw [ite_eq_right (by exact h2), ite_eq_left (by exact h3)]
          refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
          · interval_cases k <;> norm_num <;> omega
          · interval_cases k <;> norm_num <;> omega
          · intro _; interval_cases k <;> (first | (norm_num; done) | (norm_num; omega))
          · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ _ < b)]
            interval_cases k <;> norm_num <;> omega
        · have hs2 : 2 ≤ s := by omega
          set rem := j - 12 * t - 8 * h
          set blk := rem / 4
          set c := rem % 4
          have hbc : 4 * blk + c = rem := Nat.div_add_mod _ 4
          have hblks : blk < s := by omega
          have hc : c < 4 := Nat.mod_lt _ (by omega)
          have hm1 : (blk + 1) % s < s := Nat.mod_lt _ (by omega)
          have hm2 : (blk + s - 1) % s < s := Nat.mod_lt _ (by omega)
          have hne1 : (blk + 1) % s ≠ blk := by
            by_cases hlt : blk + 1 < s
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hlast : blk + 1 = s := by omega
              rw [hlast, Nat.mod_self]; omega
          have hne2 : (blk + s - 1) % s ≠ blk := by
            by_cases h0 : blk = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
            · rw [show blk + s - 1 = s + (blk - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : blk - 1 < s)]; omega
          have hy : (exactMatching hr hD i).val =
              if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
              else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
              else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
              else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 := by
            rw [hval]
            simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
            rw [ite_eq_right (by exact h2), ite_eq_right (by exact h3)]
          refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
          · interval_cases c <;> norm_num <;> omega
          · interval_cases c <;> norm_num <;> omega
          · intro _; interval_cases c <;> (first | (norm_num; done) | (norm_num; omega))
          · rw [ite_eq_right h1]
            interval_cases c <;> norm_num <;> rw [ite_eq_right (by omega : ¬ _ < b)] <;> omega
  refine ⟨hinv, fun i => fun heq => (hcore i).1 (congrArg Fin.val heq),
    fun i => (hcore i).2.1, ?_, fun i => (hcore i).2.2⟩
  intro i hprev
  have := (hcore (exactMatching hr hD i)).2.1
  rw [hinv] at this
  exact this hprev.symm

theorem exactGraph_props {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let E := exactGraph hr hD
    Graph E ∧ Prism.Connected E ∧ Proper E ∧ (∀ v, #{e ∈ E | v ∈ e} = 3) :=
  cycleMatchingGraph_props (by omega) (canonPos r η) (exactMatching hr hD)
    (canonPos_cycle_proper (by omega)) (exactMatching_valid hr hD)

set_option maxHeartbeats 400000 in
/-- Exact independence number / minimum cover size of `exactGraph hr hD`:
    `τ(G) = 2*r + 3*η + D = n/2 + D`. -/
theorem exactGraph_cover {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let E := exactGraph hr hD
    let k := 2 * r + (if η then 3 else 0) + D
    (∃ C, Cover E C ∧ C.card = k) ∧ (∀ C, Cover E C → k ≤ C.card) := by
  intro E k
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨he1, he2, hsum, hD0, hs⟩ := hp
  let b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  let n := 4 * r + b
  let α := 2 * r + (if η then 3 else 0) - D
  have hα_eq : α = (if η then 3 else 0) - e + 4 * t + 3 * h + 2 * s := by
    cases η <;> simp [α] at * <;> omega
  have hαk : α + k = n := by cases η <;> simp [α, k, n, b] at * <;> omega
  -- Helper: adjacent cycle positions cannot both be in an independent set I.
  have no_cyc : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ i : Fin n,
      ¬ (canonPos r η i ∈ I ∧ canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ I) := by
    rintro I hI i ⟨h1, h2⟩
    refine hI (cycleEdge (canonPos r η) i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) ?_
    intro v hv
    simp only [cycleEdge, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have no_mat : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ i : Fin n,
      ¬ (canonPos r η i ∈ I ∧ canonPos r η (exactMatching hr hD i) ∈ I) := by
    rintro I hI i ⟨h1, h2⟩
    refine hI {canonPos r η i, canonPos r η (exactMatching hr hD i)}
      (mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)) ?_
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h1
    · exact h2
  -- Helper for 2-element cycle edge bound on `I`.
  have edge_bound : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ a : ℕ, (ha : a + 1 < n) →
      (I.filter fun v => (canonPos r η).symm v = ⟨a, by omega⟩ ∨
        (canonPos r η).symm v = ⟨a + 1, ha⟩).card ≤ 1 := by
    intro I hI a ha
    refine card_le_one.mpr fun u hu v hv => ?_
    by_contra hne
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have h1 := (mem_filter.mp hu).1
    have h2 := (mem_filter.mp hv).1
    have hmod : (a + 1) % n = a + 1 := Nat.mod_eq_of_lt ha
    rcases hu' with hu1 | hu2 <;> rcases hv' with hv1 | hv2
    · exact hne ((canonPos r η).symm.injective (hu1.trans hv1.symm))
    · apply no_cyc hI ⟨a, by omega⟩
      refine ⟨?_, ?_⟩
      · simpa [← hu1] using h1
      · have heq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ (by omega)⟩ = v :=
          ((canonPos r η).eq_symm_apply).mp (by rw [hv2]; ext; exact hmod)
        rwa [heq]
    · apply no_cyc hI ⟨a, by omega⟩
      refine ⟨?_, ?_⟩
      · simpa [← hv1] using h2
      · have heq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ (by omega)⟩ = u :=
          ((canonPos r η).eq_symm_apply).mp (by rw [hu2]; ext; exact hmod)
        rwa [heq]
    · exact hne ((canonPos r η).symm.injective (hu2.trans hv2.symm))
  -- Helper for triangle `{a, a+1, a+2}` where `σ(a) = a+2`.
  have tri_bound : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ a : ℕ, (ha : a + 2 < n) →
      exactMatchFun r η D a = a + 2 →
      ({v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < a + 3}).card ≤ 1 := by
    intro I hI a ha hsig
    refine card_le_one.mpr fun u hu v hv => ?_
    by_contra hne
    obtain ⟨huI, hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨hvI, hv1, hv2⟩ := mem_filter.mp hv
    set iu := ((canonPos r η).symm u).val
    set iv := ((canonPos r η).symm v).val
    have hiune : iu ≠ iv := fun heq => hne ((canonPos r η).symm.injective (Fin.ext heq))
    have hadj : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        canonPos r η ⟨x, hx⟩ ∈ I → canonPos r η ⟨y, hy⟩ ∈ I →
        x = a ∨ x = a + 1 ∨ x = a + 2 → y = a ∨ y = a + 1 ∨ y = a + 2 → x = y := by
      intro x y hx hy hxI hyI hxa hya
      have hcyc' : ∀ z, (hz : z + 1 < n) → canonPos r η ⟨z, by omega⟩ ∈ I →
          canonPos r η ⟨z + 1, hz⟩ ∈ I → False := fun z hz h1 h2 =>
        no_cyc hI ⟨z, by omega⟩ ⟨h1, by simpa [Nat.mod_eq_of_lt hz] using h2⟩
      have hmat' : canonPos r η ⟨a, by omega⟩ ∈ I → canonPos r η ⟨a + 2, ha⟩ ∈ I → False :=
        fun h1 h2 => no_mat hI ⟨a, by omega⟩ ⟨h1, by simpa [exactMatching, hsig] using h2⟩
      rcases hxa with hxa | hxa | hxa <;> rcases hya with hya | hya | hya
      · omega
      · exact (hcyc' a (by omega) (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hmat' (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hcyc' a (by omega) (by convert hyI; omega) (by convert hxI; omega)).elim
      · omega
      · exact (hcyc' (a + 1) ha (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hmat' (by convert hyI; omega) (by convert hxI; omega)).elim
      · exact (hcyc' (a + 1) ha (by convert hyI; omega) (by convert hxI; omega)).elim
      · omega
    have hu_eq : canonPos r η ⟨iu, ((canonPos r η).symm u).isLt⟩ = u := by simp [iu]
    have hv_eq : canonPos r η ⟨iv, ((canonPos r η).symm v).isLt⟩ = v := by simp [iv]
    exact hiune (hadj iu iv _ _ (hu_eq ▸ huI) (hv_eq ▸ hvI) (by omega) (by omega))
  -- Upper bound on `I.card` for any independent set `I`.
  have indep_le : ∀ I : Finset (Vertex r η), Indep E I → I.card ≤ α := by
    intro I hI
    let cnt (lo hi : ℕ) : ℕ :=
      ({v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}).card
    have cnt_add : ∀ a c d, a ≤ c → c ≤ d → cnt a d = cnt a c + cnt c d := by
      intro a c d hac hcd
      dsimp only [cnt]
      rw [← card_union_of_disjoint]
      · congr 1; ext v; simp only [mem_union, mem_filter]; constructor
        · rintro ⟨hv, h1, h2⟩
          by_cases hvc : ((canonPos r η).symm v).val < c
          · exact .inl ⟨hv, h1, hvc⟩
          · exact .inr ⟨hv, by omega, h2⟩
        · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩) <;> exact ⟨hv, by omega, by omega⟩
      · refine disjoint_left.mpr fun v hv1 hv2 => ?_
        have := (mem_filter.mp hv1).2.2
        have := (mem_filter.mp hv2).2.1
        omega
    have cnt_full : cnt 0 n = I.card := by
      dsimp only [cnt]
      congr 1; ext v; simp; exact fun _ => ((canonPos r η).symm v).isLt
    have cnt_2 : ∀ a, a + 1 < n → cnt a (a + 2) ≤ 1 := by
      intro a ha
      refine (le_of_eq ?_).trans (edge_bound hI a ha)
      dsimp only [cnt]
      congr 1; ext v; simp only [mem_filter, Fin.ext_iff]
      constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
    -- 1. Optional 6-vertex part: `cnt 0 b ≤ (if η then 3 else 0) - e`.
    have hpart6 : cnt 0 b ≤ (if η then 3 else 0) - e := by
      cases η
      · simp [b, cnt]
      · have hb : b = 6 := rfl
        rw [hb]; simp only [↓reduceIte]
        by_cases he : e = 0
        · rw [he, Nat.sub_zero]
          have h06 : cnt 0 6 = cnt 0 2 + cnt 2 4 + cnt 4 6 := by
            rw [cnt_add 0 4 6 (by omega) (by omega), cnt_add 0 2 4 (by omega) (by omega)]
          have c1 : cnt 0 2 ≤ 1 := cnt_2 0 (by omega)
          have c2 : cnt 2 4 ≤ 1 := cnt_2 2 (by omega)
          have c3 : cnt 4 6 ≤ 1 := cnt_2 4 (by omega)
          omega
        · have he' : e = 1 := by simp only [↓reduceIte] at he1; omega
          rw [he']
          have h06 : cnt 0 6 = cnt 0 3 + cnt 3 6 := cnt_add 0 3 6 (by omega) (by omega)
          have t1 : cnt 0 3 ≤ 1 := tri_bound hI 0 (by omega) (by
            simp [exactMatchFun, hpar, he])
          have t2 : cnt 3 6 ≤ 1 := tri_bound hI 3 (by omega) (by
            simp [exactMatchFun, hpar, he])
          omega
    -- 2. `t` triangle groups: `cnt b (b + 12*t) ≤ 4*t`.
    have hpart_t : ∀ m, m ≤ t → cnt b (b + 12 * m) ≤ 4 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * (m + 1) = (b + 12 * m) + 12 by ring,
          cnt_add b (b + 12 * m) (b + 12 * m + 12) (by omega) (by omega)]
        set a := b + 12 * m
        have h12 : cnt a (a + 12) = cnt a (a + 3) + cnt (a + 3) (a + 6) +
            cnt (a + 6) (a + 9) + cnt (a + 9) (a + 12) := by
          rw [cnt_add a (a + 9) (a + 12) (by omega) (by omega),
              cnt_add a (a + 6) (a + 9) (by omega) (by omega),
              cnt_add a (a + 3) (a + 6) (by omega) (by omega)]
        have mk_tri : ∀ off ∈ ({0, 3, 6, 9} : Finset ℕ),
            exactMatchFun r η D (a + off) = a + off + 2 := by
          intro off hoff
          simp only [mem_insert, mem_singleton] at hoff
          have hoff12 : off < 12 := by rcases hoff with rfl | rfl | rfl | rfl <;> decide
          have hd : (a + off - b) / 12 = m := by omega
          have hmod : (a + off - b) % 12 = off := by omega
          simp only [exactMatchFun, hpar]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          change b + 12 * ((a + off - b) / 12) + _ = _
          rw [hd, hmod]
          rcases hoff with rfl | rfl | rfl | rfl <;> (norm_num; omega)
        have c0 : cnt a (a + 3) ≤ 1 := by
          simpa using tri_bound hI (a + 0) (by omega) (mk_tri 0 (by simp))
        have c3 : cnt (a + 3) (a + 6) ≤ 1 := by
          simpa [show a + 3 + 3 = a + 6 by ring] using
            tri_bound hI (a + 3) (by omega) (mk_tri 3 (by simp))
        have c6 : cnt (a + 6) (a + 9) ≤ 1 := by
          simpa [show a + 6 + 3 = a + 9 by ring] using
            tri_bound hI (a + 6) (by omega) (mk_tri 6 (by simp))
        have c9 : cnt (a + 9) (a + 12) ≤ 1 := by
          simpa [show a + 9 + 3 = a + 12 by ring] using
            tri_bound hI (a + 9) (by omega) (mk_tri 9 (by simp))
        have := ih (by omega)
        omega
    -- 3. `h` diamond pairs: `cnt (b + 12*t) (b + 12*t + 8*h) ≤ 3*h`.
    have hpart_h : ∀ m, m ≤ h → cnt (b + 12 * t) (b + 12 * t + 8 * m) ≤ 3 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * (m + 1) = (b + 12 * t + 8 * m) + 8 by ring,
          cnt_add (b + 12 * t) (b + 12 * t + 8 * m) _ (by omega) (by omega)]
        set a := b + 12 * t + 8 * m
        have block_le : ∀ off, off = 0 ∨ off = 4 → cnt (a + off) (a + off + 4) ≤ 2 := by
          intro off hoff
          rw [cnt_add (a + off) (a + off + 2) (a + off + 4) (by omega) (by omega)]
          have hc1 : cnt (a + off) (a + off + 2) ≤ 1 := cnt_2 (a + off) (by omega)
          have hc2 : cnt (a + off + 2) (a + off + 4) ≤ 1 := by
            simpa [show a + off + 2 + 2 = a + off + 4 by ring] using cnt_2 (a + off + 2) (by omega)
          omega
        have block_force : ∀ off, (hoff : off = 0 ∨ off = 4) → cnt (a + off) (a + off + 4) = 2 →
            canonPos r η ⟨a + off, by omega⟩ ∈ I ∧ canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := by
          intro off hoff hcnt2
          have hsig0 : exactMatchFun r η D (a + off) = a + off + 2 := by
            have hm4 : (a + off - b - 12 * t) % 4 = 0 := by rcases hoff with rfl | rfl <;> omega
            have hd4 : (a + off - b - 12 * t) / 4 = 2 * m + off / 4 := by
              rcases hoff with rfl | rfl <;> omega
            have h1 : ¬ a + off < b := by omega
            have h2 : ¬ a + off - b < 12 * t := by omega
            have h3 : a + off - b < 12 * t + 8 * h := by rcases hoff with rfl | rfl <;> omega
            simp only [exactMatchFun, hpar]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            change b + 12 * t + 4 * ((a + off - b - 12 * t) / 4) +
              (if (a + off - b - 12 * t) % 4 < 2 then (a + off - b - 12 * t) % 4 + 2
               else (a + off - b - 12 * t) % 4 - 2) = _
            rw [hm4, hd4]; rcases hoff with rfl | rfl <;> (norm_num; omega)
          have hsig1 : exactMatchFun r η D (a + off + 1) = a + off + 3 := by
            have hm4 : (a + off + 1 - b - 12 * t) % 4 = 1 := by rcases hoff with rfl | rfl <;> omega
            have hd4 : (a + off + 1 - b - 12 * t) / 4 = 2 * m + off / 4 := by
              rcases hoff with rfl | rfl <;> omega
            have h1 : ¬ a + off + 1 < b := by omega
            have h2 : ¬ a + off + 1 - b < 12 * t := by omega
            have h3 : a + off + 1 - b < 12 * t + 8 * h := by rcases hoff with rfl | rfl <;> omega
            simp only [exactMatchFun, hpar]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            change b + 12 * t + 4 * ((a + off + 1 - b - 12 * t) / 4) +
              (if (a + off + 1 - b - 12 * t) % 4 < 2 then (a + off + 1 - b - 12 * t) % 4 + 2
               else (a + off + 1 - b - 12 * t) % 4 - 2) = _
            rw [hm4, hd4]; rcases hoff with rfl | rfl <;> (norm_num; omega)
          have htri : cnt (a + off) (a + off + 3) ≤ 1 := tri_bound hI (a + off) (by omega) hsig0
          have hsplit := cnt_add (a + off) (a + off + 3) (a + off + 4) (by omega) (by omega)
          have hlast_le : cnt (a + off + 3) (a + off + 4) ≤ 1 := by
            refine card_le_one.mpr fun u hu v hv => ?_
            have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2
            exact (canonPos r η).symm.injective (Fin.ext (by omega))
          have hlast1 : cnt (a + off + 3) (a + off + 4) = 1 := by omega
          obtain ⟨v₃, hv₃⟩ := card_pos.mp (by omega : 0 < cnt (a + off + 3) (a + off + 4))
          have hv₃_eq : v₃ = canonPos r η ⟨a + off + 3, by omega⟩ := by
            have hidx : (canonPos r η).symm v₃ = ⟨a + off + 3, by omega⟩ :=
              Fin.ext (by have := (mem_filter.mp hv₃).2; dsimp only; omega)
            rw [← hidx, Equiv.apply_symm_apply]
          have h3I : canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := hv₃_eq ▸ (mem_filter.mp hv₃).1
          -- Now `a+off+1 ∉ I` (matching edge with `a+off+3`) and `a+off+2 ∉ I` (cycle edge with `a+off+3`).
          have h1not : canonPos r η ⟨a + off + 1, by omega⟩ ∉ I := fun h1I =>
            no_mat hI ⟨a + off + 1, by omega⟩ ⟨h1I, by simpa [exactMatching, hsig1] using h3I⟩
          have h2not : canonPos r η ⟨a + off + 2, by omega⟩ ∉ I := fun h2I =>
            no_cyc hI ⟨a + off + 2, by omega⟩
              ⟨h2I, by simpa [Nat.mod_eq_of_lt (by omega : a + off + 3 < n)] using h3I⟩
          have h0pos : 0 < cnt (a + off) (a + off + 3) := by omega
          obtain ⟨v₀, hv₀⟩ := card_pos.mp h0pos
          have hv₀_eq : v₀ = canonPos r η ⟨a + off, by omega⟩ := by
            obtain ⟨hv₀I, hlo, hhi⟩ := mem_filter.mp hv₀
            have hval : ((canonPos r η).symm v₀).val = a + off := by
              by_contra hne
              have hcases : ((canonPos r η).symm v₀).val = a + off + 1 ∨
                  ((canonPos r η).symm v₀).val = a + off + 2 := by omega
              rcases hcases with h1 | h2
              · apply h1not
                have heq : canonPos r η ⟨a + off + 1, by omega⟩ = v₀ :=
                  ((canonPos r η).eq_symm_apply).mp (Fin.ext h1.symm)
                rwa [heq]
              · apply h2not
                have heq : canonPos r η ⟨a + off + 2, by omega⟩ = v₀ :=
                  ((canonPos r η).eq_symm_apply).mp (Fin.ext h2.symm)
                rwa [heq]
            exact ((canonPos r η).symm_apply_eq).mp (Fin.ext hval)
          exact ⟨hv₀_eq ▸ (mem_filter.mp hv₀).1, h3I⟩
        have h8 : cnt a (a + 8) = cnt a (a + 4) + cnt (a + 4) (a + 8) :=
          cnt_add a (a + 4) (a + 8) (by omega) (by omega)
        have hb1 : cnt a (a + 4) ≤ 2 := by simpa using block_le 0 (.inl rfl)
        have hb2 : cnt (a + 4) (a + 8) ≤ 2 := by
          simpa [show a + 4 + 4 = a + 8 by ring] using block_le 4 (.inr rfl)
        have hlt4 : cnt a (a + 8) ≤ 3 := by
          by_contra hge4
          have h1 : cnt (a + 0) (a + 0 + 4) = 2 := by simp; omega
          have h2 : cnt (a + 4) (a + 4 + 4) = 2 := by
            rw [show a + 4 + 4 = a + 8 by ring]; omega
          have h3I := (block_force 0 (.inl rfl) h1).2
          have h4I := (block_force 4 (.inr rfl) h2).1
          exact no_cyc hI ⟨a + 3, by omega⟩
            ⟨h3I, by simpa [Nat.mod_eq_of_lt (by omega : a + 4 < n)] using h4I⟩
        have := ih (by omega)
        omega
    -- 4. `s` suffix blocks: `cnt (b + 12*t + 8*h) n ≤ 2*s`.
    have hpart_s : ∀ m, m ≤ s → cnt (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) ≤ 2 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        set a := b + 12 * t + 8 * h + 4 * m
        rw [show b + 12 * t + 8 * h + 4 * (m + 1) = a + 4 by omega,
          cnt_add (b + 12 * t + 8 * h) a (a + 4) (by omega) (by omega),
          cnt_add a (a + 2) (a + 4) (by omega) (by omega)]
        have hc1 : cnt a (a + 2) ≤ 1 := cnt_2 a (by omega)
        have hc2 : cnt (a + 2) (a + 4) ≤ 1 := by
          simpa [show a + 2 + 2 = a + 4 by ring] using cnt_2 (a + 2) (by omega)
        have := ih (by omega)
        omega
    have htotal : cnt 0 n = cnt 0 b + cnt b (b + 12 * t) +
        cnt (b + 12 * t) (b + 12 * t + 8 * h) + cnt (b + 12 * t + 8 * h) n := by
      have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
      rw [cnt_add 0 (b + 12 * t + 8 * h) n (by omega) (by omega),
          cnt_add 0 (b + 12 * t) (b + 12 * t + 8 * h) (by omega) (by omega),
          cnt_add 0 b (b + 12 * t) (by omega) (by omega)]
    have ht' := hpart_t t le_rfl
    have hh' := hpart_h h le_rfl
    have hs' := hpart_s s le_rfl
    have hn_eq : b + 12 * t + 8 * h + 4 * s = n := by omega
    rw [hn_eq] at hs'
    omega
  -- Explicit attaining independent set `I₀` of size `α`.
  let inIndep (i : ℕ) : Prop :=
    if i < b then
      if e = 0 then i = 0 ∨ i = 2 ∨ i = 4 else i = 0 ∨ i = 3
    else if i - b < 12 * t then (i - b) % 3 = 0
    else if i - b < 12 * t + 8 * h then
      (i - b - 12 * t) % 8 = 0 ∨ (i - b - 12 * t) % 8 = 3 ∨ (i - b - 12 * t) % 8 = 5
    else (i - b - 12 * t - 8 * h) % 2 = 0
  let I₀ : Finset (Vertex r η) := (univ.filter fun i : Fin n => inIndep i.val).image (canonPos r η)
  have hI₀_mem : ∀ i : Fin n, canonPos r η i ∈ I₀ ↔ inIndep i.val := by
    intro i
    simp only [I₀, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, heq⟩
      rw [(canonPos r η).injective heq] at hj; exact hj
    · intro hi; exact ⟨i, hi, rfl⟩
  have hI₀_indep : Indep E I₀ := by
    have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
    intro ed hed hsub
    rcases mem_union.mp hed with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      have hi_lt : i.val < n := i.isLt
      have h1 : inIndep i.val := (hI₀_mem i).mp (hsub (by simp [cycleEdge]))
      have h2 : inIndep ((i.val + 1) % n) :=
        (hI₀_mem ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).mp
          (hsub (by simp [cycleEdge, n, b]))
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2
        dsimp only [inIndep] at h1 h2
        by_cases h1b : i.val < b
        · have hb : b = 6 := by cases η <;> simp [b] at h1b ⊢
          rw [ite_eq_left h1b] at h1
          by_cases h2b : i.val + 1 < b
          · rw [ite_eq_left h2b] at h2
            by_cases he : e = 0
            · rw [ite_eq_left he] at h1 h2
              rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
            · rw [ite_eq_right he] at h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
          · by_cases he : e = 0
            · rw [ite_eq_left he] at h1
              rcases h1 with h1 | h1 | h1 <;> omega
            · rw [ite_eq_right he] at h1
              rcases h1 with h1 | h1 <;> omega
        · rw [ite_eq_right h1b] at h1
          rw [ite_eq_right (by omega : ¬ i.val + 1 < b)] at h2
          by_cases h1t : i.val - b < 12 * t
          · rw [ite_eq_left h1t] at h1
            by_cases h2t : i.val + 1 - b < 12 * t
            · rw [ite_eq_left h2t] at h2; omega
            · omega
          · rw [ite_eq_right h1t] at h1
            rw [ite_eq_right (by omega : ¬ i.val + 1 - b < 12 * t)] at h2
            by_cases h1h : i.val - b < 12 * t + 8 * h
            · rw [ite_eq_left h1h] at h1
              by_cases h2h : i.val + 1 - b < 12 * t + 8 * h
              · rw [ite_eq_left h2h] at h2; omega
              · omega
            · rw [ite_eq_right h1h] at h1
              rw [ite_eq_right (by omega : ¬ i.val + 1 - b < 12 * t + 8 * h)] at h2
              omega
      · have hi_last : i.val + 1 = n := by omega
        dsimp only [inIndep] at h1
        rw [ite_eq_right (by omega : ¬ i.val < b)] at h1
        by_cases h1t : i.val - b < 12 * t
        · rw [ite_eq_left h1t] at h1; omega
        · rw [ite_eq_right h1t] at h1
          by_cases h1h : i.val - b < 12 * t + 8 * h
          · rw [ite_eq_left h1h] at h1; omega
          · rw [ite_eq_right h1h] at h1; omega
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      have h1 : inIndep i.val := (hI₀_mem i).mp (hsub (by simp [matchEdge]))
      have h2 : inIndep (exactMatchFun r η D i.val) :=
        (hI₀_mem (exactMatching hr hD i)).mp (hsub (by simp [matchEdge]))
      simp only [exactMatchFun, hpar] at h2
      by_cases h1b : i.val < b
      · have hb : b = 6 := by cases η <;> simp [b] at h1b ⊢
        simp only [inIndep, ite_eq_left h1b] at h1
        rw [ite_eq_left h1b] at h2
        by_cases he : e = 0
        · rw [ite_eq_left he] at h1 h2
          have hi6 : i.val < 6 := by omega
          interval_cases i.val <;> simp [inIndep, hb, he] at h1 h2
        · rw [ite_eq_right he] at h1 h2
          have hi6 : i.val < 6 := by omega
          interval_cases i.val <;> simp [inIndep, hb, he] at h1 h2
      · rw [ite_eq_right h1b] at h2
        dsimp only [inIndep] at h1
        rw [ite_eq_right h1b] at h1
        set j := i.val - b
        by_cases h2t : j < 12 * t
        · rw [ite_eq_left h2t] at h1 h2
          have hk : j % 12 < 12 := Nat.mod_lt j (by omega)
          have hgk : 12 * (j / 12) + j % 12 = j := Nat.div_add_mod j 12
          change inIndep (b + 12 * (j / 12) + _) at h2
          interval_cases (j % 12) <;>
            · simp only [] at h2
              dsimp only [inIndep] at h2
              rw [ite_eq_right (by omega : ¬ _ < b),
                ite_eq_left (by omega : _ - b < 12 * t)] at h2
              omega
        · rw [ite_eq_right h2t] at h1 h2
          by_cases h3h : j < 12 * t + 8 * h
          · rw [ite_eq_left h3h] at h1 h2
            have hu : (j - 12 * t) % 8 < 8 := Nat.mod_lt _ (by omega)
            have hq : 8 * ((j - 12 * t) / 8) + (j - 12 * t) % 8 = j - 12 * t :=
              Nat.div_add_mod _ 8
            have hm4 : (j - 12 * t) % 4 = ((j - 12 * t) % 8) % 4 := by omega
            have hd4 : (j - 12 * t) / 4 = 2 * ((j - 12 * t) / 8) + ((j - 12 * t) % 8) / 4 := by omega
            change inIndep (b + 12 * t + 4 * ((j - 12 * t) / 4) +
              (if (j - 12 * t) % 4 < 2 then (j - 12 * t) % 4 + 2 else (j - 12 * t) % 4 - 2)) at h2
            rw [hm4, hd4] at h2
            interval_cases ((j - 12 * t) % 8) <;>
              · norm_num at h2
                dsimp only [inIndep] at h2
                rw [ite_eq_right (by omega : ¬ _ < b),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t),
                  ite_eq_left (by omega : _ - b < 12 * t + 8 * h)] at h2
                omega
          · rw [ite_eq_right h3h] at h1 h2
            have hs2 : 2 ≤ s := by omega
            have hm1 : ((j - 12 * t - 8 * h) / 4 + 1) % s < s := Nat.mod_lt _ (by omega)
            have hm2 : ((j - 12 * t - 8 * h) / 4 + s - 1) % s < s := Nat.mod_lt _ (by omega)
            have hc : (j - 12 * t - 8 * h) % 4 < 4 := Nat.mod_lt _ (by omega)
            have hb_rw : (if η = true then 6 else 0) = b := rfl
            rw [hb_rw] at h2
            change (j - 12 * t - 8 * h) % 2 = 0 at h1
            interval_cases hcv : (j - 12 * t - 8 * h) % 4 <;>
              · simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                  show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide] at h2
                dsimp only [inIndep] at h2
                rw [ite_eq_right (by omega : ¬ _ < b),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t + 8 * h)] at h2
                have hsub : ∀ x y, b + 12 * t + 8 * h + x + y - b - 12 * t - 8 * h = x + y :=
                  fun x y => by omega
                rw [hsub] at h2
                omega
  -- Count `I₀.card = α`.
  have hI₀_card : I₀.card = α := by
    rw [card_image_of_injective _ (canonPos r η).injective]
    let rngCnt (lo hi : ℕ) : ℕ := ((Ico lo hi).filter inIndep).card
    have heq_rng : (univ.filter fun i : Fin n => inIndep i.val).card = rngCnt 0 n := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_Ico, mem_univ, true_and] at hi ⊢
        exact ⟨⟨Nat.zero_le _, i.isLt⟩, hi⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        simp only [mem_filter, mem_Ico] at hx
        exact ⟨⟨x, hx.1.2⟩, mem_filter.mpr ⟨mem_univ _, hx.2⟩, rfl⟩
    have rng_add : ∀ a c d, a ≤ c → c ≤ d → rngCnt a d = rngCnt a c + rngCnt c d := by
      intro a c d hac hcd
      rw [← card_union_of_disjoint]
      · rw [← filter_union, Ico_union_Ico_eq_Ico hac hcd]
      · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a c d)
    have h6 : rngCnt 0 b = (if η then 3 else 0) - e := by
      cases η
      · simp [b, rngCnt]
      · have hb : b = 6 := rfl
        rw [hb]; simp only [↓reduceIte]
        by_cases he : e = 0
        · rw [he, Nat.sub_zero]
          have hset : (Ico 0 6).filter inIndep = {0, 2, 4} := by
            ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep, hb, he]
            constructor
            · rintro ⟨⟨_, hx⟩, h⟩; rw [ite_eq_left hx] at h; simpa using h
            · rintro (rfl | rfl | rfl) <;> simp
          unfold rngCnt; rw [hset]; decide
        · have he' : e = 1 := by simp only [↓reduceIte] at he1; omega
          rw [he']
          have hset : (Ico 0 6).filter inIndep = {0, 3} := by
            ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep, hb, he']
            constructor
            · rintro ⟨⟨_, hx⟩, h⟩; rw [ite_eq_left hx] at h; simpa using h
            · rintro (rfl | rfl) <;> simp
          unfold rngCnt; rw [hset]; decide
    have ht_cnt : ∀ m, m ≤ t → rngCnt b (b + 12 * m) = 4 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * (m + 1) = (b + 12 * m) + 12 by ring,
          rng_add b (b + 12 * m) _ (by omega) (by omega), ih (by omega)]
        set a := b + 12 * m
        have : (Ico a (a + 12)).filter inIndep = {a, a + 3, a + 6, a + 9} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h; omega
          · rintro (rfl | rfl | rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩, by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
        have h4 : ({a, a + 3, a + 6, a + 9} : Finset ℕ).card = 4 := by
          rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
            card_insert_of_notMem (by simp), card_singleton]
        rw [show rngCnt a (a + 12) = 4 by unfold rngCnt; rw [this, h4]]; ring
    have hh_cnt : ∀ m, m ≤ h → rngCnt (b + 12 * t) (b + 12 * t + 8 * m) = 3 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * (m + 1) = (b + 12 * t + 8 * m) + 8 by ring,
          rng_add (b + 12 * t) (b + 12 * t + 8 * m) _ (by omega) (by omega), ih (by omega)]
        set a := b + 12 * t + 8 * m
        have : (Ico a (a + 8)).filter inIndep = {a, a + 3, a + 5} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h; omega
          · rintro (rfl | rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩,
                by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
        have h3 : ({a, a + 3, a + 5} : Finset ℕ).card = 3 := by
          rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
            card_singleton]
        rw [show rngCnt a (a + 8) = 3 by unfold rngCnt; rw [this, h3]]; ring
    have hs_cnt : ∀ m, m ≤ s → rngCnt (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) = 2 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * h + 4 * (m + 1) = (b + 12 * t + 8 * h + 4 * m) + 4 by ring,
          rng_add (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) _ (by omega) (by omega),
          ih (by omega)]
        set a := b + 12 * t + 8 * h + 4 * m
        have : (Ico a (a + 4)).filter inIndep = {a, a + 2} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h; omega
          · rintro (rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩,
                by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega⟩
        have h2 : ({a, a + 2} : Finset ℕ).card = 2 := by
          rw [card_insert_of_notMem (by simp), card_singleton]
        rw [show rngCnt a (a + 4) = 2 by unfold rngCnt; rw [this, h2]]; ring
    rw [heq_rng, rng_add 0 (b + 12 * t + 8 * h) n (by omega) (by omega),
      rng_add 0 (b + 12 * t) (b + 12 * t + 8 * h) (by omega) (by omega),
      rng_add 0 b (b + 12 * t) (by omega) (by omega), h6, ht_cnt t le_rfl, hh_cnt h le_rfl]
    have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
    rw [hn_eq, hs_cnt s le_rfl, hα_eq]
  -- Convert independence bounds to cover bounds via complement.
  refine ⟨⟨univ \ I₀, ?_, ?_⟩, ?_⟩
  · intro ed hed
    by_contra hno
    push Not at hno
    refine hI₀_indep ed hed fun v hv => ?_
    have := hno v hv
    simpa [mem_sdiff] using this
  · rw [card_sdiff_of_subset (subset_univ I₀), card_univ, card_vertex, hI₀_card]; omega
  · intro C hC
    have hI : Indep E (univ \ C) := by
      intro ed hed hsub
      obtain ⟨v, hv, hvC⟩ := hC ed hed
      exact (mem_sdiff.mp (hsub hv)).2 hvC
    have hle := indep_le (univ \ C) hI
    rw [card_sdiff_of_subset (subset_univ C), card_univ, card_vertex] at hle
    have hC_le : C.card ≤ n := by
      calc C.card ≤ Fintype.card (Vertex r η) := card_le_univ C
        _ = n := card_vertex r η
    omega

end
end Multi.AdjacentReversal
