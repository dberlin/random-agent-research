module

public import Theorem6Statement

/-!
# Theorem 6: "Cost per path" and the path budget

`theorem6Cost : Theorem6Cost` and `theorem6Budget : Theorem6Budget`. Both are
consequences of the separation property alone, for any circuit.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

variable {X : Type}

/-- `x` takes the branch sequence `ps` when gate `(l, i)` has value `g l i x`. -/
def Follows (g : ℕ → ℕ → X → Bool) (ps : List Probe) (x : X) : Prop :=
  ∀ q ∈ ps, g q.1 q.2.1 x = q.2.2

theorem follows_cons (g : ℕ → ℕ → X → Bool) (q : Probe) (ps : List Probe) (x : X) :
    Follows g (q :: ps) x ↔ g q.1 q.2.1 x = q.2.2 ∧ Follows g ps x := by
  simp [Follows]

/-- Some nonempty leaf has at least the average agreement. -/
theorem PTree.exists_leaf (g : ℕ → ℕ → X → Bool) (e : X → Bool) (θ : ℝ) (T : PTree X) :
    ∀ S : Finset X, S.Nonempty →
      θ * S.card ≤ ((S.filter fun x => T.pred g x = e x).card : ℝ) →
      ∃ p ∈ T.leaves, (S.filter (Follows g p.1)).Nonempty ∧
        θ * (S.filter (Follows g p.1)).card ≤
          (((S.filter (Follows g p.1)).filter fun x => p.2 x = e x).card : ℝ) := by
  induction T with
  | leaf f =>
    intro S hS h
    refine ⟨([], f), by simp [PTree.leaves], ?_⟩
    have : S.filter (Follows g []) = S := by
      apply filter_true_of_mem
      intro x _
      simp [Follows]
    rw [this]
    exact ⟨hS, h⟩
  | node l i t0 t1 ih0 ih1 =>
    intro S hS h
    set S1 := S.filter fun x => g l i x = true with hS1
    set S0 := S.filter fun x => ¬ g l i x = true with hS0
    have hcard : (S1.card : ℝ) + S0.card = S.card := by
      rw [← Nat.cast_add, hS1, hS0, card_filter_add_card_filter_not]
    have hnode1 : ∀ x, g l i x = true → (PTree.node l i t0 t1).pred g x = t1.pred g x := by
      intro x hx
      simp [PTree.pred, hx]
    have hnode0 : ∀ x, ¬ g l i x = true → (PTree.node l i t0 t1).pred g x = t0.pred g x := by
      intro x hx
      simp [PTree.pred, hx]
    have hA1 : ((S.filter fun x => (PTree.node l i t0 t1).pred g x = e x).filter
        fun x => g l i x = true) = S1.filter fun x => t1.pred g x = e x := by
      ext x
      rw [mem_filter, mem_filter, hS1, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨hx, hp⟩, hg⟩
        exact ⟨⟨hx, hg⟩, by rw [← hnode1 x hg]; exact hp⟩
      · rintro ⟨⟨hx, hg⟩, hp⟩
        exact ⟨⟨hx, by rw [hnode1 x hg]; exact hp⟩, hg⟩
    have hA0 : ((S.filter fun x => (PTree.node l i t0 t1).pred g x = e x).filter
        fun x => ¬ g l i x = true) = S0.filter fun x => t0.pred g x = e x := by
      ext x
      rw [mem_filter, mem_filter, hS0, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨hx, hp⟩, hg⟩
        exact ⟨⟨hx, hg⟩, by rw [← hnode0 x hg]; exact hp⟩
      · rintro ⟨⟨hx, hg⟩, hp⟩
        exact ⟨⟨hx, by rw [hnode0 x hg]; exact hp⟩, hg⟩
    have hagree : ((S.filter fun x => (PTree.node l i t0 t1).pred g x = e x).card : ℝ) =
        (S1.filter fun x => t1.pred g x = e x).card +
          (S0.filter fun x => t0.pred g x = e x).card := by
      rw [← Nat.cast_add, ← hA1, ← hA0, card_filter_add_card_filter_not]
    have key : (S1.Nonempty ∧ θ * S1.card ≤ ((S1.filter fun x => t1.pred g x = e x).card : ℝ)) ∨
        (S0.Nonempty ∧ θ * S0.card ≤ ((S0.filter fun x => t0.pred g x = e x).card : ℝ)) := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨h1, h0⟩ := hcon
      have e1 : S1.Nonempty → ((S1.filter fun x => t1.pred g x = e x).card : ℝ) < θ * S1.card :=
        fun hn => lt_of_not_ge fun hh => h1 ⟨hn, hh⟩
      have e0 : S0.Nonempty → ((S0.filter fun x => t0.pred g x = e x).card : ℝ) < θ * S0.card :=
        fun hn => lt_of_not_ge fun hh => h0 ⟨hn, hh⟩
      rcases S1.eq_empty_or_nonempty with z1 | n1
      · rcases S0.eq_empty_or_nonempty with z0 | n0
        · have : (S.card : ℝ) = 0 := by rw [← hcard, z1, z0]; simp
          have h' : S.card = 0 := by exact_mod_cast this
          exact hS.ne_empty (card_eq_zero.mp h')
        · have := e0 n0
          rw [hagree, ← hcard, z1] at h
          simp only [filter_empty, card_empty, Nat.cast_zero, zero_add] at h
          linarith
      · rcases S0.eq_empty_or_nonempty with z0 | n0
        · have := e1 n1
          rw [hagree, ← hcard, z0] at h
          simp only [filter_empty, card_empty, Nat.cast_zero, add_zero] at h
          linarith
        · have := e1 n1
          have := e0 n0
          rw [hagree, ← hcard] at h
          linarith
    rcases key with ⟨hn, hh⟩ | ⟨hn, hh⟩
    · obtain ⟨p, hp, hne, hle⟩ := ih1 S1 hn hh
      have hf : S.filter (Follows g ((l, i, true) :: p.1)) = S1.filter (Follows g p.1) := by
        ext x
        simp only [mem_filter, hS1, follows_cons, and_assoc]
      refine ⟨((l, i, true) :: p.1, p.2), ?_, ?_⟩
      · simp only [PTree.leaves, List.mem_append, List.mem_map]
        exact Or.inr ⟨p, hp, rfl⟩
      · change (S.filter (Follows g ((l, i, true) :: p.1))).Nonempty ∧ _
        rw [hf]
        exact ⟨hne, hle⟩
    · obtain ⟨p, hp, hne, hle⟩ := ih0 S0 hn hh
      have hf : S.filter (Follows g ((l, i, false) :: p.1)) = S0.filter (Follows g p.1) := by
        ext x
        simp only [mem_filter, hS0, follows_cons, and_assoc, Bool.not_eq_true]
      refine ⟨((l, i, false) :: p.1, p.2), ?_, ?_⟩
      · simp only [PTree.leaves, List.mem_append, List.mem_map]
        exact Or.inl ⟨p, hp, rfl⟩
      · change (S.filter (Follows g ((l, i, false) :: p.1))).Nonempty ∧ _
        rw [hf]
        exact ⟨hne, hle⟩

/-- Branch sequences of a valid tree are valid probe lists no longer than the depth. -/
theorem PTree.leaves_spec (w : ℕ → ℕ) (T : PTree X) (hT : T.Valid w) :
    ∀ p ∈ T.leaves, p.1.length ≤ T.depth ∧ ∀ q ∈ p.1, q.1 < 5 ∧ q.2.1 < w q.1 := by
  induction T with
  | leaf f =>
    intro p hp
    simp only [PTree.leaves, List.mem_singleton] at hp
    subst hp
    simp
  | node l i t0 t1 ih0 ih1 =>
    obtain ⟨hl, hi, h0, h1⟩ := hT
    intro p hp
    simp only [PTree.leaves, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · obtain ⟨a, c⟩ := ih0 h0 p' hp'
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, PTree.depth]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hl, hi⟩
        · exact c q hq
    · obtain ⟨a, c⟩ := ih1 h1 p' hp'
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, PTree.depth]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hl, hi⟩
        · exact c q hq

/-- The Cauchy–Schwarz step: `q` sign functions with pairwise correlations at
most `τ` on `A`, each of correlation at least `2δ` with one sign function,
satisfy `q (4δ² - τ) ≤ 1 - τ`. -/
theorem fiber_bound {Ω : Type} (A : Finset X) (hA : A.Nonempty) (Q : Finset Ω)
    (s : Ω → X → ℝ) (f : X → ℝ) (hs : ∀ i x, s i x * s i x = 1) (hf : ∀ x, f x * f x = 1)
    (τ δ : ℝ) (hτ : τ ≤ 1) (hδ : 0 ≤ δ)
    (hpair : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∑ x ∈ A, s i x * s j x ≤ τ * A.card)
    (hcor : ∀ i ∈ Q, 2 * δ * A.card ≤ ∑ x ∈ A, f x * s i x) :
    (Q.card : ℝ) * (4 * δ ^ 2 - τ) ≤ 1 - τ := by
  set n : ℝ := (A.card : ℝ) with hn
  set q : ℝ := (Q.card : ℝ) with hq
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hA.card_pos
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have h1 : 2 * δ * q * n ≤ ∑ x ∈ A, f x * ∑ i ∈ Q, s i x := by
    calc 2 * δ * q * n = ∑ _i ∈ Q, 2 * δ * n := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Q, ∑ x ∈ A, f x * s i x := sum_le_sum hcor
      _ = ∑ x ∈ A, f x * ∑ i ∈ Q, s i x := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (mul_sum Q (fun i => s i x) (f x)).symm
  have h2 := sum_mul_sq_le_sq_mul_sq A f fun x => ∑ i ∈ Q, s i x
  have hf2 : ∑ x ∈ A, f x ^ 2 = n := by
    rw [sum_congr rfl fun x _ => by rw [sq, hf x], sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ x ∈ A, (∑ i ∈ Q, s i x) ^ 2 ≤ q * q * (τ * n) + q * ((1 - τ) * n) := by
    have hexp : ∀ x, (∑ i ∈ Q, s i x) ^ 2 = ∑ i ∈ Q, ∑ j ∈ Q, s i x * s j x := fun x => by
      rw [sq, sum_mul_sum]
    have hrow : ∀ i ∈ Q, ∑ j ∈ Q, (τ * n + if i = j then (1 - τ) * n else 0) =
        q * (τ * n) + (1 - τ) * n := by
      intro i hi
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ← hq]
      simp only [hi, ↓reduceIte]
    calc ∑ x ∈ A, (∑ i ∈ Q, s i x) ^ 2 = ∑ i ∈ Q, ∑ j ∈ Q, ∑ x ∈ A, s i x * s j x := by
          rw [sum_congr rfl fun x _ => hexp x, sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ i ∈ Q, ∑ j ∈ Q, (τ * n + if i = j then (1 - τ) * n else 0) := by
          refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
          by_cases hij : i = j
          · subst hij
            rw [sum_congr rfl fun x _ => hs i x, sum_const, nsmul_eq_mul, mul_one]
            simp only [↓reduceIte]
            rw [← hn]
            linarith
          · simp only [hij, ↓reduceIte, add_zero]
            exact hpair i hi j hj hij
      _ = q * q * (τ * n) + q * ((1 - τ) * n) := by
          rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul, ← hq]
          ring
  have h4 : (2 * δ * q * n) ^ 2 ≤ n * (q * q * (τ * n) + q * ((1 - τ) * n)) := by
    calc (2 * δ * q * n) ^ 2 ≤ (∑ x ∈ A, f x * ∑ i ∈ Q, s i x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ (∑ x ∈ A, f x ^ 2) * ∑ x ∈ A, (∑ i ∈ Q, s i x) ^ 2 := h2
      _ ≤ _ := by rw [hf2]; exact mul_le_mul_of_nonneg_left h3 hn0.le
  rcases hq0.eq_or_lt with hz | hpos
  · rw [← hz]; linarith
  · have h5 : n ^ 2 * q * (q * (4 * δ ^ 2 - τ) - (1 - τ)) ≤ 0 := by nlinarith
    have h6 : 0 < n ^ 2 * q := by positivity
    have h7 : q * (4 * δ ^ 2 - τ) - (1 - τ) ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos h6 hc
      linarith
    linarith

theorem tableSign_mul_self (c : Bool) : tableSign c * tableSign c = 1 := by
  cases c <;> simp [tableSign]

/-- Agreement at least `1/2 + δ` gives sign correlation at least `2δ`. -/
theorem corr_of_agree (A : Finset X) (f e : X → Bool) (δ : ℝ)
    (h : (1 / 2 + δ) * A.card ≤ ((A.filter fun x => f x = e x).card : ℝ)) :
    2 * δ * A.card ≤ ∑ x ∈ A, tableSign (f x) * tableSign (e x) := by
  have hpt : ∀ x, tableSign (f x) * tableSign (e x) =
      2 * (if f x = e x then (1 : ℝ) else 0) - 1 := by
    intro x
    cases f x <;> cases e x <;> simp [tableSign] <;> norm_num
  rw [sum_congr rfl fun x _ => hpt x, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
    nsmul_eq_mul, mul_one]
  linarith

theorem sum_le_of_pairBias {b B : ℕ} (C : Circuit b B 6) (A : Finset (Fin B → Word b))
    (Y Y' : Word b → Bool) (τ : ℝ) (h : pairBias C A Y Y' ≤ τ) :
    ∑ x ∈ A, tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x)) ≤ τ * A.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold pairBias at h
  rw [expect_eq_sum_div_card] at h
  have := (le_abs_self _).trans h
  rwa [div_le_iff₀ hn] at this

variable {b B : ℕ}

/-- The two counting statements behind "Cost per path". -/
theorem cost_aux (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h : ℕ) (τ : ℝ) (hτ1 : τ < 1) (hsep : Separated C free pin h τ)
    (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (δ : ℝ) (hδ : 0 < δ) :
    (((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) * (4 * δ ^ 2 - τ) ≤
        𝓛.card * (1 - τ)) ∧
      (1 / 2 - δ < (1 - τ) / 4 →
        (univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card ≤ 𝓛.card) := by
  set G := univ.filter fun Y => Selects C free pin h 𝓛 δ Y with hG
  let R : (Word b → Bool) → Finset (Fin B → Word b) × ((Fin B → Word b) → Bool) → Prop :=
    fun Y pr => pr ∈ 𝓛 ∧ pr.1.Nonempty ∧
      (∃ ps, ProbesValid C ps ∧ ps.length ≤ h ∧ pr.1 = pathDomain C free pin Y ps) ∧
      (1 / 2 + δ) * pr.1.card ≤ ((pr.1.filter fun x => pr.2 x = C.eval (Y, x)).card : ℝ)
  have hR : ∀ Y, Y ∈ G → ∃ pr, R Y pr := by
    intro Y hY
    obtain ⟨T, hT, hd, hleaf, hag⟩ := (mem_filter.mp hY).2
    have hcube : (cube free pin).Nonempty :=
      ⟨pin, by simp [cube]⟩
    obtain ⟨p, hp, hne, hle⟩ :=
      PTree.exists_leaf (fun l i x => C.vals (Y, x) 6 l i) (fun x => C.eval (Y, x)) (1 / 2 + δ) T
        (cube free pin) hcube hag
    have hdom : (cube free pin).filter (Follows (fun l i x => C.vals (Y, x) 6 l i) p.1) =
        pathDomain C free pin Y p.1 := by
      ext x
      simp only [mem_filter, pathDomain, Follows]
    rw [hdom] at hne hle
    obtain ⟨hlen, hval⟩ := PTree.leaves_spec C.width T hT p hp
    exact ⟨(pathDomain C free pin Y p.1, p.2), hleaf p hp hne, hne,
      ⟨p.1, hval, hlen.trans hd, rfl⟩, hle⟩
  choose! Φ hΦ using hR
  have hmaps : ∀ Y ∈ G, Φ Y ∈ 𝓛 := fun Y hY => (hΦ Y hY).1
  have hpairs : ∀ Y ∈ G, ∀ Y' : Word b → Bool, Y ≠ Y' →
      ∑ x ∈ (Φ Y).1, tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x)) ≤
        τ * (Φ Y).1.card := by
    intro Y hY Y' hne
    obtain ⟨-, -, ⟨ps, hv, hl, hdom⟩, -⟩ := hΦ Y hY
    rw [hdom]
    exact sum_le_of_pairBias C _ Y Y' τ (hsep Y ps hv hl Y Y' hne)
  have hcorr : ∀ Y ∈ G, 2 * δ * (Φ Y).1.card ≤
      ∑ x ∈ (Φ Y).1, tableSign ((Φ Y).2 x) * tableSign (C.eval (Y, x)) :=
    fun Y hY => corr_of_agree _ _ _ δ (hΦ Y hY).2.2.2
  constructor
  · have hfib : ∀ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) * (4 * δ ^ 2 - τ) ≤ 1 - τ := by
      intro pr _
      rcases (G.filter fun Y => Φ Y = pr).eq_empty_or_nonempty with hz | ⟨Y₁, hY₁⟩
      · rw [hz]; simp; linarith
      have hA : pr.1.Nonempty := by
        obtain ⟨hY₁G, rfl⟩ := mem_filter.mp hY₁
        exact (hΦ Y₁ hY₁G).2.1
      refine fiber_bound pr.1 hA (G.filter fun Y => Φ Y = pr)
        (fun Y x => tableSign (C.eval (Y, x))) (fun x => tableSign (pr.2 x))
        (fun Y x => tableSign_mul_self _) (fun x => tableSign_mul_self _) τ δ hτ1.le hδ.le ?_ ?_
      · intro Y hY Y' _ hne
        obtain ⟨hYG, rfl⟩ := mem_filter.mp hY
        exact hpairs Y hYG Y' hne
      · intro Y hY
        obtain ⟨hYG, rfl⟩ := mem_filter.mp hY
        exact hcorr Y hYG
    have hsum : (G.card : ℝ) = ∑ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hmaps]
      push_cast
      rfl
    rw [hsum, sum_mul]
    calc ∑ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) * (4 * δ ^ 2 - τ)
        ≤ ∑ _pr ∈ 𝓛, (1 - τ) := sum_le_sum hfib
      _ = 𝓛.card * (1 - τ) := by rw [sum_const, nsmul_eq_mul]
  · intro herr
    refine card_le_card_of_injOn Φ hmaps ?_
    intro Y hY Y' hY' heq
    by_contra hne
    have hY : Y ∈ G := hY
    have hY' : Y' ∈ G := hY'
    have hA : (Φ Y).1.Nonempty := (hΦ Y hY).2.1
    have hn : (0 : ℝ) < (Φ Y).1.card := by exact_mod_cast hA.card_pos
    have c1 := hcorr Y hY
    have c2 := hcorr Y' hY'
    rw [← heq] at c2
    have p1 := hpairs Y hY Y' hne
    have hpt : ∀ x, tableSign ((Φ Y).2 x) * tableSign (C.eval (Y, x)) +
        tableSign ((Φ Y).2 x) * tableSign (C.eval (Y', x)) - 1 ≤
        tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x)) := by
      intro x
      cases (Φ Y).2 x <;> cases C.eval (Y, x) <;> cases C.eval (Y', x) <;>
        simp [tableSign] <;> norm_num
    have hs := sum_le_sum fun x (_ : x ∈ (Φ Y).1) => hpt x
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hs
    nlinarith

end Thm6

open Thm6

/-- **Cost per path.** -/
theorem theorem6Cost : Theorem6Cost := by
  intro b B C free pin h τ _ hτ1 hsep 𝓛 α δ hδ _ hα
  obtain ⟨h1, h2⟩ := cost_aux C free pin h τ hτ1 hsep 𝓛 δ hδ
  have hM : (0 : ℝ) < 2 ^ 2 ^ b := by positivity
  constructor
  · intro hτ
    rw [div_le_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_right hα (by linarith)).trans h1
  · intro herr
    exact hα.trans (by exact_mod_cast h2 herr)

/-- **Path budget in nats.** -/
theorem theorem6Budget : Theorem6Budget := by
  intro α δ hα hδ hδ2
  refine ⟨-Real.log (2 * α * δ ^ 2), ?_⟩
  intro b B C free pin h τ _ hτ hsep 𝓛 hsel
  have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hτ1 : τ < 1 := by linarith
  obtain ⟨h1, -⟩ := cost_aux C free pin h τ hτ1 hsep 𝓛 δ hδ
  have hM : (0 : ℝ) < 2 ^ 2 ^ b := by positivity
  have hpos : 0 < 2 * α * δ ^ 2 := by positivity
  have hle : 2 * α * δ ^ 2 * 2 ^ 2 ^ b ≤ 𝓛.card := by
    have a1 : α * 2 ^ 2 ^ b * (4 * δ ^ 2 - τ) ≤ 𝓛.card * (1 - τ) :=
      (mul_le_mul_of_nonneg_right hsel (by linarith)).trans h1
    have a2 : (𝓛.card : ℝ) * (1 - τ) ≤ 𝓛.card := by
      have : (0 : ℝ) ≤ 𝓛.card := by positivity
      nlinarith
    have a3 : α * 2 ^ 2 ^ b * (2 * δ ^ 2) ≤ α * 2 ^ 2 ^ b * (4 * δ ^ 2 - τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_mul hpos.ne' hM.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

end

end SelectiveLookup
