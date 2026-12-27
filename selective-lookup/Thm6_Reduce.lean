module

public import Thm6_Net

/-!
# Theorem 6: from affine pieces to paths

This is the paragraph "From translates to paths" of the proof, up to the
affine pieces. For a typed net, a probe of an address gate is one equation, a
probe of a table gate is constant on the address cube, and a probe of an AND
is resolved by revealing its address factors. So every path domain of at most
`h` probes is a disjoint union of sets cut out of the cube by at most `k h`
equations "address gate = value" (`Net.dom`), and a bias bound on all such sets
(`Net.AffSep`) gives the separation property (`separated_of_affSep`).

`CoreExistence` is the remaining statement about nets, and
`main_of_core : CoreExistence → Theorem6Main`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

theorem ite_pos' {c : Prop} [Decidable c] {α : Type} (h : c) (a b : α) :
    (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

theorem ite_neg' {c : Prop} [Decidable c] {α : Type} (h : ¬c) (a b : α) :
    (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

theorem sum_list_map_comm {X β : Type} (S : Finset X) (fam : List β) (g : X → β → ℝ) :
    ∑ x ∈ S, (fam.map (g x)).sum = (fam.map fun e => ∑ x ∈ S, g x e).sum := by
  induction fam with
  | nil => simp
  | cons e fam ih => simp [sum_add_distrib, ih]

theorem list_abs_sum_le {β : Type} (l : List β) (g c : β → ℝ) (h : ∀ e ∈ l, |g e| ≤ c e) :
    |(l.map g).sum| ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans
      (add_le_add (h e List.mem_cons_self) (ih fun e' he' => h e' (List.mem_cons_of_mem _ he')))

/-- The abstract splitting argument: if every probe is a disjoint union of
conjunctions of at most `k` atoms, a bound on all sets cut out by at most `t`
atoms gives the bound on all sets cut out by probes. -/
theorem split_bound {X α π : Type} (S : Finset X) (sat : α → X → Prop) (holds : π → X → Prop)
    (good : α → Prop) (k t : ℕ) (f : X → ℝ) (τ : ℝ)
    (D : List α → Finset X) (hD : ∀ es x, x ∈ D es ↔ x ∈ S ∧ ∀ e ∈ es, sat e x)
    (hbase : ∀ es : List α, (∀ e ∈ es, good e) → es.length ≤ t →
      |∑ x ∈ D es, f x| ≤ τ * ((D es).card : ℝ))
    (ps : List π) :
    (∀ p ∈ ps, ∃ fam : List (List α), (∀ e ∈ fam, e.length ≤ k ∧ ∀ a ∈ e, good a) ∧
        ∀ x ∈ S, (if holds p x then (1 : ℝ) else 0) =
          (fam.map fun e => if (∀ a ∈ e, sat a x) then (1 : ℝ) else 0).sum) →
    ∀ es : List α, (∀ e ∈ es, good e) → es.length + k * ps.length ≤ t →
      |∑ x ∈ S.filter (fun x => (∀ e ∈ es, sat e x) ∧ ∀ p ∈ ps, holds p x), f x| ≤
        τ * ((S.filter fun x => (∀ e ∈ es, sat e x) ∧ ∀ p ∈ ps, holds p x).card : ℝ) := by
  induction ps with
  | nil =>
    intro _ es hg hl
    have e : S.filter (fun x => (∀ e ∈ es, sat e x) ∧ ∀ p ∈ ([] : List π), holds p x) = D es := by
      ext x
      rw [mem_filter, hD]
      simp
    rw [e]
    exact hbase es hg (by simpa using hl)
  | cons p ps ih =>
    intro hsplit es hg hl
    obtain ⟨fam, hfam, hid⟩ := hsplit p List.mem_cons_self
    have ih' := ih fun q hq => hsplit q (List.mem_cons_of_mem _ hq)
    have key : ∀ F : X → ℝ,
        ∑ x ∈ S.filter (fun x => (∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x), F x =
          (fam.map fun e => ∑ x ∈ S.filter
            (fun x => (∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x), F x).sum := by
      intro F
      rw [sum_filter]
      have hx : ∀ x ∈ S,
          (if ((∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x) then F x else 0) =
            (fam.map fun e =>
              if ((∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x) then F x else 0).sum := by
        intro x hxS
        by_cases hAB : (∀ e ∈ es, sat e x) ∧ ∀ q ∈ ps, holds q x
        · have h1 : ∀ e : List α,
              (if ((∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x) then F x else 0) =
                (if (∀ a ∈ e, sat a x) then (1 : ℝ) else 0) * F x := by
            intro e
            by_cases he : ∀ a ∈ e, sat a x
            · have : (∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x :=
                ⟨fun a ha => (List.mem_append.mp ha).elim (he a) (hAB.1 a), hAB.2⟩
              rw [ite_pos' this, ite_pos' he, one_mul]
            · have : ¬((∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x) :=
                fun h => he fun a ha => h.1 a (List.mem_append_left _ ha)
              rw [ite_neg' this, ite_neg' he, zero_mul]
          rw [List.map_congr_left fun e _ => h1 e, List.sum_map_mul_right, ← hid x hxS]
          by_cases hpx : holds p x
          · have : (∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x :=
              ⟨hAB.1, fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hpx) (hAB.2 q)⟩
            rw [ite_pos' this, ite_pos' hpx, one_mul]
          · have : ¬((∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x) :=
              fun h => hpx (h.2 p List.mem_cons_self)
            rw [ite_neg' this, ite_neg' hpx, zero_mul]
        · have h0 : ¬((∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x) :=
            fun h => hAB ⟨h.1, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
          rw [ite_neg' h0]
          have h1 : ∀ e : List α,
              (if ((∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x) then F x else 0) = 0 :=
            fun e => ite_neg' (fun h => hAB ⟨fun a ha => h.1 a (List.mem_append_right _ ha), h.2⟩)
              _ _
          rw [List.map_congr_left fun e _ => h1 e]
          simp
      rw [sum_congr rfl hx, sum_list_map_comm]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [sum_filter]
    have hcard : ((S.filter fun x => (∀ e ∈ es, sat e x) ∧ ∀ q ∈ p :: ps, holds q x).card : ℝ) =
        (fam.map fun e => ((S.filter
          fun x => (∀ a ∈ e ++ es, sat a x) ∧ ∀ q ∈ ps, holds q x).card : ℝ)).sum := by
      have := key fun _ => 1
      simpa using this
    rw [key f, hcard, ← List.sum_map_mul_left]
    refine list_abs_sum_le fam _ _ fun e he => ?_
    have hlen : (e ++ es).length + k * ps.length ≤ t := by
      have := (hfam e he).1
      rw [List.length_cons, Nat.mul_succ] at hl
      rw [List.length_append]
      omega
    exact ih' (e ++ es)
      (fun a ha => (List.mem_append.mp ha).elim ((hfam e he).2 a) (hg a)) hlen

/-- `split_bound` for any finset with the right members. -/
theorem split_bound' {X α π : Type} (S : Finset X) (sat : α → X → Prop) (holds : π → X → Prop)
    (good : α → Prop) (k t : ℕ) (f : X → ℝ) (τ : ℝ)
    (D : List α → Finset X) (hD : ∀ es x, x ∈ D es ↔ x ∈ S ∧ ∀ e ∈ es, sat e x)
    (hbase : ∀ es : List α, (∀ e ∈ es, good e) → es.length ≤ t →
      |∑ x ∈ D es, f x| ≤ τ * ((D es).card : ℝ))
    (ps : List π)
    (hsplit : ∀ p ∈ ps, ∃ fam : List (List α), (∀ e ∈ fam, e.length ≤ k ∧ ∀ a ∈ e, good a) ∧
        ∀ x ∈ S, (if holds p x then (1 : ℝ) else 0) =
          (fam.map fun e => if (∀ a ∈ e, sat a x) then (1 : ℝ) else 0).sum)
    (hlen : k * ps.length ≤ t) (Dps : Finset X)
    (hDps : ∀ x, x ∈ Dps ↔ x ∈ S ∧ ∀ p ∈ ps, holds p x) :
    |∑ x ∈ Dps, f x| ≤ τ * (Dps.card : ℝ) := by
  have e : Dps = S.filter fun x => (∀ e ∈ ([] : List α), sat e x) ∧ ∀ p ∈ ps, holds p x := by
    ext x
    rw [mem_filter, hDps]
    simp
  rw [e]
  exact split_bound S sat holds good k t f τ D hD hbase ps hsplit []
    (fun e he => absurd he List.not_mem_nil) (by simpa using hlen)

/-! ### Splitting the probes of a typed net -/

/-- The cases "the AND of the gates `r` of layer 3 is zero": the first zero. -/
def famF : List ℕ → List (List Probe)
  | [] => []
  | s :: r => [(3, s, false)] :: (famF r).map fun e => (3, s, true) :: e

theorem famF_spec (r : List ℕ) :
    ∀ e ∈ famF r, e.length ≤ r.length ∧ ∀ a ∈ e, ∃ s ∈ r, ∃ c, a = (3, s, c) := by
  induction r with
  | nil => intro e he; simp [famF] at he
  | cons s r ih =>
    intro e he
    simp only [famF, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · refine ⟨by simp, fun a ha => ?_⟩
      rw [List.mem_singleton] at ha
      exact ⟨s, List.mem_cons_self, false, ha⟩
    · obtain ⟨h1, h2⟩ := ih e' he'
      refine ⟨by simp only [List.length_cons]; omega, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨s, List.mem_cons_self, true, rfl⟩
      · obtain ⟨s', hs', c, rfl⟩ := h2 a ha
        exact ⟨s', List.mem_cons_of_mem _ hs', c, rfl⟩

theorem famF_sum (v : ℕ → Bool) (satP : Probe → Prop) (hsat : ∀ s c, satP (3, s, c) ↔ v s = c)
    (r : List ℕ) :
    (if r.all v = false then (1 : ℝ) else 0) =
      ((famF r).map fun e => if (∀ a ∈ e, satP a) then (1 : ℝ) else 0).sum := by
  induction r with
  | nil => simp [famF]
  | cons s r ih =>
    have hcons : ∀ e : List Probe,
        (if (∀ a ∈ (3, s, true) :: e, satP a) then (1 : ℝ) else 0) =
          (if v s = true then (1 : ℝ) else 0) * (if (∀ a ∈ e, satP a) then (1 : ℝ) else 0) := by
      intro e
      simp only [List.forall_mem_cons, hsat]
      by_cases h1 : v s = true
      · by_cases h2 : ∀ a ∈ e, satP a
        · rw [ite_pos' (⟨h1, h2⟩ : v s = true ∧ ∀ a ∈ e, satP a), ite_pos' h1, ite_pos' h2,
            one_mul]
        · rw [ite_neg' (fun h : v s = true ∧ ∀ a ∈ e, satP a => h2 h.2), ite_pos' h1,
            ite_neg' h2, mul_zero]
      · rw [ite_neg' (fun h : v s = true ∧ ∀ a ∈ e, satP a => h1 h.1), ite_neg' h1, zero_mul]
    have hsing : (if (∀ a ∈ [((3 : ℕ), s, false)], satP a) then (1 : ℝ) else 0) =
        if v s = false then (1 : ℝ) else 0 := by
      simp only [List.forall_mem_cons, hsat, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
    simp only [famF, List.map_cons, List.sum_cons, List.map_map, List.all_cons]
    rw [hsing]
    have : ((fun e => if (∀ a ∈ e, satP a) then (1 : ℝ) else 0) ∘ fun e => (3, s, true) :: e) =
        fun e => (if v s = true then (1 : ℝ) else 0) *
          (if (∀ a ∈ e, satP a) then (1 : ℝ) else 0) := by
      funext e
      simp only [Function.comp]
      convert hcons e
    rw [this, List.sum_map_mul_left, ← ih]
    rcases Bool.eq_false_or_eq_true (v s) with h | h <;>
      rcases Bool.eq_false_or_eq_true (r.all v) with h' | h' <;> simp [h, h']

variable {b B : ℕ}

namespace Net

variable (N : Net b B)

/-- The set cut out of the free cube by the equations `es` "gate = value",
the gates evaluated at the zero table. -/
def dom (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (es : List Probe) :
    Finset (Fin B → Word b) :=
  (cube free pin).filter fun x => ∀ e ∈ es, N.val (zeroTable, x) e.1 e.2.1 = e.2.2

/-- Equations on address gates of the linear layers. -/
def AddrProbes (es : List Probe) : Prop :=
  ∀ e ∈ es, e.1 ≤ 3 ∧ e.2.1 < N.width e.1 ∧ N.AddrDep e.1 e.2.1

/-- On every set cut out of the free cube by at most `t` equations on address
gates of the linear layers, every nonzero table has bias at most `τ`. -/
def AffSep (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t : ℕ) (τ : ℝ) : Prop :=
  ∀ es : List Probe, N.AddrProbes es → es.length ≤ t → ∀ y : Word b → Bool, y ≠ zeroTable →
    |∑ x ∈ N.dom free pin es, tableSign (N.val (y, x) 5 0)| ≤ τ * ((N.dom free pin es).card : ℝ)

/-- A probe of a typed net is a disjoint union of conjunctions of at most `k`
equations on address gates. -/
theorem probe_split {k : ℕ} (hN : N.WF) (hT : N.Typed k) (hk : 1 ≤ k) (Y₀ : Word b → Bool)
    (p : Probe) (hp : p.1 < 5 ∧ p.2.1 < N.width p.1) :
    ∃ fam : List (List Probe), (∀ e ∈ fam, e.length ≤ k ∧ N.AddrProbes e) ∧
      ∀ x : Fin B → Word b, (if N.val (Y₀, x) p.1 p.2.1 = p.2.2 then (1 : ℝ) else 0) =
        (fam.map fun e =>
          if (∀ a ∈ e, N.val (zeroTable, x) a.1 a.2.1 = a.2.2) then (1 : ℝ) else 0).sum := by
  obtain ⟨l, i, ans⟩ := p
  obtain ⟨hl, hi⟩ := hp
  simp only at hl hi ⊢
  -- a probe whose answer does not depend on `x`
  have hconst : ∀ Q : Prop, (∀ x : Fin B → Word b, N.val (Y₀, x) l i = ans ↔ Q) →
      ∃ fam : List (List Probe), (∀ e ∈ fam, e.length ≤ k ∧ N.AddrProbes e) ∧
      ∀ x : Fin B → Word b, (if N.val (Y₀, x) l i = ans then (1 : ℝ) else 0) =
        (fam.map fun e =>
          if (∀ a ∈ e, N.val (zeroTable, x) a.1 a.2.1 = a.2.2) then (1 : ℝ) else 0).sum := by
    intro Q hQ
    by_cases hq : Q
    · refine ⟨[[]], ?_, fun x => ?_⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        exact ⟨Nat.zero_le _, fun a ha => absurd ha List.not_mem_nil⟩
      · rw [ite_pos' ((hQ x).mpr hq)]
        simp
    · refine ⟨[], fun e he => absurd he List.not_mem_nil, fun x => ?_⟩
      rw [ite_neg' fun h => hq ((hQ x).mp h)]
      simp
  by_cases h4 : l = 4
  · subst h4
    obtain ⟨s₀, rest, hsrc, hlen, ht, ha, hval⟩ := N.val_and_typed hT hi
    have hrest : ∀ s ∈ rest, s < N.width 3 := by
      intro s hs
      have := hN 4 (by norm_num) le_rfl i hi s (by rw [hsrc]; exact List.mem_cons_of_mem _ hs)
      simpa using this
    cases hc : N.val (Y₀, fun _ _ => false) 3 s₀
    · refine hconst (false = ans) fun x => ?_
      rw [hval, ht Y₀ x (fun _ _ => false), hc]
      simp
    · have hv : ∀ x : Fin B → Word b,
          N.val (Y₀, x) 4 i = rest.all (N.val (zeroTable, x) 3) := by
        intro x
        rw [hval, ht Y₀ x (fun _ _ => false), hc]
        simp
      cases ans
      · refine ⟨famF rest, ?_, fun x => ?_⟩
        · intro e he
          obtain ⟨h1, h2⟩ := famF_spec rest e he
          refine ⟨h1.trans hlen, fun a haa => ?_⟩
          obtain ⟨s, hs, c, rfl⟩ := h2 a haa
          exact ⟨le_rfl, hrest s hs, ha s hs⟩
        · rw [hv]
          convert famF_sum (N.val (zeroTable, x) 3)
            (fun a => N.val (zeroTable, x) a.1 a.2.1 = a.2.2) (fun s c => Iff.rfl) rest
      · refine ⟨[rest.map fun s => (3, s, true)], ?_, fun x => ?_⟩
        · intro e he
          rw [List.mem_singleton] at he
          subst he
          refine ⟨by simpa using hlen, fun a haa => ?_⟩
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp haa
          exact ⟨le_rfl, hrest s hs, ha s hs⟩
        · rw [hv]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.forall_mem_map, List.all_eq_true]
  · have hl3 : l ≤ 3 := by omega
    rcases hT.low l hl3 i hi with had | htd
    · refine ⟨[[(l, i, ans)]], ?_, fun x => ?_⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        refine ⟨by simpa using hk, fun a haa => ?_⟩
        rw [List.mem_singleton] at haa
        subst haa
        exact ⟨hl3, hi, had⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        rw [had Y₀ zeroTable x]
    · refine hconst (N.val (Y₀, fun _ _ => false) l i = ans) fun x => ?_
      rw [htd Y₀ x (fun _ _ => false)]

theorem tableSign_xor (a c : Bool) : tableSign (xor a c) = tableSign a * tableSign c := by
  cases a <;> cases c <;> simp [tableSign]

/-- **From affine pieces to paths.** -/
theorem separated_of_affSep {k : ℕ} (hN : N.WF) (hT : N.Typed k) (hk : 1 ≤ k)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hA : N.AffSep free pin (k * h) τ) : Separated N.circuit free pin h τ := by
  intro Y₀ ps hv hlen Y Y' hne
  set y : Word b → Bool := fun u => xor (Y u) (Y' u) with hy
  have hy0 : y ≠ zeroTable := by
    intro h0
    apply hne
    funext u
    have := congrFun h0 u
    simp only [hy, zeroTable] at this
    cases hYu : Y u <;> cases hYu' : Y' u <;> simp_all
  have hsum : ∀ x, tableSign (N.circuit.eval (Y, x)) * tableSign (N.circuit.eval (Y', x)) =
      tableSign (N.val (y, x) 5 0) := by
    intro x
    rw [N.circuit_eval hN, N.circuit_eval hN, hy, N.out_add hT, tableSign_xor]
  have hdom : ∀ x, x ∈ pathDomain N.circuit free pin Y₀ ps ↔
      x ∈ cube free pin ∧ ∀ p ∈ ps, N.val (Y₀, x) p.1 p.2.1 = p.2.2 := by
    intro x
    simp only [pathDomain, mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
    obtain ⟨h1, h2⟩ := hv p hp
    have h5 : p.1 ≠ 5 := by omega
    rw [N.circuit_vals hN (Y₀, x) p.1 (by omega) p.2.1 (by simpa [circuit, cwidth, h5] using h2)]
  have hbound := split_bound' (cube free pin)
    (fun (e : Probe) (x : Fin B → Word b) => N.val (zeroTable, x) e.1 e.2.1 = e.2.2)
    (fun (p : Probe) (x : Fin B → Word b) => N.val (Y₀, x) p.1 p.2.1 = p.2.2)
    (fun e : Probe => e.1 ≤ 3 ∧ e.2.1 < N.width e.1 ∧ N.AddrDep e.1 e.2.1) k (k * h)
    (fun x => tableSign (N.val (y, x) 5 0)) τ (N.dom free pin)
    (fun es x => by simp [dom])
    (fun es hg hl => hA es hg hl y hy0) ps
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hv p hp
      have h5 : p.1 ≠ 5 := by omega
      obtain ⟨fam, hf1, hf2⟩ := N.probe_split hN hT hk Y₀ p
        ⟨h1, by simpa [circuit, cwidth, h5] using h2⟩
      exact ⟨fam, hf1, fun x _ => by convert hf2 x⟩)
    (Nat.mul_le_mul_left k hlen) (pathDomain N.circuit free pin Y₀ ps) hdom
  unfold pairBias
  rw [expect_eq_sum_div_card, sum_congr rfl fun x _ => hsum x]
  rcases (pathDomain N.circuit free pin Y₀ ps).eq_empty_or_nonempty with he | hne'
  · rw [he]
    simpa using hτ
  · have hpos : (0 : ℝ) < (pathDomain N.circuit free pin Y₀ ps).card := by
      exact_mod_cast hne'.card_pos
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hbound

end Net

/-- **What remains of Theorem 6**: nets of linear size all of whose affine
pieces have small bias. For every `k ≥ 2` and `C₀` there are constants such
that for all large `b` and `B ≤ C₀ M / b` there is a well-formed typed net with
at most `C_w M` wires such that, for every set of free address bits and every
`t` with `2 t ≤ m` and `min(m - t, d₁) ≥ x₀ + B_k ℓ_k`, on every set cut out of
the free cube by at most `t` equations on address gates of the linear layers,
every nonzero table has bias at most `2^(-c_k (min(m - t, d₁) - x₀))`. -/
def CoreExistence : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∃ N : Net b B, N.WF ∧ N.Typed k ∧ (N.wireCount : ℝ) ≤ Cw * 2 ^ b ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t : ℕ),
          2 * (t : ℝ) ≤ mOf b free.card →
          x0 k b + Bk * ell k b ≤ min ((mOf b free.card : ℝ) - t) (d1 k b) →
          N.AffSep free pin t
            ((2 : ℝ) ^ (-(ck * (min ((mOf b free.card : ℝ) - t) (d1 k b) - x0 k b))))

/-- The reduction of `Theorem6Main` to `CoreExistence`. -/
theorem main_of_core (hcore : CoreExistence) : Theorem6Main := by
  intro k hk C₀ hC₀
  obtain ⟨Bk, hBk, ck, hck, Cw, hCw, b₀, hb₀⟩ := hcore k hk C₀ hC₀
  refine ⟨Bk, hBk, ck, hck, Cw, hCw, b₀, fun b hb B hB => ?_⟩
  obtain ⟨N, hN, hT, hW, hsep⟩ := hb₀ b hb B hB
  refine ⟨N.circuit, N.shape hN hT, by rw [N.totalWires_eq]; exact hW, N.twoFunctions hN hT, ?_⟩
  intro free pin h h1 h2
  have e : ((k * h : ℕ) : ℝ) = (k : ℝ) * h := by push_cast; ring
  have hA := hsep free pin (k * h) (by rw [e]; exact h1) (by rw [e]; exact h2)
  rw [e] at hA
  exact N.separated_of_affSep hN hT (by omega) free pin h _ (Real.rpow_nonneg zero_le_two _) hA

end Thm6

end

end SelectiveLookup
