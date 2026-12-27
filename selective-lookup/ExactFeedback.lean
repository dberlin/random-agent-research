module

public import Mathlib

/-!
# Theorem 10: exact communication without probes

The encoder holds an input `e : E` (the addresses), which matters only through a
vector `odd e` over the two-element field (its odd set). The decoder holds the
table `g`, a vector over the same field. The answer bit is the inner product
`odd e ⬝ᵥ g`. A public binary protocol tree specifies the next speaker by the
transcript; the decoder outputs at a leaf. Local computation is free. There are
no private probes. The forward cost is the worst-case number of encoder bits,
the feedback cost the worst-case number of decoder bits.

Protocols are deterministic: for zero error, the coins of a randomized protocol
can be fixed, as in the paper.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Matrix Module

/-- Binary vectors indexed by the table labels. -/
abbrev Vec (ι : Type) := ι → ZMod 2

/-- A public binary protocol tree. At `enc` the encoder sends one bit, at `dec`
the decoder sends one bit, and at a `leaf` the decoder outputs. The `false`
child is listed first. -/
inductive Proto (E G : Type) : Type
  | leaf (out : G → ZMod 2)
  | enc (f : E → Bool) (l r : Proto E G)
  | dec (f : G → Bool) (l r : Proto E G)

namespace Proto

variable {E G : Type}

/-- The output on an input pair. -/
def run : Proto E G → E → G → ZMod 2
  | leaf out, _, g => out g
  | enc f l r, e, g => if f e then r.run e g else l.run e g
  | dec f l r, e, g => if f g then r.run e g else l.run e g

/-- Worst-case number of encoder bits. -/
def fwd : Proto E G → ℕ
  | leaf _ => 0
  | enc _ l r => 1 + max l.fwd r.fwd
  | dec _ l r => max l.fwd r.fwd

/-- Worst-case number of decoder bits. -/
def fb : Proto E G → ℕ
  | leaf _ => 0
  | enc _ l r => max l.fb r.fb
  | dec _ l r => 1 + max l.fb r.fb

theorem run_eq_of_fwd_eq_zero : ∀ (P : Proto E G), P.fwd = 0 →
    ∀ e e' g, P.run e g = P.run e' g
  | leaf _, _, _, _, _ => rfl
  | enc _ _ _, h, _, _, _ => by simp only [fwd] at h; omega
  | dec f l r, h, e, e', g => by
    simp only [fwd] at h
    simp only [run]
    rw [run_eq_of_fwd_eq_zero l (by omega) e e' g, run_eq_of_fwd_eq_zero r (by omega) e e' g]

/-- The encoder sends `k` bits, then continues. -/
def encSend : (k : ℕ) → (E → (Fin k → Bool)) → ((Fin k → Bool) → Proto E G) → Proto E G
  | 0, _, cont => cont Fin.elim0
  | k + 1, m, cont =>
    enc (fun e => m e 0)
      (encSend k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons false t)))
      (encSend k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons true t)))

theorem run_encSend : ∀ (k : ℕ) (m : E → (Fin k → Bool)) (cont : (Fin k → Bool) → Proto E G)
    (e : E) (g : G), (encSend k m cont).run e g = (cont (m e)).run e g
  | 0, m, cont, e, g => by
    simp only [encSend]
    rw [Subsingleton.elim (m e) Fin.elim0]
  | k + 1, m, cont, e, g => by
    have hc : (Fin.cons (m e 0) (Fin.tail (m e)) : Fin (k + 1) → Bool) = m e :=
      Fin.cons_self_tail _
    simp only [encSend, run]
    cases h : m e 0
    · rw [h] at hc
      simp only [Bool.false_eq_true, ite_false]
      rw [run_encSend k, hc]
    · rw [h] at hc
      simp only [ite_true]
      rw [run_encSend k, hc]

theorem fwd_encSend_le : ∀ (k : ℕ) (m : E → (Fin k → Bool))
    (cont : (Fin k → Bool) → Proto E G) (a : ℕ), (∀ t, (cont t).fwd ≤ a) →
    (encSend k m cont).fwd ≤ k + a
  | 0, _, cont, a, h => by simpa only [encSend, zero_add] using h _
  | k + 1, m, cont, a, h => by
    have h0 := fwd_encSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons false t)) a
      (fun t => h _)
    have h1 := fwd_encSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons true t)) a
      (fun t => h _)
    simp only [encSend, fwd]
    omega

theorem fb_encSend_le : ∀ (k : ℕ) (m : E → (Fin k → Bool))
    (cont : (Fin k → Bool) → Proto E G) (a : ℕ), (∀ t, (cont t).fb ≤ a) →
    (encSend k m cont).fb ≤ a
  | 0, _, cont, a, h => by simpa only [encSend] using h _
  | k + 1, m, cont, a, h => by
    have h0 := fb_encSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons false t)) a
      (fun t => h _)
    have h1 := fb_encSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons true t)) a
      (fun t => h _)
    simp only [encSend, fb]
    omega

/-- The decoder sends `k` bits, then continues. -/
def decSend : (k : ℕ) → (G → (Fin k → Bool)) → ((Fin k → Bool) → Proto E G) → Proto E G
  | 0, _, cont => cont Fin.elim0
  | k + 1, m, cont =>
    dec (fun g => m g 0)
      (decSend k (fun g => Fin.tail (m g)) (fun t => cont (Fin.cons false t)))
      (decSend k (fun g => Fin.tail (m g)) (fun t => cont (Fin.cons true t)))

theorem run_decSend : ∀ (k : ℕ) (m : G → (Fin k → Bool)) (cont : (Fin k → Bool) → Proto E G)
    (e : E) (g : G), (decSend k m cont).run e g = (cont (m g)).run e g
  | 0, m, cont, e, g => by
    simp only [decSend]
    rw [Subsingleton.elim (m g) Fin.elim0]
  | k + 1, m, cont, e, g => by
    have hc : (Fin.cons (m g 0) (Fin.tail (m g)) : Fin (k + 1) → Bool) = m g :=
      Fin.cons_self_tail _
    simp only [decSend, run]
    cases h : m g 0
    · rw [h] at hc
      simp only [Bool.false_eq_true, ite_false]
      rw [run_decSend k, hc]
    · rw [h] at hc
      simp only [ite_true]
      rw [run_decSend k, hc]

theorem fwd_decSend_le : ∀ (k : ℕ) (m : G → (Fin k → Bool))
    (cont : (Fin k → Bool) → Proto E G) (a : ℕ), (∀ t, (cont t).fwd ≤ a) →
    (decSend k m cont).fwd ≤ a
  | 0, _, cont, a, h => by simpa only [decSend] using h _
  | k + 1, m, cont, a, h => by
    have h0 := fwd_decSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons false t)) a
      (fun t => h _)
    have h1 := fwd_decSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons true t)) a
      (fun t => h _)
    simp only [decSend, fwd]
    omega

theorem fb_decSend_le : ∀ (k : ℕ) (m : G → (Fin k → Bool))
    (cont : (Fin k → Bool) → Proto E G) (a : ℕ), (∀ t, (cont t).fb ≤ a) →
    (decSend k m cont).fb ≤ k + a
  | 0, _, cont, a, h => by simpa only [decSend, zero_add] using h _
  | k + 1, m, cont, a, h => by
    have h0 := fb_decSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons false t)) a
      (fun t => h _)
    have h1 := fb_decSend_le k (fun e => Fin.tail (m e)) (fun t => cont (Fin.cons true t)) a
      (fun t => h _)
    simp only [decSend, fb]
    omega

end Proto

variable {E ι : Type} [Fintype ι] [DecidableEq ι]

/-- Zero-error protocols for the inner product with forward budget `r` and
feedback budget `q`. -/
def Feasible (odd : E → Vec ι) (r q : ℕ) : Prop :=
  ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧ ∀ e g, P.run e g = odd e ⬝ᵥ g

/-- `S` is covered by `n` affine spaces `s₀ + W` of dimension at most `q`.
Each is given by a base point and its direction space. -/
def Covered (S : Set (Vec ι)) (q n : ℕ) : Prop :=
  ∃ F : Fin n → Vec ι × Submodule (ZMod 2) (Vec ι),
    (∀ i, finrank (ZMod 2) (F i).2 ≤ q) ∧ ∀ s ∈ S, ∃ i, s - (F i).1 ∈ (F i).2

/-- The affine covering number `A_q(S)`. -/
noncomputable def affineCover (S : Set (Vec ι)) (q : ℕ) : ℕ := sInf {n | Covered S q n}

/-- The least forward budget `R(0,q)` for exact prediction with no probes. -/
noncomputable def exactForward (odd : E → Vec ι) (q : ℕ) : ℕ := sInf {r | Feasible odd r q}

/-- Vectors orthogonal to all the tables of `T`. -/
def perp (T : Finset (Vec ι)) : Submodule (ZMod 2) (Vec ι) where
  carrier := {v | ∀ g ∈ T, v ⬝ᵥ g = 0}
  add_mem' := by
    intro a b ha hb g hg
    rw [add_dotProduct, ha g hg, hb g hg, add_zero]
  zero_mem' := fun g _ => zero_dotProduct g
  smul_mem' := by
    intro c a ha g hg
    rw [smul_dotProduct, ha g hg, smul_zero]

omit [DecidableEq ι] in
theorem mem_perp {T : Finset (Vec ι)} {v : Vec ι} : v ∈ perp T ↔ ∀ g ∈ T, v ⬝ᵥ g = 0 :=
  Iff.rfl

omit [DecidableEq ι] in
/-- One affine piece suffices when the outputs on the rectangle depend on the
encoder input only through one bit. -/
private theorem single_piece (odd : E → Vec ι) (S : Set E) (T : Finset (Vec ι)) (f : E → Bool)
    (H : ∀ e ∈ S, ∀ e' ∈ S, f e = f e' → odd e - odd e' ∈ perp T) :
    ∃ s₀ v : Vec ι, ∀ e ∈ S, odd e - s₀ ∈ perp T ⊔ Submodule.span (ZMod 2) {v} := by
  by_cases hS : S.Nonempty
  · obtain ⟨e₀, he₀⟩ := hS
    by_cases h1 : ∃ e₁ ∈ S, f e₁ ≠ f e₀
    · obtain ⟨e₁, he₁, hne⟩ := h1
      refine ⟨odd e₀, odd e₁ - odd e₀, fun e he => ?_⟩
      by_cases hf : f e = f e₀
      · exact Submodule.mem_sup_left (H e he e₀ he₀ hf)
      · have hf1 : f e = f e₁ := by
          cases h : f e <;> cases h' : f e₁ <;> cases h'' : f e₀ <;> simp_all
        have : odd e - odd e₀ = (odd e - odd e₁) + (odd e₁ - odd e₀) := by abel
        rw [this]
        exact Submodule.add_mem_sup (H e he e₁ he₁ hf1) (Submodule.mem_span_singleton_self _)
    · refine ⟨odd e₀, 0, fun e he => ?_⟩
      have hf : f e = f e₀ := by
        by_contra hne
        exact h1 ⟨e, he, hne⟩
      exact Submodule.mem_sup_left (H e he e₀ he₀ hf)
  · exact ⟨0, 0, fun e he => (hS ⟨e, he⟩).elim⟩

omit [DecidableEq ι] in
/-- The rectangle argument. On a rectangle `S × T` where the protocol is exact,
the encoder inputs split into at most `2 ^ (fwd - 1)` pieces. Each piece lies in
an affine space whose direction is one vector plus the orthogonal complement of
a set of at least `|T| / 2 ^ fb` of the tables. -/
theorem rectangle_pieces (odd : E → Vec ι) (P : Proto E (Vec ι)) :
    ∀ (S : Set E) (T : Finset (Vec ι)), (∀ e ∈ S, ∀ g ∈ T, P.run e g = odd e ⬝ᵥ g) →
    ∃ L : List (Vec ι × Vec ι × Finset (Vec ι)), L.length ≤ 2 ^ (P.fwd - 1) ∧
      (∀ c ∈ L, c.2.2 ⊆ T ∧ T.card ≤ c.2.2.card * 2 ^ P.fb) ∧
      ∀ e ∈ S, ∃ c ∈ L, odd e - c.1 ∈ perp c.2.2 ⊔ Submodule.span (ZMod 2) {c.2.1} := by
  have zero_case (Q : Proto E (Vec ι)) (f : E → Bool) (S : Set E) (T : Finset (Vec ι))
      (hc : ∀ e ∈ S, ∀ g ∈ T, Q.run e g = odd e ⬝ᵥ g)
      (hf : ∀ e e' g, f e = f e' → Q.run e g = Q.run e' g) :
      ∃ L : List (Vec ι × Vec ι × Finset (Vec ι)), L.length ≤ 2 ^ (Q.fwd - 1) ∧
        (∀ c ∈ L, c.2.2 ⊆ T ∧ T.card ≤ c.2.2.card * 2 ^ Q.fb) ∧
        ∀ e ∈ S, ∃ c ∈ L, odd e - c.1 ∈ perp c.2.2 ⊔ Submodule.span (ZMod 2) {c.2.1} := by
    obtain ⟨s₀, v, hs⟩ := single_piece odd S T f (fun e he e' he' hfe g hg => by
      rw [sub_dotProduct, ← hc e he g hg, ← hc e' he' g hg, hf e e' g hfe, sub_self])
    refine ⟨[(s₀, v, T)], ?_, ?_, ?_⟩
    · simpa using Nat.one_le_two_pow
    · intro c hc'
      rw [List.mem_singleton] at hc'
      subst hc'
      exact ⟨subset_rfl, Nat.le_mul_of_pos_right _ (by positivity)⟩
    · intro e he
      exact ⟨_, List.mem_singleton_self _, hs e he⟩
  induction P with
  | leaf out =>
    intro S T hc
    exact zero_case (Proto.leaf out) (fun _ => true) S T hc (fun _ _ _ _ => rfl)
  | enc f l r ihl ihr =>
    intro S T hc
    by_cases hz : max l.fwd r.fwd = 0
    · refine zero_case (Proto.enc f l r) f S T hc (fun e e' g hfe => ?_)
      simp only [Proto.run, hfe]
      rw [Proto.run_eq_of_fwd_eq_zero l (by omega) e e' g,
        Proto.run_eq_of_fwd_eq_zero r (by omega) e e' g]
    · obtain ⟨Ll, hl1, hl2, hl3⟩ := ihl {e | e ∈ S ∧ f e = false} T (fun e he g hg => by
        have := hc e he.1 g hg
        simpa only [Proto.run, he.2, Bool.false_eq_true, ite_false] using this)
      obtain ⟨Lr, hr1, hr2, hr3⟩ := ihr {e | e ∈ S ∧ f e = true} T (fun e he g hg => by
        have := hc e he.1 g hg
        simpa only [Proto.run, he.2, ite_true] using this)
      refine ⟨Ll ++ Lr, ?_, ?_, ?_⟩
      · have h1 : 2 ^ (l.fwd - 1) ≤ 2 ^ (max l.fwd r.fwd - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (r.fwd - 1) ≤ 2 ^ (max l.fwd r.fwd - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (1 + max l.fwd r.fwd - 1) = 2 * 2 ^ (max l.fwd r.fwd - 1) := by
          rw [show 1 + max l.fwd r.fwd - 1 = (max l.fwd r.fwd - 1) + 1 by omega, pow_succ]
          ring
        simp only [List.length_append, Proto.fwd]
        omega
      · intro c hcm
        rcases List.mem_append.mp hcm with h | h
        · exact ⟨(hl2 c h).1, (hl2 c h).2.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))⟩
        · exact ⟨(hr2 c h).1, (hr2 c h).2.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))⟩
      · intro e he
        cases hfe : f e
        · obtain ⟨c, hcl, hcm⟩ := hl3 e ⟨he, hfe⟩
          exact ⟨c, List.mem_append_left _ hcl, hcm⟩
        · obtain ⟨c, hcr, hcm⟩ := hr3 e ⟨he, hfe⟩
          exact ⟨c, List.mem_append_right _ hcr, hcm⟩
  | dec f l r ihl ihr =>
    intro S T hc
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun g => f g = true)
    by_cases hle : (T.filter (fun g => f g = true)).card ≤ (T.filter (fun g => ¬ f g = true)).card
    · obtain ⟨L, h1, h2, h3⟩ := ihl S (T.filter (fun g => ¬ f g = true)) (fun e he g hg => by
        have := hc e he g (Finset.mem_of_mem_filter g hg)
        have hg' := (Finset.mem_filter.mp hg).2
        simpa only [Proto.run, hg', ↓reduceIte, Bool.false_eq_true] using this)
      refine ⟨L, h1.trans (Nat.pow_le_pow_right (by norm_num) ?_), fun c hcm => ⟨?_, ?_⟩, h3⟩
      · simp only [Proto.fwd]
        omega
      · exact (h2 c hcm).1.trans (Finset.filter_subset _ _)
      · have h4 := (h2 c hcm).2
        have h5 : c.2.2.card * 2 ^ l.fb ≤ c.2.2.card * 2 ^ max l.fb r.fb :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
        have h6 : c.2.2.card * 2 ^ (1 + max l.fb r.fb) = 2 * (c.2.2.card * 2 ^ max l.fb r.fb) := by
          ring
        simp only [Proto.fb]
        omega
    · obtain ⟨L, h1, h2, h3⟩ := ihr S (T.filter (fun g => f g = true)) (fun e he g hg => by
        have := hc e he g (Finset.mem_of_mem_filter g hg)
        have hg' := (Finset.mem_filter.mp hg).2
        simpa only [Proto.run, hg', ↓reduceIte] using this)
      refine ⟨L, h1.trans (Nat.pow_le_pow_right (by norm_num) ?_), fun c hcm => ⟨?_, ?_⟩, h3⟩
      · simp only [Proto.fwd]
        omega
      · exact (h2 c hcm).1.trans (Finset.filter_subset _ _)
      · have h4 := (h2 c hcm).2
        have h5 : c.2.2.card * 2 ^ r.fb ≤ c.2.2.card * 2 ^ max l.fb r.fb :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
        have h6 : c.2.2.card * 2 ^ (1 + max l.fb r.fb) = 2 * (c.2.2.card * 2 ^ max l.fb r.fb) := by
          ring
        simp only [Proto.fb]
        omega

omit [DecidableEq ι] in
/-- Rank and nullity for the orthogonal complement of a set of tables. -/
theorem finrank_perp_add (T : Finset (Vec ι)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (T : Set (Vec ι))) + finrank (ZMod 2) (perp T) =
      Fintype.card ι := by
  let A : Matrix {g // g ∈ T} ι (ZMod 2) := Matrix.of fun g j => g.1 j
  have hker : LinearMap.ker A.mulVecLin = perp T := by
    ext v
    rw [LinearMap.mem_ker, mem_perp]
    constructor
    · intro h g hg
      have := congrFun h ⟨g, hg⟩
      rw [dotProduct_comm]
      simpa [A, Matrix.mulVec] using this
    · intro h
      ext g
      have := h g.1 g.2
      rw [dotProduct_comm] at this
      simpa [A, Matrix.mulVec] using this
  have hrow : Set.range A.row = (T : Set (Vec ι)) := by
    ext v
    constructor
    · rintro ⟨g, rfl⟩
      exact g.2
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, ← Matrix.rank, Matrix.rank_eq_finrank_span_row, hrow, Module.finrank_pi] at h
  exact h

omit [DecidableEq ι] in
/-- Many nonzero tables leave a small orthogonal complement. -/
theorem finrank_perp_lt (T : Finset (Vec ι)) (h0 : (0 : Vec ι) ∉ T) {d : ℕ}
    (hT : 2 ^ d ≤ T.card) :
    finrank (ZMod 2) (perp T) + d < Fintype.card ι := by
  have hadd := finrank_perp_add T
  set W := Submodule.span (ZMod 2) (T : Set (Vec ι)) with hW
  have hcard : Nat.card W = 2 ^ finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have : Fintype W := Fintype.ofFinite W
  have hinj : (insert (0 : Vec ι) T).card ≤ Nat.card W := by
    classical
    rw [Nat.card_eq_fintype_card, ← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun v => (⟨v.1, ?_⟩ : W)) (fun _ _ => Finset.mem_univ _) ?_
    · rcases Finset.mem_insert.mp v.2 with h | h
      · rw [h]
        exact W.zero_mem
      · exact Submodule.subset_span h
    · intro a _ b _ hab
      have := congrArg (fun w : W => (w : Vec ι)) hab
      exact Subtype.ext this
  rw [Finset.card_insert_of_notMem h0, hcard] at hinj
  have hlt : 2 ^ d < 2 ^ finrank (ZMod 2) W := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

/-- Lower bound of Theorem 10 with feedback: a zero-error protocol yields an
affine cover. -/
theorem covered_of_proto (odd : E → Vec ι) (P : Proto E (Vec ι)) {q : ℕ} (hq : 1 ≤ q)
    (hfb : P.fb ≤ q) (hc : ∀ e g, P.run e g = odd e ⬝ᵥ g) :
    Covered (Set.range odd) q (2 ^ (P.fwd - 1)) := by
  obtain ⟨L, hlen, hT, hcov⟩ := rectangle_pieces odd P Set.univ (Finset.univ.erase 0)
    (fun e _ g _ => hc e g)
  have hdim : ∀ c ∈ L, finrank (ZMod 2)
      ↥(perp c.2.2 ⊔ Submodule.span (ZMod 2) {c.2.1}) ≤ q := by
    intro c hcL
    obtain ⟨hsub, hcard⟩ := hT c hcL
    have hs : finrank (ZMod 2) (Submodule.span (ZMod 2) {c.2.1}) ≤ 1 := by
      by_cases hv : c.2.1 = 0
      · rw [hv, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le _
      · exact (finrank_span_singleton hv).le
    have h1 : finrank (ZMod 2) ↥(perp c.2.2 ⊔ Submodule.span (ZMod 2) {c.2.1}) ≤
        finrank (ZMod 2) (perp c.2.2) + 1 :=
      (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hs _)
    by_cases hqM : Fintype.card ι ≤ q
    · have := Submodule.finrank_le (perp c.2.2 ⊔ Submodule.span (ZMod 2) {c.2.1})
      rw [Module.finrank_pi] at this
      omega
    · have h0 : (0 : Vec ι) ∉ c.2.2 := fun h => by simpa using hsub h
      have hU : (Finset.univ.erase (0 : Vec ι)).card = 2 ^ Fintype.card ι - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          ZMod.card]
      rw [hU] at hcard
      have hpow : 2 ^ (Fintype.card ι - q) ≤ c.2.2.card := by
        by_contra hlt
        have h2 : c.2.2.card + 1 ≤ 2 ^ (Fintype.card ι - q) := by omega
        have h3 : (c.2.2.card + 1) * 2 ^ P.fb ≤ 2 ^ (Fintype.card ι - q) * 2 ^ q :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by norm_num) hfb)
        rw [← pow_add, show Fintype.card ι - q + q = Fintype.card ι by omega, add_mul,
          one_mul] at h3
        have h4 : 2 ≤ 2 ^ P.fb ∨ P.fb = 0 := by
          rcases Nat.eq_zero_or_pos P.fb with h | h
          · exact Or.inr h
          · exact Or.inl (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) h)
        rcases h4 with h4 | h4
        · omega
        · rw [h4, pow_zero, mul_one] at hcard h3
          have : 2 ^ (Fintype.card ι - q) * 2 ≤ 2 ^ Fintype.card ι := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      have := finrank_perp_lt c.2.2 h0 hpow
      omega
  let G : Fin (2 ^ (P.fwd - 1)) → Vec ι × Submodule (ZMod 2) (Vec ι) := fun i =>
    if h : i.1 < L.length then
      (L[i.1].1, perp L[i.1].2.2 ⊔ Submodule.span (ZMod 2) {L[i.1].2.1}) else (0, ⊥)
  refine ⟨G, ?_, ?_⟩
  · intro i
    by_cases h : i.1 < L.length
    · have e : G i = (L[i.1].1, perp L[i.1].2.2 ⊔ Submodule.span (ZMod 2) {L[i.1].2.1}) := by
        simp only [G, h, ↓reduceDIte]
      rw [e]
      exact hdim _ (List.getElem_mem _)
    · have e : G i = (0, ⊥) := by simp only [G, h, ↓reduceDIte]
      rw [e, finrank_bot]
      exact Nat.zero_le _
  · rintro s ⟨e, rfl⟩
    obtain ⟨c, hcL, hmem⟩ := hcov e (Set.mem_univ e)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcL
    refine ⟨⟨i, lt_of_lt_of_le hi hlen⟩, ?_⟩
    have e' : G ⟨i, lt_of_lt_of_le hi hlen⟩ =
        (L[i].1, perp L[i].2.2 ⊔ Submodule.span (ZMod 2) {L[i].2.1}) := by
      simp only [G, hi, ↓reduceDIte]
    rw [e']
    exact hmem

/-- A forward bit is needed as soon as two odd sets differ. -/
theorem fwd_pos_of_ne (odd : E → Vec ι) (P : Proto E (Vec ι))
    (hc : ∀ e g, P.run e g = odd e ⬝ᵥ g) {e e' : E} (hne : odd e ≠ odd e') : 1 ≤ P.fwd := by
  classical
  by_contra h
  apply hne
  funext j
  have := Proto.run_eq_of_fwd_eq_zero P (by omega) e e' (Pi.single j 1)
  rw [hc, hc] at this
  simpa using this

omit [DecidableEq ι] in
/-- Upper bound of Theorem 10 with feedback, for covers indexed by bit strings. -/
theorem proto_of_cover (odd : E → Vec ι) {k q : ℕ}
    (F : (Fin k → Bool) → Vec ι × Submodule (ZMod 2) (Vec ι))
    (hF : ∀ t, finrank (ZMod 2) (F t).2 ≤ q)
    (hcov : ∀ e, ∃ t, odd e - (F t).1 ∈ (F t).2) : Feasible odd (k + 1) q := by
  classical
  choose idx hidx using hcov
  let bs (t : Fin k → Bool) := Module.finBasis (ZMod 2) (F t).2
  let coord (t : Fin k → Bool) (e : E) (j : Fin (finrank (ZMod 2) (F t).2)) : ZMod 2 :=
    if h : odd e - (F t).1 ∈ (F t).2 then (bs t).repr ⟨_, h⟩ j else 0
  let bit (x : ZMod 2) : Bool := decide (x = 1)
  let val (u : Bool) : ZMod 2 := if u then 1 else 0
  have hval (x : ZMod 2) : val (bit x) = x := by
    revert x
    decide
  let P : Proto E (Vec ι) :=
    Proto.encSend k idx fun t =>
      Proto.decSend (finrank (ZMod 2) (F t).2)
        (fun g j => bit (((bs t j : (F t).2) : Vec ι) ⬝ᵥ g)) fun u =>
        Proto.enc (fun e => bit (∑ j, coord t e j * val (u j)))
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g)
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g + 1)
  refine ⟨P, ?_, ?_, ?_⟩
  · have := Proto.fwd_encSend_le k idx (fun t =>
      Proto.decSend (finrank (ZMod 2) (F t).2)
        (fun g j => bit (((bs t j : (F t).2) : Vec ι) ⬝ᵥ g)) fun u =>
        Proto.enc (fun e => bit (∑ j, coord t e j * val (u j)))
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g)
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g + 1)) 1 (fun t =>
      Proto.fwd_decSend_le _ _ _ 1 (fun u => by simp [Proto.fwd]))
    exact this
  · refine Proto.fb_encSend_le k idx _ q (fun t => ?_)
    have := Proto.fb_decSend_le (E := E) (finrank (ZMod 2) (F t).2)
      (fun g j => bit (((bs t j : (F t).2) : Vec ι) ⬝ᵥ g)) (fun u =>
        Proto.enc (fun e => bit (∑ j, coord t e j * val (u j)))
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g)
          (Proto.leaf fun g => (F t).1 ⬝ᵥ g + 1)) 0 (fun u => by simp [Proto.fb])
    exact this.trans (by simpa using hF t)
  · intro e g
    have hmem := hidx e
    have hsum : (odd e - (F (idx e)).1) ⬝ᵥ g =
        ∑ j, coord (idx e) e j * (((bs (idx e) j : (F (idx e)).2) : Vec ι) ⬝ᵥ g) := by
      have hrepr := (bs (idx e)).sum_repr ⟨_, hmem⟩
      have hrepr' : odd e - (F (idx e)).1 =
          ∑ j, (bs (idx e)).repr ⟨_, hmem⟩ j • ((bs (idx e) j : (F (idx e)).2) : Vec ι) := by
        have := congrArg (Subtype.val : (F (idx e)).2 → Vec ι) hrepr
        rw [Submodule.coe_sum] at this
        simpa only [Submodule.coe_smul] using this.symm
      conv_lhs => rw [hrepr']
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      simp only [coord, hmem, ↓reduceDIte]
    have hodd : odd e ⬝ᵥ g = (F (idx e)).1 ⬝ᵥ g + (odd e - (F (idx e)).1) ⬝ᵥ g := by
      rw [sub_dotProduct]
      ring
    simp only [P]
    rw [Proto.run_encSend, Proto.run_decSend]
    simp only [Proto.run, hval]
    rw [hodd, hsum]
    generalize (∑ j, coord (idx e) e j * (((bs (idx e) j : (F (idx e)).2) : Vec ι) ⬝ᵥ g)) = x
    have hx : x = 0 ∨ x = 1 := by
      revert x
      decide
    rcases hx with rfl | rfl <;> simp [bit]

omit [Fintype ι] [DecidableEq ι] in
/-- Adding copies of a piece keeps a cover. -/
theorem Covered.mono {S : Set (Vec ι)} {q n n' : ℕ} (h : Covered S q n) (hn : n ≤ n')
    (hpos : 0 < n) : Covered S q n' := by
  obtain ⟨F, hF, hcov⟩ := h
  let φ : Fin n' → Fin n := fun i => if h : i.1 < n then ⟨i.1, h⟩ else ⟨0, hpos⟩
  refine ⟨fun i => F (φ i), fun i => hF _, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := hcov s hs
  refine ⟨⟨i.1, lt_of_lt_of_le i.2 hn⟩, ?_⟩
  have e : φ ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = i := by simp only [φ, i.2, ↓reduceDIte]
  change s - (F (φ ⟨i.1, lt_of_lt_of_le i.2 hn⟩)).1 ∈ (F (φ ⟨i.1, lt_of_lt_of_le i.2 hn⟩)).2
  rw [e]
  exact hi

omit [DecidableEq ι] in
/-- Upper bound of Theorem 10 with feedback. -/
theorem feasible_of_covered (odd : E → Vec ι) {k q : ℕ}
    (h : Covered (Set.range odd) q (2 ^ k)) : Feasible odd (k + 1) q := by
  classical
  obtain ⟨F, hF, hcov⟩ := h
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by simp
  let φ : (Fin k → Bool) ≃ Fin (2 ^ k) := (Fintype.equivOfCardEq hcard).symm
  refine proto_of_cover odd (fun t => F (φ t)) (fun t => hF _) (fun e => ?_)
  obtain ⟨i, hi⟩ := hcov (odd e) ⟨e, rfl⟩
  exact ⟨φ.symm i, by simpa using hi⟩

/-- **Theorem 10, feedback case.** With `q ≥ 1` feedback bits and at least two
odd sets, forward budget `r` suffices for exact prediction exactly when `r ≥ 1`
and `2 ^ (r - 1)` affine spaces of dimension at most `q` cover the odd sets. -/
theorem feasible_iff_covered (odd : E → Vec ι) {e₀ e₁ : E} (hne : odd e₀ ≠ odd e₁)
    {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    Feasible odd r q ↔ 1 ≤ r ∧ Covered (Set.range odd) q (2 ^ (r - 1)) := by
  constructor
  · rintro ⟨P, hr, hfb, hc⟩
    have hpos := fwd_pos_of_ne odd P hc hne
    refine ⟨hpos.trans hr, (covered_of_proto odd P hq hfb hc).mono
      (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)⟩
  · rintro ⟨hr, hcov⟩
    have := feasible_of_covered odd hcov
    rwa [show r - 1 + 1 = r by omega] at this

/-- **Theorem 10, feedback case, as a formula.** `R(0,q) = 1 + ⌈log A_q(S)⌉`
for `q ≥ 1`, where `S` is the set of odd sets and has at least two elements. -/
theorem exactForward_eq (odd : E → Vec ι) {e₀ e₁ : E} (hne : odd e₀ ≠ odd e₁)
    {q : ℕ} (hq : 1 ≤ q) :
    exactForward odd q = 1 + Nat.clog 2 (affineCover (Set.range odd) q) := by
  have hApos : ∀ n, Covered (Set.range odd) q n → 0 < n := by
    rintro n ⟨F, -, hcov⟩
    obtain ⟨i, -⟩ := hcov (odd e₀) ⟨e₀, rfl⟩
    exact i.pos
  have hne' : {n | Covered (Set.range odd) q n}.Nonempty := by
    refine ⟨Fintype.card (Vec ι), ?_⟩
    let φ := Fintype.equivFin (Vec ι)
    refine ⟨fun i => (φ.symm i, ⊥), fun i => by simp, fun s _ => ⟨φ s, by simp⟩⟩
  have hA : Covered (Set.range odd) q (affineCover (Set.range odd) q) := Nat.sInf_mem hne'
  have hmin : ∀ n, Covered (Set.range odd) q n → affineCover (Set.range odd) q ≤ n :=
    fun n h => Nat.sInf_le h
  generalize affineCover (Set.range odd) q = A at hA hmin ⊢
  have key : ∀ r, Feasible odd r q ↔ 1 + Nat.clog 2 A ≤ r := by
    intro r
    rw [feasible_iff_covered odd hne hq]
    constructor
    · rintro ⟨hr, hcov⟩
      have h2 : Nat.clog 2 A ≤ r - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (hmin _ hcov)
      omega
    · intro h
      refine ⟨by omega, Covered.mono hA ?_ (hApos _ hA)⟩
      exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (by omega)
  unfold exactForward
  apply le_antisymm
  · exact Nat.sInf_le ((key _).mpr le_rfl)
  · have hmem : sInf {r | Feasible odd r q} ∈ {r | Feasible odd r q} :=
      Nat.sInf_mem ⟨_, (key _).mpr le_rfl⟩
    exact (key _).mp hmem

/-! ### No feedback -/

/-- Without feedback the transcript must determine the odd set. -/
theorem image_card_of_proto (odd : E → Vec ι) (P : Proto E (Vec ι)) (hfb : P.fb = 0) :
    ∀ S : Set E, (∀ e ∈ S, ∀ g, P.run e g = odd e ⬝ᵥ g) →
      ∃ C : Finset (Vec ι), C.card ≤ 2 ^ P.fwd ∧ ∀ e ∈ S, odd e ∈ C := by
  induction P with
  | leaf out =>
    intro S hc
    by_cases hS : S.Nonempty
    · obtain ⟨e₀, he₀⟩ := hS
      refine ⟨{odd e₀}, by simp [Proto.fwd], fun e he => ?_⟩
      rw [Finset.mem_singleton]
      funext j
      have h1 := hc e he (Pi.single j 1)
      have h2 := hc e₀ he₀ (Pi.single j 1)
      rw [Proto.run] at h1 h2
      have := h1.symm.trans h2
      simpa using this
    · exact ⟨∅, by simp, fun e he => (hS ⟨e, he⟩).elim⟩
  | enc f l r ihl ihr =>
    intro S hc
    simp only [Proto.fb] at hfb
    obtain ⟨Cl, hl1, hl2⟩ := ihl (by omega) {e | e ∈ S ∧ f e = false} (fun e he g => by
      have := hc e he.1 g
      simpa only [Proto.run, he.2, Bool.false_eq_true, ite_false] using this)
    obtain ⟨Cr, hr1, hr2⟩ := ihr (by omega) {e | e ∈ S ∧ f e = true} (fun e he g => by
      have := hc e he.1 g
      simpa only [Proto.run, he.2, ite_true] using this)
    refine ⟨Cl ∪ Cr, ?_, fun e he => ?_⟩
    · have h1 : 2 ^ l.fwd ≤ 2 ^ max l.fwd r.fwd :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ r.fwd ≤ 2 ^ max l.fwd r.fwd :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h3 : 2 ^ (1 + max l.fwd r.fwd) = 2 * 2 ^ max l.fwd r.fwd := by ring
      have h4 := Finset.card_union_le Cl Cr
      simp only [Proto.fwd]
      omega
    · cases hfe : f e
      · exact Finset.mem_union_left _ (hl2 e ⟨he, hfe⟩)
      · exact Finset.mem_union_right _ (hr2 e ⟨he, hfe⟩)
  | dec f l r _ _ =>
    simp only [Proto.fb] at hfb
    omega

/-- **Theorem 10, no feedback.** Forward budget `r` suffices exactly when there
are at most `2 ^ r` odd sets. -/
theorem feasible_zero_iff (odd : E → Vec ι) (r : ℕ) :
    Feasible odd r 0 ↔ (Set.range odd).ncard ≤ 2 ^ r := by
  classical
  constructor
  · rintro ⟨P, hr, hfb, hc⟩
    obtain ⟨C, hC, hmem⟩ := image_card_of_proto odd P (by omega) Set.univ (fun e _ g => hc e g)
    have hsub : Set.range odd ⊆ (C : Set (Vec ι)) := by
      rintro s ⟨e, rfl⟩
      exact hmem e (Set.mem_univ e)
    calc (Set.range odd).ncard ≤ (C : Set (Vec ι)).ncard := Set.ncard_le_ncard hsub C.finite_toSet
      _ = C.card := Set.ncard_coe_finset C
      _ ≤ 2 ^ P.fwd := hC
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  · intro h
    let T : Finset (Vec ι) := (Set.toFinite (Set.range odd)).toFinset
    have hT : T.card ≤ 2 ^ r := by
      rwa [← Set.ncard_eq_toFinset_card (Set.range odd)]
    have hcard : Fintype.card (Fin (2 ^ r)) = Fintype.card (Fin r → Bool) := by simp
    let code : T → (Fin r → Bool) := fun s =>
      (Fintype.equivOfCardEq hcard) (Fin.castLE hT (T.equivFin s))
    have hinj : Function.Injective code := by
      intro a b hab
      have := (Fintype.equivOfCardEq hcard).injective hab
      exact T.equivFin.injective (Fin.castLE_injective hT this)
    have hmemT : ∀ e, odd e ∈ T := fun e => by simp [T]
    let unc : (Fin r → Bool) → Vec ι := fun t =>
      if h : ∃ s : T, code s = t then (Classical.choose h).1 else 0
    have hunc : ∀ s : T, unc (code s) = s.1 := by
      intro s
      have h : ∃ s' : T, code s' = code s := ⟨s, rfl⟩
      have e : unc (code s) = (Classical.choose h).1 := by simp only [unc, h, ↓reduceDIte]
      rw [e, hinj (Classical.choose_spec h)]
    refine ⟨Proto.encSend r (fun e => code ⟨odd e, hmemT e⟩) (fun t => Proto.leaf fun g => unc t ⬝ᵥ g),
      ?_, ?_, ?_⟩
    · simpa using Proto.fwd_encSend_le r (fun e => code ⟨odd e, hmemT e⟩)
        (fun t => Proto.leaf fun g => unc t ⬝ᵥ g) 0 (fun _ => le_rfl)
    · exact Proto.fb_encSend_le r _ _ 0 (fun _ => le_rfl)
    · intro e g
      rw [Proto.run_encSend, Proto.run, hunc]

/-- **Theorem 10, no feedback, as a formula.** `R(0,0) = ⌈log |S|⌉`. -/
theorem exactForward_zero (odd : E → Vec ι) :
    exactForward odd 0 = Nat.clog 2 (Set.range odd).ncard := by
  have key : ∀ r, Feasible odd r 0 ↔ Nat.clog 2 (Set.range odd).ncard ≤ r := fun r => by
    rw [feasible_zero_iff, Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  unfold exactForward
  apply le_antisymm
  · exact Nat.sInf_le ((key _).mpr le_rfl)
  · have hmem : sInf {r | Feasible odd r 0} ∈ {r | Feasible odd r 0} :=
      Nat.sInf_mem ⟨_, (key _).mpr le_rfl⟩
    exact (key _).mp hmem

/-- An affine line over the two-element field has at most two points. -/
theorem covered_one_ncard {S : Set (Vec ι)} {n : ℕ} (h : Covered S 1 n) : S.ncard ≤ 2 * n := by
  classical
  obtain ⟨F, hF, hcov⟩ := h
  let Fl (i : Fin n) : Finset (Vec ι) := Finset.univ.filter fun s => s - (F i).1 ∈ (F i).2
  have hFl : ∀ i, (Fl i).card ≤ 2 := by
    intro i
    have : Fintype (F i).2 := Fintype.ofFinite _
    have hW : Fintype.card (F i).2 ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      calc 2 ^ finrank (ZMod 2) (F i).2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (hF i)
        _ = 2 := by norm_num
    refine le_trans ?_ hW
    rw [← Finset.card_univ, ← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun s => (⟨s.1 - (F i).1, (Finset.mem_filter.mp s.2).2⟩ : (F i).2))
      (fun _ _ => Finset.mem_univ _) ?_
    intro a _ b _ hab
    have := congrArg (fun w : (F i).2 => (w : Vec ι)) hab
    exact Subtype.ext (sub_left_injective this)
  have hsub : S ⊆ ((Finset.univ.biUnion Fl : Finset (Vec ι)) : Set (Vec ι)) := by
    intro s hs
    obtain ⟨i, hi⟩ := hcov s hs
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Finset.mem_coe]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  calc S.ncard ≤ ((Finset.univ.biUnion Fl : Finset (Vec ι)) : Set (Vec ι)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.biUnion Fl).card := Set.ncard_coe_finset _
    _ ≤ ∑ i : Fin n, (Fl i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => hFl i
    _ = 2 * n := by simp [mul_comm]

/-- **Theorem 10, "in particular".** One feedback bit never saves a forward bit. -/
theorem feasible_one_iff_zero (odd : E → Vec ι) {e₀ e₁ : E} (hne : odd e₀ ≠ odd e₁) (r : ℕ) :
    Feasible odd r 1 ↔ Feasible odd r 0 := by
  constructor
  · intro h
    obtain ⟨hr, hcov⟩ := (feasible_iff_covered odd hne le_rfl r).mp h
    rw [feasible_zero_iff]
    have := covered_one_ncard hcov
    rwa [← pow_succ', show r - 1 + 1 = r by omega] at this
  · rintro ⟨P, hr, hfb, hc⟩
    exact ⟨P, hr, by omega, hc⟩

/-! ### The lookup parity as an inner product -/

/-- The odd set of an address tuple, as a binary vector. -/
def oddVec {I : Type} [Fintype I] (x : I → ι) : Vec ι :=
  fun u => ((Finset.univ.filter fun i => x i = u).card : ZMod 2)

/-- The parity of the looked-up table bits is the inner product of the table
with the odd set of the addresses. Repeated addresses are allowed. -/
theorem sum_lookup_eq {I : Type} [Fintype I] (x : I → ι) (g : Vec ι) :
    ∑ i, g (x i) = oddVec x ⬝ᵥ g := by
  unfold oddVec dotProduct
  simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

omit [Fintype ι] in
/-- With at least one address and two table labels there are two odd sets. -/
theorem oddVec_ne {I : Type} [Fintype I] [Nonempty I] {a b : ι} (hab : a ≠ b) :
    ∃ x x' : I → ι, oddVec x ≠ oddVec x' := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨fun _ => a, Function.update (fun _ => a) i₀ b, fun h => ?_⟩
  have h1 := congrFun h b
  have e1 : (Finset.univ.filter fun i : I => (fun _ : I => a) i = b) = ∅ := by
    simp [hab]
  have e2 : (Finset.univ.filter fun i : I => Function.update (fun _ : I => a) i₀ b i = b) =
      {i₀} := by
    ext i
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi, hab]
  unfold oddVec at h1
  rw [e1, e2] at h1
  simp at h1

end SelectiveLookup
