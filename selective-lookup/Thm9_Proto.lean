module

public import Thm9_Basic

/-!
# Theorem 9: consistency

Paper, "Consistency". For each forced incoming string `u` run the decoder on all
addresses: its private leaves determine both the response string `v` and the output
(`decForced`). The encoder's forward bits, as a function of the response string, do not
use the table (`encStream`). For each pair of a table and an address tuple exactly one
forced string is consistent with the responses it produces (`proto_consistent`), and the
protocol's output is the one attached to that string. Strings are padded with zeros, so
the consistent string is literally unique.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Probe trees with values -/

/-- A probe tree whose leaves carry a value. -/
inductive PTree (P : Type) (α : Type) where
  | ret (a : α) : PTree P α
  | probe (p : P) (next : Bool → PTree P α) : PTree P α

namespace PTree

variable {P α β : Type}

def eval : PTree P α → (P → Bool) → α
  | ret a, _ => a
  | probe p k, w => (k (w p)).eval w

def depth : PTree P α → ℕ
  | ret _ => 0
  | probe _ k => 1 + max (depth (k false)) (depth (k true))

def probes [DecidableEq P] : PTree P α → (P → Bool) → Finset P
  | ret _, _ => ∅
  | probe p k, w => insert p ((k (w p)).probes w)

def map (f : α → β) : PTree P α → PTree P β
  | ret a => ret (f a)
  | probe p k => probe p (fun a => (k a).map f)

theorem eval_map (f : α → β) (t : PTree P α) (w : P → Bool) :
    (t.map f).eval w = f (t.eval w) := by
  induction t with
  | ret a => rfl
  | probe p k ih => simpa [map, eval] using ih (w p)

theorem depth_map (f : α → β) (t : PTree P α) : (t.map f).depth = t.depth := by
  induction t with
  | ret a => rfl
  | probe p k ih => simp [map, depth, ih]

theorem probes_map [DecidableEq P] (f : α → β) (t : PTree P α) (w : P → Bool) :
    (t.map f).probes w = t.probes w := by
  induction t with
  | ret a => rfl
  | probe p k ih => simp [map, probes, ih (w p)]

theorem probes_card_le [DecidableEq P] (t : PTree P α) (w : P → Bool) :
    (t.probes w).card ≤ t.depth := by
  induction t with
  | ret a => simp [probes, depth]
  | probe p k ih =>
      refine le_trans (card_insert_le _ _) ?_
      have hb : ((k (w p)).probes w).card ≤ max ((k false).depth) ((k true).depth) := by
        cases hw : w p
        · simpa [hw] using le_trans (ih false) (le_max_left _ _)
        · simpa [hw] using le_trans (ih true) (le_max_right _ _)
      simp only [depth]
      omega

/-- Two assignments that agree on the probes give the same leaf. -/
theorem eval_congr [DecidableEq P] (t : PTree P α) (w w' : P → Bool)
    (h : ∀ p ∈ t.probes w, w' p = w p) : t.eval w' = t.eval w := by
  induction t with
  | ret a => rfl
  | probe p k ih =>
      have hp : w' p = w p := h p (by simp [probes])
      rw [eval, eval, hp]
      exact ih (w p) fun z hz => h z (by simp [probes, hz])

theorem probes_congr [DecidableEq P] (t : PTree P α) (w w' : P → Bool)
    (h : ∀ p ∈ t.probes w, w' p = w p) : t.probes w' = t.probes w := by
  induction t with
  | ret a => rfl
  | probe p k ih =>
      have hp : w' p = w p := h p (by simp [probes])
      rw [probes, probes, hp]
      congr 1
      exact ih (w p) fun z hz => h z (by simp [probes, hz])

end PTree

/-! ### Inversion for the two `Follows` relations -/

theorem decFollows_out_inv {P : Type} {T : PubTree} {o : Bool}
    (h : DecFollows (P := P) T (DecProc.out o)) : T = PubTree.halt := by
  cases h; rfl

theorem decFollows_probe_inv {P : Type} {T : PubTree} {p : P} {k : Bool → DecProc P}
    (h : DecFollows T (DecProc.probe p k)) : ∀ a, DecFollows T (k a) := by
  cases h; assumption

theorem decFollows_send_inv {P : Type} {T : PubTree} {c : Bool} {k : DecProc P}
    (h : DecFollows T (DecProc.send c k)) :
    ∃ f : Bool → PubTree, T = PubTree.bwd f ∧ DecFollows (f c) k := by
  cases h; exact ⟨_, rfl, by assumption⟩

theorem decFollows_recv_inv {P : Type} {T : PubTree} {k : Bool → DecProc P}
    (h : DecFollows T (DecProc.recv k)) :
    ∃ f : Bool → PubTree, T = PubTree.fwd f ∧ ∀ a, DecFollows (f a) (k a) := by
  cases h; exact ⟨_, rfl, by assumption⟩

theorem encFollows_halt_inv {e : EncProc} (h : EncFollows PubTree.halt e) :
    e = EncProc.halt := by
  cases h; rfl

theorem encFollows_haltProc_inv {T : PubTree} (h : EncFollows T EncProc.halt) :
    T = PubTree.halt := by
  cases h; rfl

theorem encFollows_fwd_inv {f : Bool → PubTree} {e : EncProc} (h : EncFollows (PubTree.fwd f) e) :
    ∃ (c : Bool) (k : EncProc), e = EncProc.send c k ∧ EncFollows (f c) k := by
  cases h; exact ⟨_, _, rfl, by assumption⟩

theorem encFollows_bwd_inv {f : Bool → PubTree} {e : EncProc} (h : EncFollows (PubTree.bwd f) e) :
    ∃ k : Bool → EncProc, e = EncProc.recv k ∧ ∀ a, EncFollows (f a) (k a) := by
  cases h; exact ⟨_, rfl, by assumption⟩

theorem encFollows_send_inv {T : PubTree} {c : Bool} {k : EncProc}
    (h : EncFollows T (EncProc.send c k)) :
    ∃ f : Bool → PubTree, T = PubTree.fwd f ∧ EncFollows (f c) k := by
  cases h; exact ⟨_, rfl, by assumption⟩

theorem encFollows_recv_inv {T : PubTree} {k : Bool → EncProc}
    (h : EncFollows T (EncProc.recv k)) :
    ∃ f : Bool → PubTree, T = PubTree.bwd f ∧ ∀ a, EncFollows (f a) (k a) := by
  cases h; exact ⟨_, rfl, by assumption⟩

/-! ### Forced runs -/

/-- Shift a bit stream. -/
def shiftS (u : ℕ → Bool) : ℕ → Bool := fun i => u (i + 1)

/-- A finite string padded with zeros. -/
def streamOf (v : List Bool) : ℕ → Bool := fun i => v.getD i false

theorem streamOf_cons_zero (c : Bool) (v : List Bool) : streamOf (c :: v) 0 = c := rfl

theorem shiftS_streamOf_cons (c : Bool) (v : List Bool) :
    shiftS (streamOf (c :: v)) = streamOf v := by
  funext i; simp [shiftS, streamOf]

theorem eq_streamOf_cons {u : ℕ → Bool} {c : Bool} {l : List Bool} :
    u = streamOf (c :: l) ↔ u 0 = c ∧ shiftS u = streamOf l := by
  constructor
  · rintro rfl
    exact ⟨rfl, shiftS_streamOf_cons c l⟩
  · rintro ⟨h0, h1⟩
    funext i
    cases i with
    | zero => exact h0
    | succ j =>
        have := congrFun h1 j
        simpa [shiftS, streamOf] using this

theorem streamOf_eq_false {l : List Bool} {i : ℕ} (h : l.length ≤ i) :
    streamOf l i = false := by
  simp [streamOf, List.getD, List.getElem?_eq_none h]

/-- The forward bits the encoder sends when the responses are `v`. -/
def encStream : EncProc → (ℕ → Bool) → List Bool
  | EncProc.halt, _ => []
  | EncProc.send bit k, v => bit :: encStream k v
  | EncProc.recv k, v => encStream (k (v 0)) (shiftS v)

theorem encStream_length_le :
    ∀ (e : EncProc) (T : PubTree), EncFollows T e → ∀ v : ℕ → Bool,
      (encStream e v).length ≤ T.fwdCost := by
  intro e
  induction e with
  | halt =>
      intro T h v
      rw [encFollows_haltProc_inv h]
      simp [encStream, PubTree.fwdCost]
  | send c k ih =>
      intro T h v
      obtain ⟨f, rfl, hk⟩ := encFollows_send_inv h
      have := ih (f c) hk v
      have hle : (f c).fwdCost ≤ max ((f false).fwdCost) ((f true).fwdCost) := by
        cases c <;> simp
      simp only [encStream, List.length_cons, PubTree.fwdCost]
      omega
  | recv k ih =>
      intro T h v
      obtain ⟨f, rfl, hk⟩ := encFollows_recv_inv h
      have := ih (v 0) (f (v 0)) (hk (v 0)) (shiftS v)
      have hle : (f (v 0)).fwdCost ≤ max ((f false).fwdCost) ((f true).fwdCost) := by
        cases h0 : v 0 <;> simp
      simp only [encStream, PubTree.fwdCost]
      omega

/-- The decoder's forced run on the incoming string `u`: a probe tree whose leaves carry
the output and the response string. -/
def decForced {P : Type} : DecProc P → (ℕ → Bool) → PTree P (Bool × List Bool)
  | DecProc.out o, _ => PTree.ret (o, [])
  | DecProc.probe p k, u => PTree.probe p (fun a => decForced (k a) u)
  | DecProc.send bit k, u => (decForced k u).map (fun z => (z.1, bit :: z.2))
  | DecProc.recv k, u => decForced (k (u 0)) (shiftS u)

theorem decForced_depth {P : Type} (d : DecProc P) (u : ℕ → Bool) :
    (decForced d u).depth ≤ d.probeDepth := by
  induction d generalizing u with
  | out o => simp [decForced, PTree.depth, DecProc.probeDepth]
  | probe p k ih =>
      simp only [decForced, PTree.depth, DecProc.probeDepth]
      have h0 := ih false u
      have h1 := ih true u
      omega
  | send bit k ih =>
      rw [decForced, PTree.depth_map]
      simpa [DecProc.probeDepth] using ih u
  | recv k ih =>
      simp only [decForced, DecProc.probeDepth]
      have h0 := ih (u 0) (shiftS u)
      cases hu : u 0
      · simp only [hu] at h0 ⊢; omega
      · simp only [hu] at h0 ⊢; omega

theorem decForced_response_length {P : Type} [DecidableEq P] (w : P → Bool) :
    ∀ (d : DecProc P) (T : PubTree), DecFollows T d → ∀ u : ℕ → Bool,
      (((decForced d u).eval w).2).length ≤ T.bwdCost := by
  intro d
  induction d with
  | out o => intro T h u; rw [decFollows_out_inv h]; simp [decForced, PTree.eval, PubTree.bwdCost]
  | probe p k ih =>
      intro T h u
      have := ih (w p) T (decFollows_probe_inv h (w p)) u
      rw [decForced, PTree.eval]
      exact this
  | send c k ih =>
      intro T h u
      obtain ⟨f, rfl, hk⟩ := decFollows_send_inv h
      have := ih (f c) hk u
      have hle : (f c).bwdCost ≤ max ((f false).bwdCost) ((f true).bwdCost) := by
        cases c <;> simp
      rw [decForced, PTree.eval_map]
      simp only [List.length_cons, PubTree.bwdCost]
      omega
  | recv k ih =>
      intro T h u
      obtain ⟨f, rfl, hk⟩ := decFollows_recv_inv h
      have := ih (u 0) (f (u 0)) (hk (u 0)) (shiftS u)
      have hle : (f (u 0)).bwdCost ≤ max ((f false).bwdCost) ((f true).bwdCost) := by
        cases h0 : u 0 <;> simp
      rw [decForced]
      simp only [PubTree.bwdCost]
      omega

/-! ### Consistency -/

/-- The incoming string `u` is consistent: it is exactly what the encoder sends back
when it receives the responses that `u` itself produces. -/
def ConsistentStr {P : Type} [DecidableEq P] (w : P → Bool) (d : DecProc P) (e : EncProc)
    (u : ℕ → Bool) : Prop :=
  u = streamOf (encStream e (streamOf ((decForced d u).eval w).2))

/-- **Consistency.** For every table and address tuple exactly one forced string is
consistent with the responses it produces, and the protocol's output is the one that
string attaches. -/
theorem proto_consistent {P : Type} [DecidableEq P] (w : P → Bool) :
    ∀ (d : DecProc P) (T : PubTree) (e : EncProc), DecFollows T d → EncFollows T e →
      ∃ u₀ : ℕ → Bool,
        runProto w d e = ((decForced d u₀).eval w).1 ∧
        ConsistentStr w d e u₀ ∧
        ∀ u : ℕ → Bool, ConsistentStr w d e u → u = u₀ := by
  intro d
  induction d with
  | out o =>
      intro T e hd he
      rw [decFollows_out_inv hd] at he
      have hee := encFollows_halt_inv he
      subst hee
      refine ⟨streamOf [], rfl, ?_, ?_⟩
      · rw [ConsistentStr]
        simp [encStream]
      · intro u hu
        rw [ConsistentStr] at hu
        simpa [decForced, PTree.eval, encStream] using hu
  | probe p k ih =>
      intro T e hd he
      obtain ⟨u₀, h1, h2, h3⟩ := ih (w p) T e (decFollows_probe_inv hd (w p)) he
      refine ⟨u₀, ?_, ?_, ?_⟩
      · rw [runProto, decForced, PTree.eval]; exact h1
      · rw [ConsistentStr, decForced, PTree.eval]; exact h2
      · intro u hu
        exact h3 u (by rw [ConsistentStr, decForced, PTree.eval] at hu; exact hu)
  | send c k ih =>
      intro T e hd he
      obtain ⟨f, rfl, hk⟩ := decFollows_send_inv hd
      obtain ⟨h, rfl, hh⟩ := encFollows_bwd_inv he
      obtain ⟨u₀, h1, h2, h3⟩ := ih (f c) (h c) hk (hh c)
      have hev : ∀ u : ℕ → Bool,
          ((decForced (DecProc.send c k) u).eval w)
            = (((decForced k u).eval w).1, c :: ((decForced k u).eval w).2) := by
        intro u; rw [decForced, PTree.eval_map]
      have hstr : ∀ u : ℕ → Bool,
          encStream (EncProc.recv h) (streamOf ((decForced (DecProc.send c k) u).eval w).2)
            = encStream (h c) (streamOf ((decForced k u).eval w).2) := by
        intro u
        rw [hev u, encStream, streamOf_cons_zero, shiftS_streamOf_cons]
      refine ⟨u₀, ?_, ?_, ?_⟩
      · rw [runProto, hev u₀]; exact h1
      · rw [ConsistentStr, hstr u₀]; exact h2
      · intro u hu
        rw [ConsistentStr, hstr u] at hu
        exact h3 u hu
  | recv k ih =>
      intro T e hd he
      obtain ⟨f, rfl, hk⟩ := decFollows_recv_inv hd
      obtain ⟨c, e', rfl, hce⟩ := encFollows_fwd_inv he
      obtain ⟨u₀, h1, h2, h3⟩ := ih c (f c) e' (hk c) hce
      refine ⟨streamOf (c :: encStream e' (streamOf ((decForced (k c) u₀).eval w).2)), ?_, ?_, ?_⟩
      · have h0 : streamOf (c :: encStream e' (streamOf ((decForced (k c) u₀).eval w).2)) 0 = c :=
          rfl
        have hs : shiftS (streamOf (c :: encStream e' (streamOf ((decForced (k c) u₀).eval w).2)))
            = u₀ := by
          rw [shiftS_streamOf_cons]
          exact h2.symm
        rw [runProto, decForced, h0, hs]
        exact h1
      · rw [ConsistentStr]
        have h0 : streamOf (c :: encStream e' (streamOf ((decForced (k c) u₀).eval w).2)) 0 = c :=
          rfl
        have hs : shiftS (streamOf (c :: encStream e' (streamOf ((decForced (k c) u₀).eval w).2)))
            = u₀ := by
          rw [shiftS_streamOf_cons]
          exact h2.symm
        rw [decForced, h0, hs, encStream]
      · intro u hu
        rw [ConsistentStr, decForced, encStream] at hu
        rw [eq_streamOf_cons] at hu
        obtain ⟨hu0, hu1⟩ := hu
        rw [hu0] at hu1
        have hcons : ConsistentStr w (k c) e' (shiftS u) := by
          rw [ConsistentStr]
          exact hu1
        have := h3 _ hcons
        rw [eq_streamOf_cons]
        refine ⟨hu0, ?_⟩
        rw [this]
        exact h2

end

end ReadPrice

end SelectiveLookup
