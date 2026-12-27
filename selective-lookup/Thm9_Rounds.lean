module

public import Thm9_Embed

/-!
# Theorem 9: rounds of fixed length

Combinators for a protocol made of blocks of consecutive bits in one direction: a
skeleton `fwdK n T` of `n` forward bits followed by `T`, the matching encoder `encSend`
and decoder `decRecv`, and the backward versions `bwdK`, `decSend`, `encRecv`. Two
processes built this way run against each other by passing the truncated bit strings
along.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {P : Type}

/-! ### Skeletons -/

def fwdK : ℕ → PubTree → PubTree
  | 0, T => T
  | n + 1, T => PubTree.fwd fun _ => fwdK n T

def bwdK : ℕ → PubTree → PubTree
  | 0, T => T
  | n + 1, T => PubTree.bwd fun _ => bwdK n T

theorem fwdK_fwdCost (n : ℕ) (T : PubTree) : (fwdK n T).fwdCost = n + T.fwdCost := by
  induction n with
  | zero => simp [fwdK]
  | succ n ih => simp [fwdK, PubTree.fwdCost, ih]; omega

theorem fwdK_bwdCost (n : ℕ) (T : PubTree) : (fwdK n T).bwdCost = T.bwdCost := by
  induction n with
  | zero => simp [fwdK]
  | succ n ih => simp [fwdK, PubTree.bwdCost, ih]

theorem bwdK_fwdCost (n : ℕ) (T : PubTree) : (bwdK n T).fwdCost = T.fwdCost := by
  induction n with
  | zero => simp [bwdK]
  | succ n ih => simp [bwdK, PubTree.fwdCost, ih]

theorem bwdK_bwdCost (n : ℕ) (T : PubTree) : (bwdK n T).bwdCost = n + T.bwdCost := by
  induction n with
  | zero => simp [bwdK]
  | succ n ih => simp [bwdK, PubTree.bwdCost, ih]; omega

/-! ### The four combinators -/

/-- The encoder sends the first `n` bits of `u`, then continues. -/
def encSend : ℕ → (ℕ → Bool) → EncProc → EncProc
  | 0, _, e => e
  | n + 1, u, e => EncProc.send (u 0) (encSend n (shiftS u) e)

/-- The encoder receives `n` bits, then continues. -/
def encRecv : ℕ → ((ℕ → Bool) → EncProc) → EncProc
  | 0, f => f (fun _ => false)
  | n + 1, f =>
      EncProc.recv fun a => encRecv n fun u => f (fun i => if i = 0 then a else u (i - 1))

/-- The decoder sends the first `n` bits of `v`, then continues. -/
def decSend : ℕ → (ℕ → Bool) → DecProc P → DecProc P
  | 0, _, d => d
  | n + 1, v, d => DecProc.send (v 0) (decSend n (shiftS v) d)

/-- The decoder receives `n` bits, then continues. -/
def decRecv : ℕ → ((ℕ → Bool) → DecProc P) → DecProc P
  | 0, f => f (fun _ => false)
  | n + 1, f =>
      DecProc.recv fun a => decRecv n fun u => f (fun i => if i = 0 then a else u (i - 1))

/-! ### Following the skeleton -/

theorem encSend_follows {T : PubTree} {e : EncProc} (he : EncFollows T e) :
    ∀ (n : ℕ) (u : ℕ → Bool), EncFollows (fwdK n T) (encSend n u e) := by
  intro n
  induction n with
  | zero => intro u; exact he
  | succ n ih => intro u; exact EncFollows.send (ih (shiftS u))

theorem encRecv_follows {T : PubTree} :
    ∀ (n : ℕ) (f : (ℕ → Bool) → EncProc), (∀ u, EncFollows T (f u)) →
      EncFollows (bwdK n T) (encRecv n f) := by
  intro n
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih => intro f hf; exact EncFollows.recv fun a => ih _ fun u => hf _

theorem decSend_follows {T : PubTree} {d : DecProc P} (hd : DecFollows T d) :
    ∀ (n : ℕ) (v : ℕ → Bool), DecFollows (bwdK n T) (decSend n v d) := by
  intro n
  induction n with
  | zero => intro v; exact hd
  | succ n ih => intro v; exact DecFollows.send (ih (shiftS v))

theorem decRecv_follows {T : PubTree} :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P), (∀ u, DecFollows T (f u)) →
      DecFollows (fwdK n T) (decRecv n f) := by
  intro n
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih => intro f hf; exact DecFollows.recv fun a => ih _ fun u => hf _

/-! ### Probe depth -/

theorem decSend_depth :
    ∀ (n : ℕ) (v : ℕ → Bool) (d : DecProc P), (decSend n v d).probeDepth = d.probeDepth := by
  intro n
  induction n with
  | zero => intro v d; rfl
  | succ n ih => intro v d; rw [decSend, DecProc.probeDepth, ih]

theorem decRecv_depth {t : ℕ} :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P), (∀ u, (f u).probeDepth ≤ t) →
      (decRecv n f).probeDepth ≤ t := by
  intro n
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih =>
      intro f hf
      simp only [decRecv, DecProc.probeDepth]
      have h0 := ih _ fun u => hf (fun i => if i = 0 then false else u (i - 1))
      have h1 := ih _ fun u => hf (fun i => if i = 0 then true else u (i - 1))
      omega

/-! ### Running -/

private theorem truncTo_step (n : ℕ) (u : ℕ → Bool) :
    (fun i => if i = 0 then u 0 else truncTo n (shiftS u) (i - 1)) = truncTo (n + 1) u := by
  funext i
  cases i with
  | zero => simp [truncTo]
  | succ j =>
      simp only [Nat.succ_ne_zero, Nat.add_sub_cancel]
      by_cases hj : j < n
      · simp [truncTo, hj, shiftS]
      · simp [truncTo, hj]

theorem run_decRecv_encSend (w : P → Bool) :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P) (u : ℕ → Bool) (e : EncProc),
      runProto w (decRecv n f) (encSend n u e) = runProto w (f (truncTo n u)) e := by
  intro n
  induction n with
  | zero =>
      intro f u e
      have h : truncTo 0 u = fun _ => false := by funext i; simp [truncTo]
      rw [decRecv, encSend, h]
  | succ n ih =>
      intro f u e
      rw [decRecv, encSend, runProto, ih, truncTo_step]

theorem run_decSend_encRecv (w : P → Bool) :
    ∀ (n : ℕ) (v : ℕ → Bool) (d : DecProc P) (f : (ℕ → Bool) → EncProc),
      runProto w (decSend n v d) (encRecv n f) = runProto w d (f (truncTo n v)) := by
  intro n
  induction n with
  | zero =>
      intro v d f
      have h : truncTo 0 v = fun _ => false := by funext i; simp [truncTo]
      rw [decSend, encRecv, h]
  | succ n ih =>
      intro v d f
      rw [decSend, encRecv, runProto, ih, truncTo_step]

end

end ReadPrice

end SelectiveLookup
