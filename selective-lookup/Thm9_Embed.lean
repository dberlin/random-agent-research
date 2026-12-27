module

public import Thm9_Assemble

/-!
# Theorem 9: one-way protocols are interactive protocols

A Theorem 8 protocol with at most `2^r` messages is a Theorem 9 protocol with `r` forward
bits and no backward bits: the encoder spells the message out and the decoder runs the
corresponding probe tree. Hence `C_*(t, r) ≤ C_*(t, r, q)` for every `q`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- Keep the first `n` bits of a stream. -/
def truncTo (n : ℕ) (u : ℕ → Bool) : ℕ → Bool := fun i => if i < n then u i else false

theorem truncTo_padf {r : ℕ} (y : Fin r → Bool) : truncTo r (padf y) = padf y := by
  funext i
  by_cases hi : i < r
  · simp [truncTo, hi]
  · simp [truncTo, hi, padf]

/-- The skeleton of `n` forward bits. -/
def fwdSkel : ℕ → PubTree
  | 0 => PubTree.halt
  | n + 1 => PubTree.fwd (fun _ => fwdSkel n)

theorem fwdSkel_fwdCost (n : ℕ) : (fwdSkel n).fwdCost = n := by
  induction n with
  | zero => simp [fwdSkel, PubTree.fwdCost]
  | succ n ih => simp [fwdSkel, PubTree.fwdCost, ih]; omega

theorem fwdSkel_bwdCost (n : ℕ) : (fwdSkel n).bwdCost = 0 := by
  induction n with
  | zero => simp [fwdSkel, PubTree.bwdCost]
  | succ n ih => simp [fwdSkel, PubTree.bwdCost, ih]

/-- The encoder that spells out the first `n` bits of `u`. -/
def sendBits : ℕ → (ℕ → Bool) → EncProc
  | 0, _ => EncProc.halt
  | n + 1, u => EncProc.send (u 0) (sendBits n (shiftS u))

/-- The decoder that collects `n` forward bits and then continues. -/
def recvBits {P : Type} : ℕ → ((ℕ → Bool) → DecProc P) → DecProc P
  | 0, f => f (fun _ => false)
  | n + 1, f =>
      DecProc.recv fun a => recvBits n fun u => f (fun i => if i = 0 then a else u (i - 1))

theorem sendBits_follows (n : ℕ) (u : ℕ → Bool) : EncFollows (fwdSkel n) (sendBits n u) := by
  induction n generalizing u with
  | zero => exact EncFollows.halt
  | succ n ih => exact EncFollows.send (ih (shiftS u))

theorem recvBits_follows {P : Type} :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P),
      (∀ u, DecFollows PubTree.halt (f u)) → DecFollows (fwdSkel n) (recvBits n f) := by
  intro n
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih =>
      intro f hf
      exact DecFollows.recv fun a => ih _ fun u => hf _

theorem recvBits_depth {P : Type} {t : ℕ} :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P),
      (∀ u, (f u).probeDepth ≤ t) → (recvBits n f).probeDepth ≤ t := by
  intro n
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih =>
      intro f hf
      simp only [recvBits, DecProc.probeDepth]
      have h0 := ih _ (fun u => hf (fun i => if i = 0 then false else u (i - 1)))
      have h1 := ih _ (fun u => hf (fun i => if i = 0 then true else u (i - 1)))
      omega

theorem recvBits_run {P : Type} (w : P → Bool) :
    ∀ (n : ℕ) (f : (ℕ → Bool) → DecProc P) (u : ℕ → Bool),
      runProto w (recvBits n f) (sendBits n u) = runProto w (f (truncTo n u)) EncProc.halt := by
  intro n
  induction n with
  | zero =>
      intro f u
      have : truncTo 0 u = fun _ => false := by funext i; simp [truncTo]
      rw [recvBits, sendBits, this]
  | succ n ih =>
      intro f u
      rw [recvBits, sendBits, runProto, ih]
      have harg : (fun i => if i = 0 then u 0 else truncTo n (shiftS u) (i - 1))
          = truncTo (n + 1) u := by
        funext i
        cases i with
        | zero => simp [truncTo]
        | succ j =>
            simp only [Nat.succ_ne_zero, Nat.add_sub_cancel]
            by_cases hj : j < n
            · simp [truncTo, hj, shiftS]
            · simp [truncTo, hj]
      rw [harg]

/-! ### The embedding -/

theorem Cstar_le_Cstar9 (b B t r q : ℕ) : Cstar b B t (r : ℝ) ≤ Cstar9 b B t r q := by
  refine Cstar_le (by positivity) ?_
  rintro c ⟨n, enc, dec, hn, hdep, rfl⟩
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    exact (enc (fun _ _ => false)).elim0
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hcard : n ≤ 2 ^ r := by
    have h2 : ((2 : ℝ)) ^ (r : ℝ) = ((2 ^ r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    rw [h2] at hn
    exact_mod_cast hn
  have hcard2 : Fintype.card (Fin n) ≤ Fintype.card (Fin r → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard2
  -- the inverse of the embedding
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  set inv : (Fin r → Bool) → Fin n := Function.invFun e with hinvdef
  have hinv : ∀ j : Fin n, inv (e j) = j := Function.leftInverse_invFun e.injective
  -- the protocol
  refine le_Cstar9 (c := corr enc dec) ⟨fwdSkel r,
    fun x => sendBits r (padf (e (enc x))),
    fun g => recvBits r (fun u => ofProbeTree (dec g (inv (restrF r u)))),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [fwdSkel_fwdCost]
  · rw [fwdSkel_bwdCost]; exact Nat.zero_le _
  · intro x; exact sendBits_follows _ _
  · intro g; exact recvBits_follows _ _ fun u => ofProbeTree_follows _
  · intro g
    refine recvBits_depth _ _ fun u => ?_
    rw [ofProbeTree_depth]
    exact hdep g _
  · rw [corr, corr9]
    congr 1
    refine expect_congr rfl fun g _ => ?_
    refine expect_congr rfl fun x _ => ?_
    congr 2
    rw [recvBits_run, truncTo_padf, ofProbeTree_run]
    have hrest : restrF r (padf (e (enc x))) = e (enc x) := by
      funext i
      simp [restrF, padf, i.2]
    rw [hrest, hinv]

end

end ReadPrice

end SelectiveLookup
