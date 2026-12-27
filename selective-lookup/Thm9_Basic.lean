module

public import Theorem9Statement
public import Thm8_Lower

/-!
# Theorem 9: the protocol model

Basic facts about `runProto`: the translation between probe trees and decoder processes,
boundedness of `achievable9`, the case `t = B b` (no communication needed) and the case
`r = 0` (feedback is useless).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Probe trees as decoder processes -/

/-- A probe tree, seen as a decoder process that never speaks. -/
def ofProbeTree {P : Type} : ProbeTree P → DecProc P
  | ProbeTree.out v => DecProc.out v
  | ProbeTree.probe p k => DecProc.probe p (fun a => ofProbeTree (k a))

/-- A decoder process, with its speech erased. -/
def toProbeTree {P : Type} : DecProc P → ProbeTree P
  | DecProc.out v => ProbeTree.out v
  | DecProc.probe p k => ProbeTree.probe p (fun a => toProbeTree (k a))
  | DecProc.send _ k => toProbeTree k
  | DecProc.recv k => toProbeTree (k false)

theorem ofProbeTree_follows {P : Type} (T : ProbeTree P) :
    DecFollows PubTree.halt (ofProbeTree T) := by
  induction T with
  | out v => exact DecFollows.out
  | probe p k ih => exact DecFollows.probe fun a => ih a

theorem ofProbeTree_depth {P : Type} (T : ProbeTree P) :
    (ofProbeTree T).probeDepth = T.depth := by
  induction T with
  | out v => simp [ofProbeTree, DecProc.probeDepth, ProbeTree.depth]
  | probe p k ih => simp [ofProbeTree, DecProc.probeDepth, ProbeTree.depth, ih]

theorem ofProbeTree_run {P : Type} (v : P → Bool) (T : ProbeTree P) (e : EncProc) :
    runProto v (ofProbeTree T) e = T.eval v := by
  induction T generalizing e with
  | out o => simp [ofProbeTree, runProto, ProbeTree.eval]
  | probe p k ih => simp [ofProbeTree, runProto, ProbeTree.eval, ih]

theorem toProbeTree_depth {P : Type} (d : DecProc P) :
    (toProbeTree d).depth ≤ d.probeDepth := by
  induction d with
  | out v => simp [toProbeTree, DecProc.probeDepth, ProbeTree.depth]
  | probe p k ih =>
      simp only [toProbeTree, DecProc.probeDepth, ProbeTree.depth]
      have h0 := ih false
      have h1 := ih true
      omega
  | send bit k ih => simpa [toProbeTree, DecProc.probeDepth] using ih
  | recv k ih =>
      simp only [toProbeTree, DecProc.probeDepth]
      have h0 := ih false
      omega

/-- With no forward bits in the skeleton, the conversation cannot affect the decoder. -/
theorem runProto_eq_of_no_fwd {P : Type} (v : P → Bool) :
    ∀ (T : PubTree) (d : DecProc P), DecFollows T d → T.fwdCost = 0 →
      ∀ e : EncProc, runProto v d e = (toProbeTree d).eval v := by
  intro T d
  induction d generalizing T with
  | out o => intro _ _ e; simp [runProto, toProbeTree, ProbeTree.eval]
  | probe p k ih =>
      intro hf h0 e
      cases hf with
      | probe hk => exact ih (v p) T (hk (v p)) h0 e
  | send bit k ih =>
      intro hf h0 e
      cases hf with
      | @send f bit k hk =>
          have hfc : (f bit).fwdCost = 0 := by
            rw [PubTree.fwdCost] at h0
            cases bit <;> omega
          have hrun : ∀ e' : EncProc, runProto v k e' = (toProbeTree k).eval v :=
            fun e' => ih (f bit) hk hfc e'
          cases e with
          | halt => simpa [runProto, toProbeTree] using hrun EncProc.halt
          | send c e' => simpa [runProto, toProbeTree] using hrun EncProc.halt
          | recv g => simpa [runProto, toProbeTree] using hrun (g bit)
  | recv k ih =>
      intro hf h0 _
      exfalso
      cases hf with
      | @recv f k hk =>
          rw [PubTree.fwdCost] at h0
          omega

/-! ### Boundedness -/

theorem corr9_nonneg {b B : ℕ} (enc : Tuple b B → EncProc)
    (dec : Table b → DecProc (Pos b B)) : 0 ≤ corr9 enc dec := abs_nonneg _

theorem corr9_le_one {b B : ℕ} (enc : Tuple b B → EncProc)
    (dec : Table b → DecProc (Pos b B)) : corr9 enc dec ≤ 1 := by
  unfold corr9
  calc |𝔼 g, 𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * lookupSign g x|
      ≤ 𝔼 g : Table b, |𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * lookupSign g x| :=
        abs_expect_le _ _
    _ ≤ 𝔼 _g : Table b, (1 : ℝ) := by
        refine expect_le_expect fun g _ => ?_
        refine (abs_expect_le _ _).trans ?_
        refine (expect_le_expect fun x _ => ?_).trans
          (le_of_eq (expect_const univ_nonempty (1 : ℝ)))
        rw [abs_mul, abs_tableSign, abs_lookupSign, one_mul]
    _ = 1 := expect_const univ_nonempty (1 : ℝ)

theorem achievable9_bddAbove (b B t r q : ℕ) : BddAbove (achievable9 b B t r q) := by
  refine ⟨1, ?_⟩
  rintro c ⟨T, enc, dec, -, rfl⟩
  exact corr9_le_one enc dec

theorem achievable9_nonempty (b B t r q : ℕ) : (achievable9 b B t r q).Nonempty := by
  refine ⟨corr9 (b := b) (B := B) (fun _ => EncProc.halt) (fun _ => DecProc.out false),
    PubTree.halt, _, _, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [PubTree.fwdCost]
  · simp [PubTree.bwdCost]
  · intro x; exact EncFollows.halt
  · intro g; exact DecFollows.out
  · intro g; simp [DecProc.probeDepth]

theorem le_Cstar9 {b B t r q : ℕ} {c : ℝ} (hc : c ∈ achievable9 b B t r q) :
    c ≤ Cstar9 b B t r q :=
  le_csSup (achievable9_bddAbove b B t r q) hc

theorem Cstar9_le {b B t r q : ℕ} {M : ℝ}
    (h : ∀ c ∈ achievable9 b B t r q, c ≤ M) : Cstar9 b B t r q ≤ M :=
  csSup_le (achievable9_nonempty b B t r q) h

/-! ### No forward bits -/

theorem theorem9_noForward : Theorem9NoForward := by
  intro b B t q
  have hsub1 : achievable9 b B t 0 q ⊆ achievable b B t 0 := by
    rintro c ⟨T, enc, dec, ⟨hf, -, -, hdf, hdep⟩, rfl⟩
    have hf0 : T.fwdCost = 0 := Nat.le_zero.mp hf
    refine ⟨1, fun _ => (0 : Fin 1), fun g _ => toProbeTree (dec g), ?_, ?_, ?_⟩
    · rw [Nat.cast_one, Real.rpow_zero]
    · intro g u
      exact le_trans (toProbeTree_depth (dec g)) (hdep g)
    · rw [corr, corr9]
      congr 1
      refine expect_congr rfl fun g _ => ?_
      refine expect_congr rfl fun x _ => ?_
      congr 2
      exact (runProto_eq_of_no_fwd (bits x) T (dec g) (hdf g) hf0 (enc x)).symm
  have hsub2 : achievable b B t 0 ⊆ achievable9 b B t 0 q := by
    rintro c ⟨n, enc, dec, hn, hdep, rfl⟩
    have hn1 : n = 1 := by
      rw [Real.rpow_zero] at hn
      have hle : n ≤ 1 := by exact_mod_cast hn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exfalso
        subst h0
        exact (enc (fun _ _ => false)).elim0
      · omega
    subst hn1
    refine ⟨PubTree.halt, fun _ => EncProc.halt,
      fun g => ofProbeTree (dec g (0 : Fin 1)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [PubTree.fwdCost]
    · simp [PubTree.bwdCost]
    · intro x; exact EncFollows.halt
    · intro g; exact ofProbeTree_follows _
    · intro g; rw [ofProbeTree_depth]; exact hdep g 0
    · rw [corr, corr9]
      congr 1
      refine expect_congr rfl fun g _ => ?_
      refine expect_congr rfl fun x _ => ?_
      rw [Subsingleton.elim (enc x) (0 : Fin 1), ofProbeTree_run]
  rw [Cstar9, Cstar, Set.Subset.antisymm hsub1 hsub2]

end

end ReadPrice

end SelectiveLookup
