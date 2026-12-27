module

public import Thm9_Embed
public import Thm9_Exact

/-!
# Theorem 9: zero feedback is exactly the fixed-message model

The decoder may probe before, between or after receives. Forcing the incoming
bits resolves only the receives, leaving the adaptive probe branches intact.
When the response budget is zero the consistent incoming string depends only on
the encoder, even if we vary the probe assignment independently of its input.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open scoped Classical

noncomputable section

variable {b B t r n : ℕ}

/-- Relabel leaves without changing the probe depth. -/
private theorem PTree.realize {P α : Type} (f : α → Bool) (d : PTree P α) :
    ∃ D : ProbeTree P, D.depth = d.depth ∧ ∀ w, D.eval w = f (d.eval w) := by
  induction d with
  | ret a => exact ⟨.out (f a), rfl, fun _ => rfl⟩
  | probe p k ih =>
    choose D hd he using ih
    refine ⟨.probe p D, ?_, fun w => he (w p) w⟩
    rw [ProbeTree.depth, PTree.depth, hd, hd]

/-- Every legal protocol without feedback has a fixed `r`-bit message and a
probe tree for each table and message, including unused messages. The simulation
agrees on every probe assignment, in particular on `bits x`. -/
theorem Legal9.to_oneWay {T : PubTree} {e : Tuple b B → EncProc}
    {d : Table b → DecProc (Pos b B)} (h : Legal9 b B t r 0 T e d) :
    ∃ (enc : Tuple b B → Fin (2 ^ r)) (dec : Table b → Fin (2 ^ r) → ProbeTree (Pos b B)),
      (∀ g m, (dec g m).depth ≤ t) ∧
      ∀ g x w, (dec g (enc x)).eval w = runProto w (d g) (e x) := by
  obtain ⟨hf, hb, he, hd, ht⟩ := h
  let E : (Fin r → Bool) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let msg := fun x => encStream (e x) (streamOf [])
  choose dec hdep heval using fun (g : Table b) (m : Fin (2 ^ r)) =>
    (decForced (d g) (padf (E.symm m))).realize Prod.fst
  refine ⟨fun x => E (restrF r (streamOf (msg x))), dec, ?_, ?_⟩
  · intro g m
    rw [hdep]
    exact (decForced_depth _ _).trans (ht g)
  · intro g x w
    obtain ⟨u, hrun, hc, _⟩ := proto_consistent w (d g) T (e x) (hd g) (he x)
    have hnil : ((decForced (d g) u).eval w).2 = [] :=
      List.length_eq_zero_iff.mp (Nat.le_zero.mp
        ((decForced_response_length w (d g) T (hd g) u).trans hb))
    unfold ConsistentStr at hc
    rw [hnil] at hc
    have hlen : (msg x).length ≤ r := (encStream_length_le _ _ (he x) _).trans hf
    rw [heval, E.symm_apply_apply, padf_restrF_streamOf hlen,
      show streamOf (msg x) = u from hc.symm, hrun]

/-- Pointwise version of the embedding: send a codeword and then run the
specified tree, using a total decoder even on codewords outside the image. -/
theorem oneWay_to_Legal9 (enc : Tuple b B → Fin n)
    (dec : Table b → Fin n → ProbeTree (Pos b B)) (hn : n ≤ 2 ^ r)
    (ht : ∀ g m, (dec g m).depth ≤ t) :
    ∃ T e d, Legal9 b B t r 0 T e d ∧
      ∀ g x w, runProto w (d g) (e x) = (dec g (enc x)).eval w := by
  have : Nonempty (Fin n) := ⟨enc (fun _ _ => false)⟩
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin r → Bool) := by simpa using hn
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hcard
  let inv := Function.invFun E
  have hinv : ∀ m, inv (E m) = m := Function.leftInverse_invFun E.injective
  refine ⟨fwdSkel r, fun x => sendBits r (padf (E (enc x))),
    fun g => recvBits r (fun u => ofProbeTree (dec g (inv (restrF r u)))),
    ⟨(fwdSkel_fwdCost r).le, (fwdSkel_bwdCost r).le, fun _ => sendBits_follows _ _,
      fun _ => recvBits_follows _ _ fun _ => ofProbeTree_follows _, ?_⟩, ?_⟩
  · intro g
    refine recvBits_depth _ _ fun u => ?_
    rw [ofProbeTree_depth]
    exact ht g _
  · intro g x w
    have hrest : restrF r (padf (E (enc x))) = E (enc x) := by
      funext i
      simp [restrF, padf, i.2]
    rw [recvBits_run, truncTo_padf, ofProbeTree_run, hrest, hinv]

/-- The entire sets of achievable correlations coincide, not just their suprema. -/
theorem achievable9_zero_feedback (b B t r : ℕ) :
    achievable9 b B t r 0 = achievable b B t (r : ℝ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨T, e, d, h, rfl⟩
    obtain ⟨enc, dec, ht, hrun⟩ := h.to_oneWay
    refine ⟨_, enc, dec, ?_, ht, ?_⟩
    · rw [Real.rpow_natCast]; norm_cast
    · simp only [corr, corr9, hrun]
  · rintro _ ⟨n, enc, dec, hn, ht, rfl⟩
    rw [Real.rpow_natCast] at hn
    obtain ⟨T, e, d, h, hrun⟩ := oneWay_to_Legal9 (r := r) enc dec (by exact_mod_cast hn) ht
    exact ⟨T, e, d, h, by simp only [corr9, corr, hrun]⟩

theorem Cstar9_zero_feedback (b B t r : ℕ) :
    Cstar9 b B t r 0 = Cstar b B t (r : ℝ) := by
  rw [Cstar9, achievable9_zero_feedback, Cstar]

/-- For exact prediction the price in forward bits is the rounded-up binary
logarithm of the minimum number of fixed messages, at every probe budget. -/
theorem exactFwd_zero_feedback (b B t : ℕ) :
    exactFwd b B t 0 = Nat.clog 2 (exactMessages b B t) := by
  have hm : exactFwd b B t 0 ∈ exactSet b B t 0 := Nat.sInf_mem ⟨_, mem_exactSet b B t 0⟩
  obtain ⟨T, e, d, h, hex⟩ := hm
  obtain ⟨enc, dec, ht, hrun⟩ := h.to_oneWay
  let S := {n : ℕ | ∃ (u : Tuple b B → Fin n) (D : Table b → Fin n → ProbeTree (Pos b B)),
    (∀ g m, (D g m).depth ≤ t) ∧ Exact u D}
  have hmem : 2 ^ exactFwd b B t 0 ∈ S := by
    refine ⟨enc, dec, ht, ?_⟩
    intro g x
    rw [hrun, hex g x]
  apply le_antisymm
  · have hmin : exactMessages b B t ∈ S := Nat.sInf_mem ⟨_, hmem⟩
    obtain ⟨u, D, hD, hu⟩ := hmin
    obtain ⟨T', e', d', h', hr⟩ := oneWay_to_Legal9 u D (Nat.le_pow_clog (by norm_num : 1 < 2) _) hD
    refine Nat.sInf_le ⟨T', e', d', h', ?_⟩
    intro g x
    rw [hr, hu g x]
  · exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Nat.sInf_le hmem)

#print axioms Legal9.to_oneWay
#print axioms oneWay_to_Legal9
#print axioms achievable9_zero_feedback
#print axioms Cstar9_zero_feedback
#print axioms exactFwd_zero_feedback

end

end SelectiveLookup.ReadPrice
