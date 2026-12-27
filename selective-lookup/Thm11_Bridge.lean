module

public import Thm10_Bridge
public import Thm11_Gain
public import Theorem9

/-! The first-bit theorem in the public protocol model. The two zero-probe
models agree on every achievable correlation, including below the optimum. -/

set_option autoImplicit false

@[expose] public section
namespace SelectiveLookup.ReadPrice
open Finset FirstBit Thm6S
open scoped BigOperators
noncomputable section

namespace NoProbe
variable {b B r q : ℕ}

private def tableEquiv (b : ℕ) : Table b ≃ Vec (Word b) where
  toFun g := toZ ∘ g
  invFun g i := decide (g i = 1)
  left_inv g := by
    funext i
    change decide (toZ (g i) = 1) = g i
    cases g i <;> decide
  right_inv g := funext fun i => toZ_decide (g i)

private theorem uniform_expect (f : Tuple b B → ℝ) :
    (𝔼 x, f x) = ∑ x, uniformLaw (Word b) B x * f x := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, uniformLaw]

/-- Pointwise matching outputs suffice: averaging also transports the target
character and the uniform measures on the two table representations. -/
theorem corr_eq_corr9 (p : Proto (Tuple b B) (Vec (Word b)))
    (e : Tuple b B → EncProc) (d : Table b → DecProc (Pos b B))
    (h : ∀ x g, p.run x (toZ ∘ g) = toZ (runProto (bits x) (d g) (e x))) :
    FirstBit.corr (uniformLaw (Word b) B) oddVec p = corr9 e d := by
  rw [FirstBit.corr, corr9, expect_comm, uniform_expect]
  congr 1
  refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.card_congr (tableEquiv b),
    ← Equiv.sum_comp (tableEquiv b) (fun g => FirstBit.sgn (p.run x g) * FirstBit.sgn (oddVec x ⬝ᵥ g))]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  change Thm6S.sgn (p.run x (toZ ∘ g)) * Thm6S.sgn (oddVec x ⬝ᵥ (toZ ∘ g)) = _
  rw [h, ← sum_lookup_eq, Thm6S.sgn_sum, lookupSign]
  simp only [tableSign_eq, Function.comp_apply]

/-- Join a legal public protocol, matching the output even when the private
probe assignment is unrelated to the encoder input. -/
theorem of_public {T : PubTree} {e : Tuple b B → EncProc} {d : Table b → DecProc (Pos b B)}
    (h : Legal9 b B 0 r q T e d) :
    ∃ p : Proto (Tuple b B) (Vec (Word b)), p.fwd = T.fwdCost ∧ p.fb = T.bwdCost ∧
      ∀ x g v, p.run x (toZ ∘ g) = toZ (runProto v (d g) (e x)) := by
  obtain ⟨_, _, he, hd, hp⟩ := h
  obtain ⟨p, hf, hb, hr⟩ := join T e (d ∘ (tableEquiv b).symm)
  refine ⟨p, hf, hb, ?_⟩
  intro x g v
  have ho := hr x (tableEquiv b g) (he x) (hd _) (hp _) v
  rw [Function.comp_apply, Equiv.symm_apply_apply] at ho
  exact ho

/-- Split a communication tree into legal processes on Boolean tables. -/
theorem to_public (p : Proto (Tuple b B) (Vec (Word b))) :
    ∃ T e d, Legal9 b B 0 p.fwd p.fb T e d ∧ T.fwdCost = p.fwd ∧ T.bwdCost = p.fb ∧
      ∀ x g v, p.run x (toZ ∘ g) = toZ (runProto v (d g) (e x)) := by
  obtain ⟨T, e, d, hf, hb, he, hd, hp, hr⟩ := separate p (Pos b B)
  exact ⟨T, e, fun g => d (toZ ∘ g), ⟨hf.le, hb.le, he, fun _ => hd _, fun _ => hp _⟩,
    hf, hb, fun x g v => (hr x (toZ ∘ g) v).symm⟩

end NoProbe

/-- Full feasible set for independent uniform addresses and a fair table.
No positivity assumptions on widths, tuple lengths, or budgets are needed. -/
theorem achievable9_zero_probes (b B r q : ℕ) :
    achievable9 b B 0 r q = {c | ∃ p : Proto (Tuple b B) (Vec (Word b)),
      p.fwd ≤ r ∧ p.fb ≤ q ∧ FirstBit.corr (uniformLaw (Word b) B) oddVec p = c} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨T, e, d, h, rfl⟩
    obtain ⟨p, hf, hb, hr⟩ := NoProbe.of_public h
    exact ⟨p, hf.trans_le h.1, hb.trans_le h.2.1,
      NoProbe.corr_eq_corr9 p e d (fun x g => hr x g (bits x))⟩
  · rintro _ ⟨p, hf, hb, rfl⟩
    obtain ⟨T, e, d, h, _, _, hr⟩ := NoProbe.to_public p
    exact ⟨T, e, d, ⟨h.1.trans hf, h.2.1.trans hb, h.2.2⟩,
      (NoProbe.corr_eq_corr9 p e d (fun x g => hr x g (bits x))).symm⟩

theorem optCorr_eq_Cstar9 (b B r q : ℕ) :
    optCorr (uniformLaw (Word b) B) oddVec r q = Cstar9 b B 0 r q := by
  rw [Cstar9, achievable9_zero_probes, optCorr]

/-- The two maxima have witnesses with identical costs and identical outputs
on every input, not merely the same expected payoff. -/
theorem zero_probes_attained (b B r q : ℕ) :
    ∃ p : Proto (Tuple b B) (Vec (Word b)), ∃ T e d,
      p.fwd ≤ r ∧ p.fb ≤ q ∧ Legal9 b B 0 r q T e d ∧
      p.fwd = T.fwdCost ∧ p.fb = T.bwdCost ∧
      (∀ x g v, p.run x (toZ ∘ g) = toZ (runProto v (d g) (e x))) ∧
      FirstBit.corr (uniformLaw (Word b) B) oddVec p = optCorr (uniformLaw (Word b) B) oddVec r q ∧
      corr9 e d = Cstar9 b B 0 r q := by
  obtain ⟨T, e, d, h, hc⟩ := Cstar9_mem b B 0 r q
  obtain ⟨p, hf, hb, hr⟩ := NoProbe.of_public h
  refine ⟨p, T, e, d, hf.trans_le h.1, hb.trans_le h.2.1, h, hf, hb, hr, ?_, hc⟩
  rw [NoProbe.corr_eq_corr9 p e d (fun x g => hr x g (bits x)), hc, optCorr_eq_Cstar9]

/-- Zero- and one-bit moment bounds in the public model, with no feedback. -/
theorem Cstar9_uniform_moments (b B : ℕ) :
    Cstar9 b B 0 0 0 = signMoment (Word b) B ∧
    √(signMoment (Word b) (2 * B)) / (4 * √3) ≤ Cstar9 b B 0 1 0 ∧
    Cstar9 b B 0 1 0 ≤ √(2 * signMoment (Word b) (2 * B)) := by
  simpa only [optCorr_eq_Cstar9] using uniform_protocols (ι := Word b) B

/-- The additive base-two logarithmic gain of the first bit, with `M = 2^b`.
Both correlations are positive even at `b = 0` or `B = 0`. -/
theorem Cstar9_uniform_gain (b B : ℕ) :
    0 < Cstar9 b B 0 0 0 ∧ 0 < Cstar9 b B 0 1 0 ∧
    |Real.logb 2 (Cstar9 b B 0 1 0 / Cstar9 b B 0 0 0) - (B : ℝ) / 2| ≤
      32 * (1 + (B : ℝ) ^ 2 / (2 : ℝ) ^ b) := by
  simpa only [optCorr_eq_Cstar9, card_word, Nat.cast_pow, Nat.cast_ofNat] using
    theorem11_uniform_gain (Word b) B

#print axioms NoProbe.corr_eq_corr9
#print axioms achievable9_zero_probes
#print axioms optCorr_eq_Cstar9
#print axioms zero_probes_attained
#print axioms Cstar9_uniform_moments
#print axioms Cstar9_uniform_gain

end
end SelectiveLookup.ReadPrice
