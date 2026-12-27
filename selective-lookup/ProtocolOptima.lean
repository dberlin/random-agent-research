module

public import FirstBit
public import Thm9_RoundingProtocol
public import Thm9_Exact

@[expose] public section
namespace SelectiveLookup
open Finset Matrix
open scoped Classical
noncomputable section

namespace ReadPrice.Rounding

/-- Send a covering subset of the classes, return all its entries, and send
one last parity bit. The class count is rounded *before* taking the binomial. -/
theorem exactFwd_choose (b B t q : ℕ) (hn : 1 ≤ n0 b B t) (hq : n0 b B t ≤ q) :
    let J := max (n0 b B t) ⌈(2 : ℝ) ^ b / (kblk b B t q : ℝ)⌉₊
    exactFwd b B t q ≤ 1 + Nat.clog 2 (J.choose (n0 b B t)) := by
  intro J
  have hk : 1 ≤ kblk b B t q := Nat.div_pos hq hn
  have hcap : 2 ^ b ≤ J * kblk b B t q := by
    have hh : (2 : ℝ) ^ b / (kblk b B t q : ℝ) ≤ (J : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact_mod_cast (div_le_iff₀ (by positivity)).mp hh
  have D : Design b B t q (1 + Nat.clog 2 (J.choose (n0 b B t))) J := by
    refine ⟨by omega, hn, hq, le_max_left _ _, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.le_pow_clog (by decide) _
  rw [exactFwd_eq]
  exact Nat.sInf_le ⟨_, D.encoder, D.decoder, D.legal, D.exact_of_fine hcap⟩

end ReadPrice.Rounding

namespace FirstBit

/-- Even for an arbitrary address law and no communication at all, the
optimal absolute correlation is a maximum, not just a supremum. -/
theorem optCorr_attained {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]
    (μ : E → ℝ) (odd : E → Vec ι) (r q : ℕ) :
    ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧ corr μ odd P = optCorr μ odd r q := by
  let S := {c | ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧ corr μ odd P = c}
  let score := fun f : E → Vec ι → ZMod 2 =>
    |∑ e, μ e * ((∑ g : Vec ι, sgn (f e g) * sgn (odd e ⬝ᵥ g)) / (Fintype.card (Vec ι) : ℝ))|
  have hf : S.Finite := by
    refine (Set.finite_range score).subset ?_
    rintro c ⟨P, -, -, rfl⟩
    exact ⟨P.run, rfl⟩
  have hne : S.Nonempty := ⟨_, Proto.leaf (fun _ => 0), Nat.zero_le _, Nat.zero_le _, rfl⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨m,hm,hmax⟩ := exists_max_image hf.toFinset id ⟨x, hf.mem_toFinset.mpr hx⟩
  have h : IsGreatest S m := ⟨hf.mem_toFinset.mp hm, fun y hy => hmax y (hf.mem_toFinset.mpr hy)⟩
  change sSup S ∈ S
  rw [h.csSup_eq]
  exact h.1

end FirstBit

#print axioms ReadPrice.Rounding.exactFwd_choose
#print axioms FirstBit.optCorr_attained
end
end SelectiveLookup
