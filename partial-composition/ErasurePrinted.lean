module

public import ErasureList
public import ErasureRates

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Slot Unbounded
open scoped Classical
variable {N : ℕ}

/-- Four independent statements for the one numerical promise. Each
    threshold uses its own integer reserve, before any asymptotic loss. -/
theorem printed (large : 32 ≤ depth N) :
    let h : 16 ≤ depth N := by omega
    N < 2^68 * bdeg (emitted h).promise ∧
    ∀ E : Finset (Cube (Fin N)),
      let F := erased h E
      let s := sdeg (ordinary _) F
      let u := udeg (ordinary _) F
      (∀ ε, 0 ≤ ε → ε < 1 → s ≤ u ε ∧ u ε ≤ u 0 ∧ u 0 ≤ Width N) ∧
      (E.card < 2^(N-reserve N) →
        (4*groups N/11+1)^(plan N).length ≤ Signal.cost (valid h) 0 (plan N) ∧
        Signal.cost (valid h) 0 (plan N) ≤ s) ∧
      (E.card < 2^(N-exactReserve N) →
        ∀ ε, 0 ≤ ε → ε * railCount N (plan N).length < 1 → Width N ≤ 2*u ε) ∧
      (E.card < 2^(N-slotReserve N) → 2*Width N ≤ 11*s ∧ (Plenty N → Width N ≤ 2*s) ∧
        ∀ ε, regime N ε → Width N ≤ 2*u ε) := by
  intro h
  obtain ⟨P,⟨a⟩,width,hard,_⟩ := linear_promise_degrees h
  rw [same_list h a]
  refine ⟨hard,fun E => ?_⟩
  have w : Width N = P.width := width.symm
  rw [same_after h a,w]
  exact ⟨compare P E,routed a h E,fun few _ lo hi => paired a h E few lo hi,full a large E⟩

/-- The manuscript's interval expressed without a reciprocal error
    condition. Equality at its upper endpoint is not asserted. -/
lemma accuracy {ε : ℝ} (lo : 0 ≤ ε) (hi : ε < (groups N:ℝ)^2/((groups N:ℝ)^2+1)) :
    regime N ε := by
  have hk : (0:ℝ) < groups N := Nat.cast_pos.mpr (by unfold groups; positivity)
  refine ⟨lo,?_⟩
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < (groups N:ℝ)^2+1)).mp hi
  have e : 1 + 1/(groups N:ℝ)^2 = ((groups N:ℝ)^2+1)/(groups N:ℝ)^2 := by
    rw [add_div,div_self (by positivity)]
  rw [e,← mul_div_assoc,div_lt_one (by positivity)]
  exact h

end PartialComposition.Secret.Linear.Erasure
