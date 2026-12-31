module

public import LiftRates
public import LiftFamily

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Secret Secret.Linear Filter
open scoped Classical

/-- Proposition 12 specialized to the explicit constant-width construction.
    Its witnesses do not depend on the supplied communication constant.
    Only the dimension threshold for the calibrated bound may depend on it. -/
theorem explicit_prices (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    ∃ h w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
      ∃ hn : Printed.threshold h ≤ n,
        let f := (Printed.emit h n hn).family.promise
        Upper f (n^c*4^w) ∧ Checks f (Nat.clog 2 n*c + 2*w) ∧
          Bounds f (A*(n:ℝ)^(1-ε)) ∧ Calibrated f a (A*(n:ℝ)^(1-ε)/(52*a)) := by
  obtain ⟨h,w,c,A,pos,bounds⟩ := constant_width_costs ε lo hi
  refine ⟨h,w,c,A,pos,fun a ha => ?_⟩
  filter_upwards [eventually_ge_atTop (Printed.threshold h),rate_threshold hi pos a] with n hn high
  obtain ⟨u,g,b⟩ := bounds n hn
  exact ⟨hn,u,g,b,calibrated_of_bounds b ha high⟩

lemma depth_eventually (d : ℕ) : ∀ᶠ N : ℕ in atTop, d ≤ depth N := by
  filter_upwards [eventually_ge_atTop (2^(2^d):ℕ)] with N h
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2) h)

/-- One fixed choice of list for each sufficiently large dimension, before
    `a`, the protocol cost, or any acceptance probabilities are supplied.
    Includes an exact one-way upper bound for both totalizations. -/
theorem numerical_prices :
    ∃ family : ∀ N, 16 ≤ depth N → Printed N,
      (∀ N h,
        let P := family N h
        P.width ≤ 2^((depth N+11)*(1+4*(depth N+1))) ∧
        (∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
           (places : Fin (groups N ^ (plan N).length) ≃ P.L),
          ∀ i, (emitTerm N h i).1 = P.family.color (terms i).val ∧
            ∀ j : Fin (groups N ^ (plan N).length),
              (emitTerm N h i).2.1[j.val] = (P.family.key (terms i).val (places j)).val) ∧
        Upper P.family.promise (2^(82*P.width)) ∧ Checks P.family.promise (82*P.width) ∧
        Bounds P.family.promise ((N:ℝ)/2^68) ∧
        ∀ b, (∀ x, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
          Monotone (P.family.colorOr b) ∧
          Bounds (fun x => some ((numericalCircuit N).eval x b)) ((N:ℝ)/2^68)) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop, ∃ h : 16 ≤ depth N,
        Calibrated (family N h).family.promise a ((N:ℝ)/2^68/(52*a)) ∧
          ∀ b, Calibrated (fun x => some ((numericalCircuit N).eval x b)) a ((N:ℝ)/2^68/(52*a)) := by
  choose family proof using fun N (h : 16 ≤ depth N) => linear_costs h
  refine ⟨family,proof,fun a ha => ?_⟩
  have lim : ∀ᶠ N : ℕ in atTop, 52*(a+3) ≤ (N:ℝ)/2^68 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (52*(a+3)*2^68))] with N hn
    exact (le_div_iff₀ (by positivity)).mpr hn
  filter_upwards [depth_eventually 16,lim] with N h big
  obtain ⟨_,_,_,_,b,t⟩ := proof N h
  exact ⟨h,calibrated_of_bounds b ha big,fun i => calibrated_of_bounds (t i).2.2 ha big⟩

end PartialComposition.Pattern
