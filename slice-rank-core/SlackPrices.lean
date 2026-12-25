module

public import SlackExtend
public import SlackPair
public import SlackProtectProfile

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule JointKernel

namespace JointKernel
variable {E K X Y : Type} [Field E] [Field K]

private theorem factor {V : Type} [AddCommGroup V] [Module K V]
    (P A : Module.End K V) (h : LinearMap.ker P ≤ LinearMap.ker A) :
    ∃ L : Module.End K V, ∀ v, L (P v) = A v := by
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨L,hL⟩ := (A.comp S).exists_extend
  refine ⟨L, fun v => (DFunLike.congr_fun hL (P.rangeRestrict v)).trans ?_⟩
  change A (S (P.rangeRestrict v)) = A v
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
  apply h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hS (P.rangeRestrict v))

variable [Fintype X]

/-- Two realizations of each quotient give the same test budgets. The
comparison maps only need to invert each other on the respective images. -/
theorem HasTests.of_ker_eq {s t : ℕ} {W : Submodule K (X → Y → K)}
    {P A : Module.End K (X → K)} {Q D : Module.End K (Y → K)}
    (tests : HasTests (W.map (compressPair P Q)) s t)
    (hp : LinearMap.ker P = LinearMap.ker A) (hq : LinearMap.ker Q = LinearMap.ker D) :
    HasTests (W.map (compressPair A D)) s t := by
  obtain ⟨B,hB⟩ := factor P A hp.le
  obtain ⟨C,hC⟩ := factor Q D hq.le
  obtain ⟨L,hL⟩ := factor A P hp.ge
  obtain ⟨R,hR⟩ := factor D Q hq.ge
  have image : W.map (compressPair A D) = (W.map (compressPair P Q)).map (compressPair B C) := by
    have eq (M : X → Y → K) : compressPair B C (compressPair P Q M) = compressPair A D M := by
      funext x
      change C (rowOutput ((LinearMap.proj x).comp B) (compressPair P Q M)) = _
      rw [rowOutput_compressPair, hC]
      exact congrArg D (funext fun y => congrFun (hB (fun i => M i y)) x)
    ext M
    constructor
    · rintro ⟨N,hN,rfl⟩
      exact ⟨_,mem_map_of_mem hN,eq N⟩
    · rintro ⟨_,⟨N,hN,rfl⟩,rfl⟩
      exact ⟨_,hN,(eq N).symm⟩
  rw [image]
  refine (tests.of_retractions B C L R ?_ ?_).1
  · rintro _ ⟨M,_,rfl⟩ y
    change L (B (colOutput (LinearMap.proj y) (compressPair P Q M))) =
      colOutput (LinearMap.proj y) (compressPair P Q M)
    rw [colOutput_compressPair, hB, hL]
  · rintro _ ⟨M,_,rfl⟩ x
    exact (congrArg R (hC (rowOutput ((LinearMap.proj x).comp P) M))).trans (hR _)

/-- Coefficientwise extension commutes with taking the kernel. -/
private theorem extend_end (f : E →+* K) (P : Module.End E (X → E)) :
    ∃ A : Module.End K (X → K), LinearMap.ker A = extendSpace f (LinearMap.ker P) ∧
      ∀ v : X → E, A (fun x => f (v x)) = fun x => f (P v x) := by
  choose w hw using fun x => coefficients ((LinearMap.proj x).comp P)
  have val (v : X → E) (x : X) : P v x = ∑ i, w x i * v i := hw x v
  let A := (Matrix.of fun x i => f (w x i)).mulVecLin
  have entry (u : X → K) (x : X) : A u x = ∑ i, f (w x i) * u i := rfl
  have agree (v : X → E) : A (fun x => f (v x)) = fun x => f (P v x) := by
    funext x
    simp only [entry, val, map_sum, map_mul]
  refine ⟨A, le_antisymm ?_ (span_le.mpr ?_), agree⟩
  · intro u hu
    apply coefficient_mem
    intro p hp
    rw [LinearMap.mem_ker]
    funext x
    have z := congrArg p (congrFun (LinearMap.mem_ker.mp hu) x)
    simpa only [entry, map_sum, hp, Pi.zero_apply, map_zero, val] using z
  · rintro _ ⟨v,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, agree, LinearMap.mem_ker.mp v.property]
    exact funext fun _ => map_zero f

variable [Fintype Y]

/-- Extend the projected generators and then change quotient realizations.
The original `strip` applies its two maps in the opposite order. -/
theorem HasTests.change_quotients {J : Type} {s t : ℕ} (f : E →+* K) (g : J → X → Y → E)
    (P : Module.End E (X → E)) (Q : Module.End E (Y → E))
    {A : Module.End K (X → K)} {D : Module.End K (Y → K)}
    (ha : LinearMap.ker A = extendSpace f (LinearMap.ker P))
    (hd : LinearMap.ker D = extendSpace f (LinearMap.ker Q))
    (tests : HasTests (span K (Set.range fun i x y => f (strip P Q (g i) x y))) s t) :
    HasTests ((span K (Set.range fun i x y => f (g i x y))).map (compressPair A D)) s t := by
  obtain ⟨B,hB,b⟩ := extend_end f P
  obtain ⟨C,hC,c⟩ := extend_end f Q
  refine HasTests.of_ker_eq ?_ (hB.trans ha.symm) (hC.trans hd.symm)
  rw [Submodule.map_span, ← Set.range_comp]
  have eq (i : J) : compressPair B C (fun x y => f (g i x y)) =
      fun x y => f (strip P Q (g i) x y) := by
    funext x y
    rw [show compressPair B C (fun x y => f (g i x y)) x y =
        B (fun a => C (fun z => f (g i a z)) y) x from
      congrFun (colOutput_compressPair B C (LinearMap.proj y) (fun x y => f (g i x y))) x]
    simp_rw [c]
    exact congrFun (b (fun a => Q (g i a) y)) x
  rw [Function.comp_def, funext eq]
  exact tests

#check HasTests.of_ker_eq
#print axioms HasTests.of_ker_eq
#check HasTests.change_quotients
#print axioms HasTests.change_quotients
end JointKernel

namespace Rectangular.Slack.RowSystem
open Widths
variable {I E K : Type} [Field E] [Field K] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    {s : I} {l q e : ℕ} {G : RowSystem X E s l}

/-- The allowed set is fixed before choosing either axis, the base point,
or the realizations of the two quotients over the common field. -/
theorem Qualifies.prices (hG : G.Qualifies e) (he : e ≤ q) (hl : l < q)
    (f : E →+* K) (hf : HasJointLifts f) :
    ∃ R : Set I, (∀ p, p ∉ R → ∀ x₀, G.singles p x₀ = ⊥) ∧
      ∀ p b, p ≠ b → s ≠ p → s ≠ b → ∀ (x₀ : ∀ i, X i)
        (A : Module.End K (X p → K)) (D : Module.End K (X b → K)),
        LinearMap.ker A = extendSpace f (G.singles p x₀) →
        LinearMap.ker D = extendSpace f (G.singles b x₀) →
        let W := (span K (Set.range fun M : G.pairs p b x₀ =>
          fun x y => f (M.val x y))).map (compressPair A D)
        finrank K W ≤ q ∧ (p ∈ R → b ∈ R → HasTests W (root q e) (root q e)) ∧
          (p ∈ R → HasTests W 0 (Widths.columns q e)) := by
  obtain ⟨R,single,pair⟩ := hG
  refine ⟨{p | Allowed R p}, ?_, ?_⟩
  · intro p hp x₀
    apply eq_bot_iff.mpr
    apply span_le.mpr
    rintro _ ⟨j,hj,_⟩
    exact (hp (single j p hj)).elim
  intro p b ne sp sb x₀ A D ha hd
  obtain ⟨P,Q,J,_,g,size,space,hP,hQ,_,H⟩ := pair p b ne sp sb x₀
  have bound := size.trans hl.le
  rw [← hP] at ha
  rw [← hQ] at hd
  let := f.toAlgebra
  have lift : (span K (Set.range fun M : G.pairs p b x₀ => fun x y => f (M.val x y))) =
      span K (Set.range (liftGenerators K g)) := by
    change SlackInterior.extendMatrices K (G.pairs p b x₀) = _
    rw [← space, SlackInterior.extendMatrices_span]
  rw [lift]
  refine ⟨(finrank_map_le _ _).trans ((finrank_range_le_card _).trans bound), ?_, ?_⟩
  · intro left right
    obtain ⟨u,hu⟩ := hf (X p) (X b)
    exact HasTests.change_quotients f g P Q ha hd (H.extend_both left right he f u hu)
  · intro left
    obtain ⟨u,hu⟩ := hf (Fin (rounds (Fintype.card J) e) × X b) Empty
    exact HasTests.change_quotients f g P Q ha hd (H.extend_first left bound he f u hu)

#check Qualifies.prices
#print axioms Qualifies.prices
end Rectangular.Slack.RowSystem
end SliceCore.Block
