module

public import PromiseSharpPhysical

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset ParityReset
open scoped Classical
variable {G : ℕ}

lemma cap_bound (G : ℕ) : priceCap G ≤ 160*2^(100*G) := by
  have h : 100*G*2^(G-1) ≤ 2^(100*G) := by
    by_cases z : G = 0
    · simp [z]
    calc
      _ ≤ (2^7*2^G)*2^(G-1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n:=G)).le)
      _ = 2^(7+G+(G-1)) := by rw [pow_add,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold priceCap exponent cutoff
  rw [mul_assoc 128]
  omega

/-- Generic validity absorption from a one-copy upper bound. This does
not need to prove that the seed degree is nonzero. -/
lemma totalize_bound {I : Type} [Fintype I] {N D : ℕ} (f : Promise (Cube I))
    (size : Fintype.card I ≤ N^2) (pos : 0 < D) (bound : bdeg f ≤ D) :
    bdeg (total (N^4) f) ≤ factor*(N^4)*D := by
  have a := (amortization (N^4) f).2
  have low : (bdeg (validity f):ℝ) ≤ Real.sqrt ((N^4:ℕ):ℝ)*D := by
    rw [show N^4 = (N^2)^2 by rw [← pow_mul],Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
    exact_mod_cast ((validity_bound f).trans size).trans (Nat.le_mul_of_pos_right _ pos)
  have paid := mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg ((N^4:ℕ):ℝ))
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at paid
  have seed : (k:ℝ)*((N^4:ℕ):ℝ)*bdeg f ≤ k*((N^4:ℕ):ℝ)*D :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)
  have r : (bdeg (total (N^4) f):ℝ) ≤ 81*(56700+(k:ℝ))*((N^4:ℕ):ℝ)*D := by
    linarith only [a,paid,seed]
  unfold factor
  exact_mod_cast r

private abbrev blockEnumeration {I : Type} [Fintype I] (J : I → Type)
    [∀ i, Fintype (J i)] (M : ℕ) : Fintype (Blocks (repeatBlock M J)) := inferInstance

private lemma physical_with {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (M : ℕ) (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) (all : Defined g)
    (ft : Fintype (Blocks (repeatBlock M J))) :
    let _ : Fintype (Blocks (repeatBlock M J)) := ft
    degree (blocks (repeatBlock M J)) (composition (total M f) (repeatInner M g)) =
      bdeg (total M (packed f g)) := by
  have e : ft = blockEnumeration J M := Subsingleton.elim _ _
  rw [e]
  exact physical_eq M f g all

variable (E : Concrete G)

def finalD (M : ℕ) := degree (blocks (repeatBlock M (bundle (G:=G) (q:=100*G))))
  (composition (E.finalOuter M) (repeatInner M gate))

lemma finalD_eq (M : ℕ) :
    finalD E M = bdeg (total M (packed E.seed (gate (G:=G) (q:=100*G)))) := by
  exact physical_with M E.seed (gate (G:=G) (q:=100*G)) gate_defined inferInstance

private lemma seed_bound (h : 0 < G) (P : Filter G) :
    bdeg (packed E.seed (gate (G:=G) (q:=100*G))) ≤ 160*2^(100*G) := by
  rw [packed_degree]
  exact (physical E h P).trans (cap_bound G)

theorem upper (h : 0 < G) (P : Filter G) :
    finalD E (copies G (100*G)) ≤ factor * copies G (100*G) * (160*2^(100*G)) := by
  rw [finalD_eq]
  exact totalize_bound (N:=n G (100*G)) (D:=160*2^(100*G))
    (packed E.seed (gate (G:=G) (q:=100*G))) (seed_size (by omega : G ≤ 100*G))
    (by positivity) (seed_bound E h P)

/-- Conditional only on a deterministic scalar filter. The very same
outer function and total physical blocks realize both bounds. -/
theorem compare (h : 0 < G) (P : Filter G) :
    ∃ E : Concrete G, let M := copies G (100*G)
      (∀ z, ∃ b, E.finalOuter M z = some b) ∧
      Defined (repeatInner M (gate (G:=G) (q:=100*G))) ∧
      Fintype.card (Σ a : Fin M × Signs G (100*G), bundle a.2) ≤ (2^(100*G))^506 ∧
      finalD E M ≤ factor*M*(160*2^(100*G)) ∧
      (M:ℝ)*2^(100*G)*Real.sqrt G ≤ 2304000*(E.W M:ℝ) ∧
      (finalD E M:ℝ)*Real.sqrt G ≤ 368640000*(factor:ℝ)*(E.W M:ℝ) := by
  obtain ⟨C,all,defined,arity,lo⟩ := polynomial_example h
  let M := copies G (100*G)
  have up := upper C h P
  refine ⟨C,all,defined,arity,up,lo,?_⟩
  have u : (finalD C M:ℝ) ≤ (factor:ℝ)*M*(160*2^(100*G)) := by exact_mod_cast up
  apply (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) factor)]

end PartialComposition.Sharp
