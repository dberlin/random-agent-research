module

public import PromiseMajorityInstance

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus ParityReset Unbounded Unbounded.PromiseCode
variable {G : ℕ}

open Filter

def amplified (G : ℕ) := repeatInner (copies G) (majorityList G)

def constant := 22118400000*factor*loss

namespace Code
variable (C : Code G)

def F := total (copies G) C.outerSeed

def finalW := price (actual (amplified G)) C.F

def finalD := degree (blocks (repeatBlock (copies G) (blocksOf G))) (composition C.F (amplified G))

private lemma transfer_with_enumerations {I : Type} [Fintype I] {M : ℕ}
    {J : I → Type} [∀ i, Fintype (J i)] {src : Fintype (Blocks J)}
    {dst : Fintype (Blocks (repeatBlock M J))}
    (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) (varied : ∀ i, Nonconstant (g i))
    (ws : Enough M (∑ i, actual g i) (price (actual g) f))
    (ds : Enough M (∑ i, Fintype.card (J i)) (@degree _ _ _ src (blocks J) (composition f g))) :
    Within M (price (actual g) f) (price (actual (repeatInner M g)) (total M f)) ∧
    Within M (@degree _ _ _ src (blocks J) (composition f g))
      (@degree _ _ _ dst (blocks (repeatBlock M J)) (composition (total M f) (repeatInner M g))) := by
  rw [Subsingleton.elim src (inferInstance : Fintype (Blocks J))] at ds ⊢
  rw [Subsingleton.elim dst (inferInstance : Fintype (Blocks (repeatBlock M J)))]
  have e := preservation f g all varied ws ds
  exact ⟨e.1,e.2.1⟩

lemma repeated_estimates (h : Good G) :
    Within (copies G) C.W C.finalW ∧ Within (copies G) C.D C.finalD := by
  exact transfer_with_enumerations (src:=inferInstance) (dst:=inferInstance)
    C.outerSeed (majorityList G) inner_defined inner_both (C.weight_scale h) (C.physical_scale h)

lemma finalD_pos (h : Good G) : 0 < C.finalD := by
  have p := ((C.repeated_estimates h).2).1
  have z := Nat.mul_pos (pow_pos (arity_pos h) 4) (C.D_pos h)
  exact pos_of_mul_pos_right (lt_of_lt_of_le z p) (Nat.zero_le _)

lemma seed_ratio (h : Good G) (small : rate G ≤ 1/100) : G*C.D ≤ 22118400000*C.W := by
  have a := C.seed_cost h
  have b : G*4^G ≤ 230400000*C.W := by unfold L threshold at a; omega
  have d := C.physical_cost h small
  have u := good_d h
  have e := Nat.mul_le_mul_left G (show C.D ≤ 96*4^G by omega)
  rw [mul_left_comm G 96] at e
  omega

lemma actual_ratio (h : Good G) (small : rate G ≤ 1/100) : G*C.finalD ≤ constant*C.finalW := by
  obtain ⟨low,hi⟩ := C.repeated_estimates h
  calc
    _ ≤ G*(factor*copies G*C.D) := Nat.mul_le_mul_left _ hi.2
    _ = factor*copies G*(G*C.D) := by ring
    _ ≤ factor*copies G*(22118400000*C.W) := Nat.mul_le_mul_left _ (C.seed_ratio h small)
    _ = 22118400000*factor*(copies G*C.W) := by ring
    _ ≤ 22118400000*factor*(loss*C.finalW) := Nat.mul_le_mul_left _ low.1
    _ = _ := by rw [constant,mul_assoc (22118400000*factor)]

/-- Actual outer and sign-wire combination. The parity reset is applied
to the original nonconstant partial seed, not to a surrogate code. -/
theorem total_separation (h : Good G) (small : rate G ≤ 1/100) :
    (∀ x, ∃ b, C.F x = some b) ∧ Defined (amplified G) ∧
    (∀ i, Nonconstant (amplified G i)) ∧
    wildcard C.F (amplified G) = composition C.F (amplified G) ∧
    0 < C.finalD ∧ G*C.finalD ≤ constant*C.finalW :=
  ⟨fun x => total_defined _ x,inner_defined.repeat,fun i => inner_both i.2,
    forced _ _ inner_defined.repeat,C.finalD_pos h,C.actual_ratio h small⟩

end Code

theorem eventual_separation : ∀ᶠ G : ℕ in atTop, ∃ C : Code G,
    (∀ x, ∃ b, C.F x = some b) ∧ Defined (amplified G) ∧
    (∀ i, Nonconstant (amplified G i)) ∧
    wildcard C.F (amplified G) = composition C.F (amplified G) ∧
    0 < C.finalD ∧ G*C.finalD ≤ constant*C.finalW := by
  filter_upwards [eventually_precise] with G e
  obtain ⟨C⟩ := code_exists e.1
  exact ⟨C,C.total_separation e.1 e.2⟩

/-- In particular no universal multiplicative lower comparison survives
on total functions, even when every inner block is an odd majority. -/
theorem no_lower (c : ℕ) : ∃ G, ∃ C : Code G,
    (∀ x, ∃ b, C.F x = some b) ∧ Defined (amplified G) ∧
    (∀ i, Nonconstant (amplified G i)) ∧
    wildcard C.F (amplified G) = composition C.F (amplified G) ∧
    c*C.finalD < C.finalW := by
  obtain ⟨G,⟨C,f,a,b,e,p,h⟩,g⟩ := (eventual_separation.and (eventually_gt_atTop (constant*c))).exists
  have z := (Nat.mul_lt_mul_of_pos_right g p).trans_le h
  rw [Nat.mul_assoc] at z
  exact ⟨G,C,f,a,b,e,lt_of_mul_lt_mul_left z (Nat.zero_le _)⟩

end PartialComposition.MajoritySeed
