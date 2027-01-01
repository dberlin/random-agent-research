module

public import PromiseMajorityCode

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus ParityReset Unbounded Unbounded.PromiseCode
variable {G : ℕ}

abbrev blocksOf (G : ℕ) := part (Main G) (Aux G)

def majorityList (G : ℕ) := inner (Main G) (Aux G)

def arity (G : ℕ) := Fintype.card (Wires G)

def copies (G : ℕ) := arity G ^ 4

lemma main_arity (i : Fin G) : 2^(B G * dyadic i) ≤ arity G := by
  let inc (j : Main G i) : Wires G := .inl ⟨i,j⟩
  have inj : Function.Injective inc := by
    intro a b e
    simpa [inc] using e
  simpa only [arity,Main,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

lemma arity_pos (h : Good G) : 0 < arity G := lt_of_lt_of_le (by positivity) (main_arity ⟨0,h.pos⟩)

lemma model_le_arity (h : Good G) (a : Wires G) : model (Main G) (Aux G) a ≤ arity G := by
  cases a with
  | inl q =>
    have p : 0 < B G := by unfold B; positivity
    have l := Nat.le_mul_of_pos_left (dyadic q.1) p
    exact l.trans ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans (main_arity q.1))
  | inr _ => exact arity_pos h

lemma sum_capacity (h : Good G) {u : Wires G → ℕ} (w : ∀ i, u i ≤ model (Main G) (Aux G) i) :
    ∑ i, u i ≤ arity G ^ 2 := by
  calc
    _ ≤ ∑ _i : Wires G, arity G := sum_le_sum fun i _ => (w i).trans (model_le_arity h i)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,sq]; rfl

lemma enough_at {r b : ℕ} (room : r ≤ arity G ^ 2) (pos : 0 < b) :
    Enough (copies G) r b := by
  unfold Enough copies
  rw [show arity G ^ 4 = (arity G ^ 2)^2 by rw [← pow_mul],Nat.cast_pow,
    Real.sqrt_sq (by positivity)]
  exact (Nat.cast_le.mpr room).trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast pos))

namespace Code
variable (C : Code G)

def W := price (actual (majorityList G)) C.outerSeed

def D := degree (blocks (blocksOf G)) (composition C.outerSeed (majorityList G))

lemma both_outer (h : Good G) : Nonconstant C.outerSeed := by
  intro b
  obtain ⟨x,e⟩ := both C.hidden b
  exact ⟨encode C.A x,(on_word (C.injective h) (readSign C.b) x).trans (congrArg some e)⟩

lemma seed_cost (h : Good G) : L G/64 < 36*C.W :=
  price_obstruction C.hidden (fun a => (inner_cost a).1)
    (fun a => bdeg_pos (inner_both a)) (C.injective h)

private lemma change_promise {U Ω : Type} [Fintype U] {F : Fintype Ω}
    {B : Bits U Ω} {f g : Promise Ω} {n : ℕ}
    (h : @degree _ _ _ F B f ≤ n) (e : f = g) [F' : Fintype Ω] :
    @degree _ _ _ F' B g ≤ n := by
  rw [Subsingleton.elim F' F,← e]
  exact h

private lemma positive_transport {U Ω : Type} [Fintype U] {F : Fintype Ω}
    {B : Bits U Ω} {f : Promise Ω}
    (h : 0 < @degree _ _ _ F B f) [F' : Fintype Ω] : 0 < @degree _ _ _ F' B f := by
  rw [Subsingleton.elim F' F]
  exact h

lemma physical_cost (h : Good G) (small : rate G ≤ 1/100) : C.D ≤ 48*(4^G+2) := by
  have ax := aux_nonempty h
  have mx : ∀ i : Fin G, Nonempty (Main G i) := main_nonempty
  obtain ⟨z,a⟩ := physical_seed h small C.input
  exact change_promise a (congrArg (fun f => composition f (majorityList G)) (C.frame_eq z))

lemma both_physical (h : Good G) : Nonconstant (packed C.outerSeed (majorityList G)) := by
  intro b
  obtain ⟨a,hb⟩ := C.both_outer h b
  choose x hx using fun i => inner_both (J:=Main G) (I:=Aux G) i (a i)
  let flat (j : Sigma (blocksOf G)) := x j.1 j.2
  exact ⟨flat,(composition_done C.outerSeed (majorityList G) (unpack flat) a hx).trans hb⟩

lemma D_pos (h : Good G) : 0 < C.D := by
  have p := bdeg_pos (C.both_physical h)
  rw [packed_degree] at p
  exact positive_transport p

lemma W_pos (h : Good G) : 0 < C.W := by have := C.seed_cost h; omega

lemma weight_scale (h : Good G) : Enough (copies G) (∑ i, actual (majorityList G) i) C.W :=
  enough_at (sum_capacity h (fun i => (inner_cost i).2)) (C.W_pos h)

lemma physical_scale (h : Good G) : Enough (copies G) (∑ i, Fintype.card (blocksOf G i)) C.D := by
  apply enough_at _ (C.D_pos h)
  apply sum_capacity h
  intro i
  rw [Fintype.card_fin]
  exact width_le (model_pos i)

end Code

end PartialComposition.MajoritySeed
