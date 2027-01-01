module

public import PromiseMajorityVote
public import PromiseAnnulusGuard
public import PromiseTotalTransfer

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus ParityReset Unbounded Unbounded.PromiseCode
variable {G : ℕ} {J : Fin G → Type} {I : Type}

def half (v : ℕ) := max 1 (v/2)

def width (v : ℕ) := 2*half v-1

lemma width_pos (v : ℕ) : 0 < width v := by unfold width half; omega
lemma width_le {v : ℕ} (vp : 0 < v) : width v ≤ v := by unfold width half; omega

lemma width_pow (i : ℕ) : width (2^(i+1)) = 2^(i+1)-1 := by
  have p : 0 < (2:ℕ)^i := by positivity
  unfold width half
  rw [pow_succ]
  omega

def model (J : Fin G → Type) (I : Type) : Wire J I → ℕ := PromiseGuard.cost dyadic

lemma model_pos (a : Wire J I) : 0 < model J I a := by
  cases a with
  | inl p => exact dyadic_pos p.1
  | inr _ => exact Nat.zero_lt_one

abbrev part (J : Fin G → Type) (I : Type) (a : Wire J I) := Fin (width (model J I a))

def inner (J : Fin G → Type) (I : Type) (a : Wire J I) : Promise (Cube (part J I a)) :=
  vote (width (model J I a))

lemma inner_defined : Defined (inner J I) := fun _ _ => ⟨_,rfl⟩

lemma inner_both (a : Wire J I) : Nonconstant (inner J I a) := vote_both (width_pos _)

lemma inner_cost (a : Wire J I) :
    model J I a ≤ 36*actual (inner J I) a ∧ actual (inner J I) a ≤ model J I a := by
  let v := model J I a
  have h : half v ≤ 12*bdeg (vote (width v)) := vote_lower (by unfold half; omega)
  have q : v ≤ 3*half v := by unfold half; omega
  refine ⟨?_,(vote_upper (width v)).trans (width_le (model_pos a))⟩
  change v ≤ 36*bdeg (vote (width v))
  omega

lemma inner_identity (a : Wire J I) (one : model J I a = 1) : actual (inner J I) a = 1 := by
  have h : 0 < actual (inner J I) a := bdeg_pos (inner_both a)
  exact le_antisymm ((inner_cost a).2.trans_eq one) h

lemma inner_mean (a : Wire J I) (x : Cube (part J I a)) (b : Bool) (h : inner J I a x = some b) :
    1/(model J I a:ℝ) ≤ sgn b*average x := by
  apply le_trans _ (vote_mean (m:=half (model J I a)) (by unfold half; omega) x b h)
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (width_pos _))
    (Nat.cast_le.mpr (width_le (model_pos a)))

lemma aux_mean (j : I) (x : Cube (part J I (.inr j))) (b : Bool)
    (h : inner J I (.inr j) x = some b) : average x = sgn b := by
  have a := inner_mean _ x b h
  change 1/((1:ℕ):ℝ) ≤ _ at a
  let _ : Nonempty (part J I (.inr j)) := ⟨⟨0,width_pos _⟩⟩
  have u : |average x| ≤ 1 := average_unit x
  obtain ⟨l,r⟩ := abs_le.mp u
  cases b <;> norm_num [sgn] at a ⊢ <;> linarith

private lemma main_mean (i : Fin G) (j : J i) (x : Cube (part J I (.inl ⟨i,j⟩))) (b : Bool)
    (hx : inner J I (.inl ⟨i,j⟩) x = some b) : 1/(dyadic i:ℝ) ≤ sgn b * average x :=
  inner_mean (J:=J) (I:=I) (.inl ⟨i,j⟩) x b hx

variable [Fintype I] [∀ i, Fintype (J i)] [Nonempty I] [∀ i, Nonempty (J i)]

-- Finite blocks can be enumerated using either classical or concrete equality.
-- Transport the bound rather than reducing those two enumerations.
private lemma degree_transport {U Ω : Type} [Fintype U] {F : Fintype Ω}
    {B : Bits U Ω} {f : Promise Ω} {n : ℕ} (h : @degree _ _ _ F B f ≤ n)
    [F' : Fintype Ω] : @degree _ _ _ F' B f ≤ n := by
  rw [Subsingleton.elim F' F]
  exact h
lemma physical_seed {A : Type} [Fintype A] (h : Good G) (small : rate G ≤ 1/100)
    (C : Input J I A (threshold G (4^G))) :
    ∃ z : lowerSeries G, degree (blocks (part J I)) (composition (C.frame z).only (inner J I)) ≤
      48*(4^G+2) := by
  let _ : ∀ a, Nonempty (part J I a) := fun a => ⟨⟨0,width_pos _⟩⟩
  obtain ⟨z,hz⟩ := majority_guard h small C (K:=part J I) (inner J I)
    (main_mean (J:=J) (I:=I)) (aux_mean (J:=J) (I:=I))
  exact ⟨z,degree_transport hz⟩

end PartialComposition.MajoritySeed
