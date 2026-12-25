module
public import ExactAnd
public import UnboundedComposition
public import RailSeed
public import RailStep
public import FixedGuard

@[expose] public section
namespace PartialComposition.Secret.Linear
open Unbounded
noncomputable section

variable {N : ℕ} {l : List ℕ}

private theorem double_slots (N t : ℕ) (l : List ℕ) :
    2 * groups N ^ (t :: l).length ≤ weight (bits N) (t :: l) := by
  rw [groups, ← pow_mul, ← pow_succ', weight_dyadic, weightBits, mul_comm (bits N)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Choosing `δ` just below the parity threshold keeps the price per old
variable at exactly `2 ^ |B|`. -/
theorem andLift_precision {A B : Type} [Fintype A] [Fintype B] (f : Promise (Cube A))
    {ε : ℝ} (lo : 0 ≤ ε) :
    udeg (ordinary A) f (ε * 2 ^ (Fintype.card B * Fintype.card A)) * Fintype.card B ≤
      udeg (ordinary (A × B)) (andLift B f) ε := by
  let L : ℝ := 2 ^ Fintype.card B
  let δ := 2 / (L + 1)
  have pos : 0 < δ := by unfold δ L; positivity
  have pay : δ * (L + 1) = 2 := div_mul_cancel₀ _ (by unfold L; positivity)
  have full := allBits_precision (B:=B) pos.le (show δ * L < 2 by linarith)
  rw [andLift_degree,pow_mul]
  have h := precision_lower f (allBits B) (by positivity) pos pay.ge lo
    (le_refl (ε * L ^ Fintype.card A))
  rwa [full] at h

private theorem charge {k w : ℕ} (hk : 3 ≤ k) {ε : ℝ} (lo : 0 ≤ ε)
    (hi : ε * 2 ^ (3 * (w*k)) < 1) :
    ε * 2 ^ (k * (2*w)) * 2 ^ (3*w) < 1 := by
  rw [mul_assoc,← pow_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) lo) hi
  have h := Nat.mul_le_mul_left w hk
  rw [show k * (2*w) = 2 * (w*k) by ring]
  omega

/-- Twice as many live variables as positions, but at least a quarter of
    the width in high-precision degree. The list itself is never pruned. -/
theorem rail_iteration (large : 16 ≤ depth N) (v : Valid N) (ne : l ≠ [])
    (fit : Fits N l) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ (A : Type) (_ : Fintype A) (f : Promise (Cube A)) (r : Rails v l f),
      Fintype.card A = 2 * groups N ^ l.length ∧ Nonconstant f ∧
      (∀ ε : ℝ, 0 ≤ ε → ε * 2 ^ (3 * groups N ^ l.length) < 1 →
        groups N ^ l.length ≤ 4 * udeg (ordinary A) f ε) ∧ ∀ i, InRows N 2 l (r.wire i) := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    cases l with
    | nil =>
      obtain ⟨f,⟨r⟩,nf,low⟩ := rail_seed large v t
      refine ⟨_,inferInstance,f,r,?_,nf,?_,?_⟩
      · simp [Group, mul_comm]
      · intro ε lo hi
        have lt : ε < 1 := lt_of_le_of_lt (le_mul_of_one_le_right lo
          (one_le_pow₀ (by norm_num))) hi
        have dv := dvd_trans (by decide : 4 ∣ 8) (group_bound large).2.2
        simpa using (Nat.mul_div_cancel' dv).symm.le.trans (Nat.mul_le_mul_left 4 (low ε lo lt))
      · intro i
        let e := flatten N t (weight (bits N) [])
        let a := (⟨r.wire i, r.bound i⟩ : Fin (weight (bits N) [] * (groups N * alphabet t)))
        obtain ⟨⟨⟨s,⟨⟩⟩,j,z⟩,h⟩ := e.surjective a
        exact ⟨s,j,z,by have hs := s.isLt; simp [weight] at hs ⊢; omega,
          congrArg Fin.val h.symm⟩
    | cons u l =>
      obtain ⟨A,inst,f,r,size,nf,low,_⟩ := ih (by simp) fit.tail.1 chain.tail
      let _ : Nonempty (Group N) := ⟨⟨0,by unfold groups; positivity⟩⟩
      obtain ⟨next,packed⟩ := r.step_slots (t:=t) (label_room large fit.tail.1 chain.tail)
        (size.le.trans (double_slots N u l))
      have nc := (andLift_exact (B:=Group N) f nf).1
      refine ⟨_,inferInstance,_,next,?_,nc,?_,?_⟩
      · rw [List.length_cons, pow_succ, Fintype.card_prod, size, Fintype.card_fin, mul_assoc]
      · intro ε lo hi
        rw [List.length_cons,pow_succ] at hi ⊢
        have amp := andLift_precision (B:=Group N) f lo
        rw [Fintype.card_fin,size] at amp
        have big : 3 ≤ groups N := le_trans (by decide : 3 ≤ 128) (group_bound large).2.1
        have old := low _ (by positivity) (charge big lo hi)
        exact (Nat.mul_le_mul_right _ old).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 amp)
      · intro i
        obtain ⟨s,j,z,hs,h⟩ := packed i
        exact ⟨s,j,z,hs.trans_le size.le,h⟩

#check andLift_precision
#print axioms andLift_precision
#check rail_iteration
#print axioms rail_iteration
end
end PartialComposition.Secret.Linear
