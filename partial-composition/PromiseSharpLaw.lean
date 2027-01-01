module

public import PromiseSuffixRepeat
public import PromiseMajorityCounting

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix ProductLaw Unbounded.PromiseCode MajoritySeed
open scoped Classical
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]

/-- Push the uniform message measure itself to the real sign wires, then
multiply by the outer label. Different outputs are never mixed. -/
def push (c : X → Cube I) (z : Cube I) :=
  (∑ x, if c x = z then (1:ℝ) else 0) / Fintype.card X

def dual (c : X → Cube I) (b : X → Bool) (z : Cube I) := push c z * label (outer c b) z

omit [Nonempty X] in
lemma push_nn (c : X → Cube I) (z : Cube I) : 0 ≤ push c z := by
  unfold push; exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

omit [Nonempty X] in
lemma push_eval (c : X → Cube I) (f : Cube I → ℝ) :
    (∑ z, push c z*f z) = (∑ x, f (c x))/Fintype.card X := by
  simp only [push,div_mul_eq_mul_div,← sum_div,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Nonempty X] in
lemma push_hit {c : X → Cube I} {z : Cube I} (nz : push c z ≠ 0) : ∃ x, c x = z := by
  by_contra! no
  exact nz (by simp [push,no])

lemma aligned {c : X → Cube I} (inj : Function.Injective c) (b : X → Bool) :
    Aligned (outer c b) (dual c b) := by
  have abs (z : Cube I) : |dual c b z| = push c z := by
    by_cases zero : push c z = 0
    · simp [dual,zero]
    obtain ⟨x,rfl⟩ := push_hit zero
    rw [dual,label,on_word inj b x,Option.elim_some,abs_mul,abs_sgn,mul_one,abs_of_nonneg (push_nn ..)]
  constructor
  · simp only [abs]
    simpa [Fintype.card_ne_zero] using push_eval c (fun _ => 1)
  · intro z hz
    have nz : push c z ≠ 0 := fun e => hz (by simp [dual,e])
    obtain ⟨x,rfl⟩ := push_hit nz
    exact ⟨_,on_word inj b x⟩
  intro z a ha
  rw [abs,dual,label,ha,Option.elim_some,mul_assoc,← sq,sgn_sq,mul_one]

omit [Nonempty X] in
lemma dual_eval {c : X → Cube I} (inj : Function.Injective c) (b : X → Bool) (S : Finset I) :
    (∑ z, dual c b z * walsh S z) = (∑ x, sgn (b x) * walsh S (c x))/Fintype.card X := by
  simp only [dual,mul_assoc]
  rw [push_eval c (fun z => label (outer c b) z * walsh S z)]
  simp only [label,on_word inj,Option.elim_some]

end PartialComposition.Sharp
