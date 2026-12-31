module

public import QueryTransport

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I Y B : Type} [Fintype I] [Fintype Y]
  {μ : Cube I → ℝ} {δ : ℝ} (T : Transfer I Y μ δ)

private lemma scalar (f g : Cube I → ℝ) (i : I) (y : Y) :
    mix T.kernel (fun x => if x i then g x else f x) y -
      mix T.kernel (if T.word y i then g else f) y =
      comm T.kernel T.word i (fun x => (f x-g x)/2) y := by
  unfold comm mix
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold bit
  cases T.word y i <;> cases h : x i <;> norm_num [sgn,h] <;> ring

private lemma half_cost (hμ : ∀ x, 0 ≤ μ x) (f g : Cube I → ℝ) :
    sq μ (fun x => (f x-g x)/2) ≤ (sq μ f + sq μ g)/2 := by
  rw [sq,sq,sq,← sum_add_distrib,div_eq_mul_inv (∑ x, (μ x * f x^2 + μ x * g x^2)),sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (f x+g x)]) (hμ x)

/-- The same estimate handles the two amplitude components, including
    arbitrary phases. Each address uses only its own commutator bound. -/
private lemma selected (hμ : ∀ x, 0 ≤ μ x) (hd : 0 ≤ δ) (f g : Cube I → ℂ) (i : I) :
    norm T.row (fun y => send T.kernel (fun x => if x i then g x else f x) y -
      send T.kernel (if T.word y i then g else f) y) ≤
      δ * ((norm μ f + norm μ g)/2) := by
  have one (a b : Cube I → ℝ) := (T.shift i (fun x => (a x-b x)/2)).trans
    (mul_le_mul_of_nonneg_left (half_cost hμ a b) hd)
  rw [split_norm,split_norm,split_norm]
  have eq (c : ℂ → ℝ) (sub : ∀ x y, c (x-y) = c x - c y)
      (linear : ∀ f y, c (send T.kernel f y) = mix T.kernel (fun x => c (f x)) y) (y : Y) :
      c (send T.kernel (fun x => if x i then g x else f x) y -
        send T.kernel (if T.word y i then g else f) y) =
        comm T.kernel T.word i (fun x => (c (f x)-c (g x))/2) y := by
    rw [sub,linear,linear,← scalar T (fun x => c (f x)) (fun x => c (g x))]
    cases T.word y i <;> simp [apply_ite c]
  simp only [eq Complex.re (fun _ _ => rfl) (send_re _),eq Complex.im (fun _ _ => rfl) (send_im _)]
  linarith only [one (fun x => (f x).re) (fun x => (g x).re),
    one (fun x => (f x).im) (fun x => (g x).im)]

def flip (j : Basis I B) : Basis I B := (j.1,!j.2.1,j.2.2)

omit [Fintype I] in
lemma twice : Function.Involutive (flip (I:=I) (B:=B)) := by
  rintro ⟨a,b,z⟩
  simp [flip]

def shadow (ψ : State I B) (y : Y) (j : Basis I B) := send T.kernel (fun x => ψ x j) y

def jump (ψ : State I B) (y : Y) (j : Basis I B) :=
  shadow T (fun x a => ψ x (oracle x a)) y j - shadow T ψ y (oracle (T.word y) j)

lemma one_address (hμ : ∀ x, 0 ≤ μ x) (hd : 0 ≤ δ) (ψ : State I B) (j : Basis I B) :
    norm T.row (fun y => jump T ψ y j) ≤
      δ * ((norm μ (fun x => ψ x j) + norm μ (fun x => ψ x (flip j)))/2) := by
  rcases j with ⟨_|i,b,z⟩
  · have nn (a : Basis I B) : 0 ≤ norm μ (fun x => ψ x a) :=
      sum_nonneg fun x _ => mul_nonneg (hμ x) (Complex.normSq_nonneg _)
    have z0 (y) : jump T ψ y (none,b,z) = 0 := sub_self _
    simp only [norm,z0,map_zero,mul_zero,sum_const_zero]
    exact mul_nonneg hd (div_nonneg (add_nonneg (nn _) (nn _)) (by norm_num))
  · have atBit (x : Cube I) : ψ x (oracle x (some i,b,z)) =
        if x i then ψ x (some i,!b,z) else ψ x (some i,b,z) := by
      cases h : x i <;> simp [oracle,h]
    have atRow (y : Y) : (fun x => ψ x (oracle (T.word y) (some i,b,z))) =
        if T.word y i then (fun x => ψ x (some i,!b,z)) else (fun x => ψ x (some i,b,z)) := by
      cases h : T.word y i <;> simp [oracle,h]
    simp only [jump,shadow,atBit,atRow]
    exact selected T hμ hd (fun x => ψ x (some i,b,z)) (fun x => ψ x (some i,!b,z)) i

end PartialComposition.Quantum.Comparison
