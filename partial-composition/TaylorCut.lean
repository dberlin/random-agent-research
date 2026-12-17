module
public import DiskBounds
@[expose] public section
namespace PartialComposition
open Disk Polynomial Finset
open scoped Classical
noncomputable section
abbrev Field (Ω I : Type) := Ω → (I → ℂ) → ℂ

/-- Degree `d` in complex slots and degree `c` of the real coefficient
functions on the ambient input. Slots may repeat. -/
inductive Form {Ω I J : Type} (x : J → Ω → ℝ) : ℕ → ℕ → Field Ω I → Prop where
  | scalar {c p} : Deg x c p → Form x 0 c (fun z _ => (p z:ℂ))
  | add {d c p q} : Form x d c p → Form x d c q → Form x d c (fun z w => p z w + q z w)
  | slot {d c p} (i : I) : Form x d c p → Form x (d+1) c (fun z w => p z w*w i)
  | mono {d c a b p} : Form x d c p → d≤a → c≤b → Form x a b p

variable {Ω I J : Type} {x : J → Ω → ℝ} {F G : Field Ω I} {d c k m : ℕ}
namespace Form

theorem zero : Form x d c (fun _ _ => 0 : Field Ω I) := by
  simpa only [Complex.ofReal_zero] using
    (Form.scalar (I:=I) (Deg.constant (x:=x) (d:=c) 0)).mono (Nat.zero_le d) le_rfl

theorem mul {a b : ℕ} (f : Form x d c F) (g : Form x a b G) :
    Form x (d+a) (c+b) (fun z w => F z w*G z w) := by
  induction g with
  | @scalar e p t =>
    rw [add_zero]
    induction f with
    | scalar h => simpa only [Complex.ofReal_mul] using Form.scalar (h.mul t)
    | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
    | slot i _ ih => convert ih.slot i using 1; funext z w; ring
    | mono _ h g ih => exact ih.mono h (Nat.add_le_add_right g _)
  | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | slot i _ ih => rw [← Nat.add_assoc]; simp only [← mul_assoc]; exact ih.slot i
  | mono _ h g ih => exact ih.mono (Nat.add_le_add_left h _) (Nat.add_le_add_left g _)

theorem sum {K : Type} (s : Finset K) (P : K → Field Ω I) (h : ∀ i ∈ s,Form x d c (P i)) :
    Form x d c (fun z w => ∑ i ∈ s,P i z w) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s g ih =>
    simp only [sum_insert g]; exact (h _ (mem_insert_self ..)).add (ih fun j l => h _ (mem_insert_of_mem l))

theorem apply_real (f : Form x d c F) (y : I → Ω → ℝ) (h : ∀ i,Deg x m (y i)) :
    ∃ p,Deg x (c+d*m) p ∧ ∀ z,F z (fun i => y i z)=(p z:ℂ) := by
  induction f with
  | scalar t => exact ⟨_,t.mono (Nat.le_add_right ..),fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨p,t,e⟩ := ih; obtain ⟨q,u,g⟩ := jh
    exact ⟨_,t.add u,fun z => by dsimp only; rw [e,g,Complex.ofReal_add]⟩
  | slot i _ ih =>
    obtain ⟨p,t,e⟩ := ih; rw [Nat.succ_mul,← Nat.add_assoc]
    exact ⟨_,t.mul (h i),fun z => by dsimp only; rw [e,Complex.ofReal_mul]⟩
  | mono _ a b ih =>
    obtain ⟨p,t,e⟩ := ih; exact ⟨_,t.mono (Nat.add_le_add b (Nat.mul_le_mul_right _ a)),e⟩

theorem along (f : Form x d c F) (z : Ω) (P : I → ℂ[X]) :
    Poly (fun t => F z (fun i => (P i).eval t)) := by
  induction f with
  | scalar t => exact ⟨C _,fun _ => (eval_C).symm⟩
  | add _ _ ih jh =>
    obtain ⟨p,t⟩ := ih; obtain ⟨q,u⟩ := jh; exact ⟨p+q,fun z => by rw [eval_add,← t,← u]⟩
  | slot i _ ih =>
    obtain ⟨p,t⟩ := ih; exact ⟨p*P i,fun z => by rw [eval_mul,← t]⟩
  | mono _ _ _ ih => exact ih

def line (F : Field Ω I) (y : I → Ω → ℝ) (z : Ω) (w : I → ℂ) (t : ℂ) :=
  F z (fun i => w i+(y i z:ℂ)*t)

theorem line_poly (f : Form x d c F) (y : I → Ω → ℝ) (z : Ω) (w : I → ℂ) :
    Poly (line F y z w) := by
  convert f.along z (fun i => C (w i)+C (y i z:ℂ)*X) using 1
  funext t; unfold line; congr 1; funext i; rw [eval_add,eval_mul,eval_C,eval_C,eval_X]

def part (F : Field Ω I) (y : I → Ω → ℝ) (k : ℕ) : Field Ω I :=
  fun z w => (series (line F y z w)).coeff k

theorem components (f : Form x d c F) (y : I → Ω → ℝ) (h : ∀ i,Deg x m (y i)) (k : ℕ) :
    Form x d (c+k*m) (part F y k) := by
  induction f generalizing k with
  | @scalar c p t =>
    have q (z : Ω) (w : I → ℂ) : series (line (fun z _ => (p z:ℂ)) y z w) = C (p z:ℂ) :=
      series_of fun _ => (eval_C).symm
    cases k with
    | zero => unfold part; simp only [q,coeff_C_zero,zero_mul,add_zero]; exact scalar t
    | succ k => unfold part; simp only [q,coeff_C,Nat.succ_ne_zero,ite_false]; exact zero
  | @add d c F G f g ih jh =>
    have q : part (fun z w => F z w+G z w) y k = fun z w => part F y k z w+part G y k z w := by
      funext z w; unfold part
      rw [← coeff_add,← series_add (f.line_poly ..) (g.line_poly ..)]; rfl
    rw [q]; exact (ih k).add (jh k)
  | @slot d c F i f ih =>
    have q (z : Ω) (w : I → ℂ) : series (line (fun z w => F z w*w i) y z w) =
        series (line F y z w)*C (w i)+series (line F y z w)*C (y i z:ℂ)*X := by
      apply series_of; intro t
      rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,eval_C,eval_C,(f.line_poly ..).eval]
      unfold line; ring
    cases k with
    | zero =>
      have a := (ih 0).slot i; unfold part at *; simp only [q,coeff_add,coeff_mul_C,coeff_mul_X_zero,add_zero]; exact a
    | succ k =>
      have a := (ih (k+1)).slot i
      have b := ((ih k).mul (Form.scalar (h i))).mono (show d+0≤d+1 by omega)
        (show c+k*m+m≤c+(k+1)*m by rw [Nat.succ_mul,Nat.add_assoc])
      unfold part at *; simp only [q,coeff_add,coeff_mul_C,coeff_mul_X]; exact a.add b
  | mono _ a b ih => exact (ih k).mono a (Nat.add_le_add_right b _)

def cut (F : Field Ω I) (y : I → Ω → ℝ) (k : ℕ) : Field Ω I :=
  fun z w => partialSum (k+1) (series (line F y z w))

theorem truncate (f : Form x d c F) (y : I → Ω → ℝ) (h : ∀ i,Deg x m (y i)) (k : ℕ) :
    Form x d (c+k*m) (cut F y k) :=
  Form.sum (range (k+1)) (part F y) fun j q =>
    (f.components y h j).mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp q))) _)
end Form
#print axioms Form.truncate
#print axioms Form.apply_real
end
end PartialComposition
