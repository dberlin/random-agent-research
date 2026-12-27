module

public import AnchorModes
public import PurePad

@[expose] public section
noncomputable section
namespace Anchor
open Classical Matrix Finset

variable {I W F : Type*} [Field F] [Fintype W] [DecidableEq W]

abbrev Array (I W F : Type*) := Option I → Option I → Matrix W W F

def Side (z : I → Bool) (b : Bool) : Option I → Prop
  | none => True
  | some i => z i = b

def Spec : Option I → Option I → Prop
  | some i, some j => i ≠ j
  | _, _ => True

/-- Normalized anchor and a rank-at-most-width presentation on each
maximal admissible rectangle, including both private labels. -/
structure Anchored (T : Array I W F) : Prop where
  one : T none none = 1
  boxes (z : I → Bool) : ∃ (a b : W → Option I → F) (c d : W → W → F),
    ∀ x y, Side z true x → Side z false y → ∀ u v,
      T x y u v = ∑ l, a l x * b l y * c l u * d l v

structure Frame (W F : Type*) [Field F] [Fintype W] [DecidableEq W] where
  C : Matrix W W F
  D : Matrix W W F
  inv : C * D = 1

def Frame.op (B : Frame W F) (p : W → F) := B.C * diagonal p * B.D

theorem Frame.entry (B : Frame W F) (p : W → F) (u v) :
    B.op p u v = ∑ l, p l * B.C u l * B.D l v := by
  rw [op,Matrix.mul_apply]
  apply sum_congr rfl; intro l _
  rw [Matrix.mul_diagonal,mul_comm (B.C u l)]

theorem Frame.one (B : Frame W F) : B.op (fun _ => 1) = 1 := by simp [op,B.inv]

theorem Frame.mul (B : Frame W F) (p q : W → F) :
    B.op (fun l => p l * q l) = B.op p * B.op q := by
  have h := mul_eq_one_comm.mp B.inv
  rw [op,op,op,← Matrix.diagonal_mul_diagonal]
  simp only [← mul_assoc]
  rw [mul_assoc _ B.D B.C,h,mul_one]

theorem Frame.sub (B : Frame W F) (p q : W → F) :
    B.op (fun l => p l - q l) = B.op p - B.op q := by
  ext u v
  simp only [Matrix.sub_apply,entry,sub_mul,sum_sub_distrib]

def value (f : W → I → F) : Option I → W → F
  | none => fun _ => 1
  | some i => fun l => f l i

/-- Tightness at the anchor forces every scalar to be nonzero there. -/
theorem Anchored.frame {T : Array I W F} (h : Anchored T) (z : I → Bool) :
    ∃ (B : Frame W F) (f : W → I → F), ∀ x y, Side z true x → Side z false y →
      T x y = B.op (fun l => value f x l * value f y l) := by
  obtain ⟨a,b,c,d,eq⟩ := h.boxes z
  let C := Matrix.of fun u l => a l none * b l none * c l u
  let D := Matrix.of d
  have inv : C * D = 1 := by
    ext u v; rw [← h.one,eq none none trivial trivial]; rfl
  let B : Frame W F := ⟨C,D,inv⟩
  have nz (l) : a l none * b l none ≠ 0 := by
    intro zero
    have bad := congrArg (fun M : Matrix W W F => M l l) (mul_eq_one_comm.mp inv)
    simp [C,Matrix.mul_apply,zero] at bad
  let f := fun l i => if z i then a l (some i) / a l none else b l (some i) / b l none
  refine ⟨B,f,?_⟩
  intro x y hx hy
  ext u v
  rw [eq _ _ hx hy,Frame.entry]
  apply sum_congr rfl
  intro l _
  have ha := left_ne_zero_of_mul (nz l)
  have hb := right_ne_zero_of_mul (nz l)
  have ex : value f x l = a l x / a l none := by
    cases x with
    | none => simp [value,ha]
    | some i => simp [value,f,show z i = true from hx]
  have ey : value f y l = b l y / b l none := by
    cases y with
    | none => simp [value,hb]
    | some i => simp [value,f,show z i = false from hy]
  simp only [ex,ey,B,C,D,of_apply]; field_simp

/-- Functional calculus across a basis change. A prediction ignoring one
coordinate is unchanged when only the operator at that coordinate changes. -/
theorem Frame.blind (B B' : Frame W F) (f f' : W → I → F) (i : I)
    (same : ∀ j, j ≠ i → B.op (fun l => f l j) = B'.op (fun l => f' l j))
    (g : (I → F) → F) (hg : Blind i g) : B.op (g ∘ f) = B'.op (g ∘ f') := by
  let M := B.D * B'.C
  have conjugate (p q : W → F) (h : B.op p = B'.op q) : diagonal p * M = M * diagonal q := by
    have e := congrArg (fun A => B.D * A * B'.C) h
    simp only [op,← mul_assoc,mul_eq_one_comm.mp B.inv,one_mul] at e
    rw [mul_assoc _ B'.D B'.C,mul_eq_one_comm.mp B'.inv,mul_one] at e
    simpa only [M,← mul_assoc] using e
  have eq : diagonal (g ∘ f) * M = M * diagonal (g ∘ f') := by
    ext u v
    rw [diagonal_mul,mul_diagonal,mul_comm]
    by_cases h : M u v = 0
    · simp [h]
    apply congrArg (M u v * ·)
    apply hg
    intro j ne
    have e := congrArg (fun A : Matrix W W F => A u v) (conjugate _ _ (same j ne))
    simp only [diagonal_mul,mul_diagonal] at e
    exact mul_right_cancel₀ h (e.trans (mul_comm _ _))
  have e := congrArg (fun A => B.C * A * B'.D) eq
  simp only [M,← mul_assoc,B.inv,one_mul] at e
  rw [mul_assoc _ B'.C B'.D,B'.inv,mul_one] at e
  exact e

end Anchor
end
