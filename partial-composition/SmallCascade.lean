module

public import SmallDisk

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Smooth Form Disk
open scoped Classical
variable {I J Ω : Type} {x : J → Ω → ℝ} {A : ℕ → I → Ω → ℝ} {F : Field Ω I}
  {g b : Ω → ℝ} {d c j l : ℕ}

def eval (F : Field Ω I) (A : ℕ → I → Ω → ℝ) (j : ℕ) (z : Ω) := F z (fun i => A j i z)

lemma payment (f : Form x d c F) (hg : ∀ z, 1 ≤ g z) (h : Rapid A g) (hb : ∀ z, 0 ≤ b z)
    (q : near F A d (j+1) b) (m : ℕ) (z : Ω) :
    ‖eval F A (j+1) z - ∑ a ∈ range (limit d j m + 1), eval (part F (step A j) a) A j z‖ *
      g z ^ m ≤ b z * u j / 256 := by
  let w := fun t => (A j t z:ℂ)
  have e := f.line_poly (step A j) z w
  have bound (s : ℂ) (hs : ‖s‖ ≤ reach j (g z)) :
      ‖(series (line F (step A j) z w)).eval s‖ ≤ b z*2^(k d j+1) := by
    rw [e.eval]
    apply q j (by omega)
    intro i
    dsimp only [w]
    rw [add_sub_cancel_left]
    exact move h _ _ _ hs
  have tail := Disk.tail (limit d j m + 1) (reach_le j (hg z)) bound
  have id : line F (step A j) z w 1 = eval F A (j+1) z := by
    rw [line,eval]
    congr 1
    funext i
    simp [w,step]
  rw [e.eval,id] at tail
  exact (mul_le_mul_of_nonneg_right tail (pow_nonneg (zero_le_one.trans (hg z)) m)).trans
    (tail_price d j m (hb z) (hg z))

lemma combine (f : Form x d c F) (hg : ∀ z, 1 ≤ g z) (h : Rapid A g) (hb : ∀ z, 0 ≤ b z)
    (q : near F A d (j+1) b) (m : ℕ) (p : ℕ → Ω → ℝ) (z : Ω)
    (localErr : ∀ a ∈ range (limit d j m + 1), ‖eval (part F (step A j) a) A j z - (p a z:ℂ)‖ *
      g z ^ rest j m a ≤ child b g j a z * allowance j) :
    ‖eval F A (j+1) z - ((∑ a ∈ range (limit d j m + 1), p a z : ℝ):ℂ)‖ * g z ^ m ≤
      b z * allowance (j+1) := by
  let s := range (limit d j m + 1)
  let u := fun a => eval (part F (step A j) a) A j z
  have nonneg : 0 ≤ g z ^ m := pow_nonneg (zero_le_one.trans (hg z)) _
  rw [Complex.ofReal_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (∑ a ∈ s, u a) _) nonneg).trans ?_
  rw [add_mul]
  refine (add_le_add (payment f hg h hb q m z) ?_).trans (error_step j (b z) (hb z))
  rw [← sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le ..) nonneg).trans
    (accumulate (hg z) (hb z) (fun _ => norm_nonneg _) localErr)

/-- The tail-degree allowance is shared by all descents in one branch
    of the Taylor expansion, not spent anew at each finer scale. -/
theorem cascade (D : ∀ j i, Deg x (l*4^j) (A j i)) (hg : ∀ z, 1 ≤ g z) (h : Rapid A g)
    (f : Form x d c F) (hb : ∀ z, 0 ≤ b z) (q : near F A d j b) (m : ℕ) :
    ∃ n p, Deg x n p ∧ n + 8*l*(d/4^j) ≤ c + d*l + l*m + 8*l*d ∧
      ∀ z, ‖eval F A j z - (p z:ℂ)‖ * g z ^ m ≤ b z * allowance j := by
  induction j generalizing F c b m with
  | zero =>
    obtain ⟨p,hp,he⟩ := f.apply_real (m:=l) (A 0) (fun t => by simpa using D 0 t)
    refine ⟨_,p,hp,?_,fun z => ?_⟩
    · rw [pow_zero,Nat.div_one]; omega
    · simp [eval,he,allowance,u]
  | succ j ih =>
    have delta (t : I) : Deg x (l*4^(j+1)) (step A j t) :=
      (D _ _).sub ((D j t).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
    choose n p poly bound err using fun a => ih (f.components _ delta a)
      (child_nonneg hb hg j a) (propagate f hg h q a) (rest j m a)
    let B := c + d*l + l*m + 8*l*d
    let reserve := 8*l*(d/4^(j+1))
    have room : reserve ≤ B := by
      have t := Nat.mul_le_mul_left (8*l) (Nat.div_le_self d (4^(j+1)))
      unfold reserve B
      omega
    refine ⟨B-reserve,fun z => ∑ a ∈ range (limit d j m + 1), p a z,
      Deg.sum _ p (fun a ha => (poly a).mono ?_),by change B-reserve+reserve ≤ B; omega,
      fun z => combine f hg h hb q m p z (fun a _ => err a z)⟩
    have cost := price d j m a l (Nat.le_of_lt_succ (mem_range.mp ha))
    have size := bound a
    unfold B reserve
    omega

end PartialComposition.SmallError
