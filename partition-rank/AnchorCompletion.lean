module

public import AnchorPrice

@[expose] public section
noncomputable section
namespace Anchor
open Classical Matrix Finset Real

variable {I W F : Type*} [Field F] [Fintype W] [DecidableEq W]

def predict (z : I → Bool) (b : Bool) (f : W → I → F) (g : I → (I → F) → F) :
    Option I → W → F
  | none => fun _ => 0
  | some i => fun l => if z i = b then 0 else g i (f l)

def rest (z : I → Bool) (b : Bool) (f : W → I → F) (x : Option I) (l : W) : F :=
  if Side z b x then 0 else value f x l

def other (z : I → Bool) : I → Bool := fun i => !(z i)

def mains (z : I → Bool) (B : (I → Bool) → Frame W F) (f : (I → Bool) → W → I → F)
    (g : I → (I → F) → F) : Array I W F :=
  (fun x y => (B z).op (fun l => keep z true (f z) x l *
      (keep z false (f z) y l + predict z false (f z) g y l))) +
  (fun x y => (B z).op (fun l => predict z true (f z) g x l * keep z false (f z) y l)) +
  (fun x y => (B (other z)).op (fun l => rest z true (f (other z)) x l * rest z false (f (other z)) y l))

theorem mains_price (z : I → Bool) (B : (I → Bool) → Frame W F) (f : (I → Bool) → W → I → F)
    (g : I → (I → F) → F) : Price (mains z B f g) (3 * Fintype.card W) := by
  rw [show 3 * Fintype.card W = Fintype.card W + Fintype.card W + Fintype.card W by omega]
  exact (((B z).full (keep z true (f z)) (fun y l => keep z false (f z) y l +
    predict z false (f z) g y l)).add ((B z).full (predict z true (f z) g) (keep z false (f z)))).add
    ((B (other z)).full (rest z true (f (other z))) (rest z false (f (other z))))

@[simp] theorem Frame.zero (B : Frame W F) : B.op (fun _ => 0) = 0 := by simp [op]

variable (T : Array I W F) (B : (I → Bool) → Frame W F) (f : (I → Bool) → W → I → F)
    (diag : ∀ z x y, Side z true x → Side z false y →
      T x y = (B z).op (fun l => value (f z) x l * value (f z) y l))
include diag in
theorem switch (z : I → Bool) (i : I) (g : (I → F) → F) (hg : Blind i g) :
    (B z).op (g ∘ f z) = (B (flip i z)).op (g ∘ f (flip i z)) := by
  apply Frame.blind _ _ _ _ i _ g hg
  intro j hj
  cases h : z j
  · have a := diag z none (some j) trivial h
    have b := diag (flip i z) none (some j) trivial (by simp [Side,flip,hj,h])
    simpa only [value,one_mul] using a.symm.trans b
  · have a := diag z (some j) none h trivial
    have b := diag (flip i z) (some j) none (by simp [Side,flip,hj,h]) trivial
    simpa only [value,mul_one] using a.symm.trans b

variable [Fintype I]

def extras (z : I → Bool) (B : (I → Bool) → Frame W F) (f : (I → Bool) → W → I → F)
    (g : I → (I → F) → F) : Array I W F :=
  ∑ i, correction z (B (flip i z)) (f (flip i z)) i (g i)

theorem extras_at (z : I → Bool) (g : I → (I → F) → F) (x y : Option I) :
    extras z B f g x y = ∑ i, correction z (B (flip i z)) (f (flip i z)) i (g i) x y := by
  simp only [extras,Finset.sum_apply]

def letter : Option I → (I → F) → F
  | none => fun _ => 1
  | some i => fun a => a i

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem letter_val (x : Option I) (p : W → I → F) (l : W) : letter x (p l) = value p x l := by
  cases x <;> rfl

omit [Fintype I] in
theorem letter_same (x : Option I) (i : I) (ne : x ≠ some i) (a b : I → F)
    (h : ∀ j, j ≠ i → a j = b j) : letter x a = letter x b := by
  cases x with
  | none => rfl
  | some j => exact h j (by simpa using ne)

include diag in
theorem exact_completion (z : I → Bool) (g : I → (I → F) → F) (hg : ∀ i, Blind i (g i))
    (x y : Option I) (ok : Spec x y) : (mains z B f g + extras z B f g) x y = T x y := by
  rw [Pi.add_apply,Pi.add_apply,extras_at]
  have pred (b) (x) (h : Side z b x) : predict z b (f z) g x = fun _ => 0 := by
    cases x with
    | none => rfl
    | some j => simp [predict,show z j = b from h]
  have cross (j) (b) (x) (h : Side z b x) (ne : x ≠ some j) : Side (flip j z) b x := by
    cases x with
    | none => trivial
    | some i => simp [Side,flip,show i ≠ j by simpa using ne,show z i = b from h]
  have off (i) (hx : Side z true x) (hy : Side z false y) :
      correction z (B (flip i z)) (f (flip i z)) i (g i) x y = 0 := by
    cases h : z i
    · have e : x ≠ some i := by rintro rfl; simp [Side,h] at hx
      simp [correction,h,single,e]
    · have e : y ≠ some i := by rintro rfl; simp [Side,h] at hy
      simp [correction,h,single,e]
  by_cases hx : Side z true x <;> by_cases hy : Side z false y
  · rw [sum_eq_zero (fun i _ => off i hx hy),diag z x y hx hy]
    simp [mains,pred _ _ hx,pred _ _ hy,keep,rest,hx,hy]
  · cases y with
    | none => exact (hy trivial).elim
    | some j =>
      have hj : z j = true := by simpa [Side] using hy
      have ne : x ≠ some j := by rintro rfl; exact ok rfl
      have sx := cross j true x hx ne
      have sy : Side (flip j z) false (some j) := by simp [Side,flip,hj]
      rw [sum_eq_single j,diag _ _ _ sx sy]
      · have sh := switch T B f diag z j (fun a => letter x a * g j a)
          (fun a b h => congrArg₂ (· * ·) (letter_same x j ne a b h) (hg j a b h))
        simp only [Function.comp_def,letter_val] at sh
        simp only [mains,Pi.add_apply,keep,rest,hx,hy,predict,hj,
          correction,single,↓reduceIte,Bool.true_eq_false,zero_add,zero_mul,mul_zero,
          Frame.zero,add_zero,delta,mul_sub,Frame.sub]
        rw [sh,← add_sub_assoc,add_sub_cancel_left]
        rfl
      · intro i _ hij
        simp [correction,keep,hy,single,Ne.symm hij,ite_self]
      · simp
  · cases x with
    | none => exact (hx trivial).elim
    | some i =>
      have hi : z i = false := by simpa [Side] using hx
      have ne : y ≠ some i := by rintro rfl; exact ok rfl
      have sy := cross i false y hy ne
      have sx : Side (flip i z) true (some i) := by simp [Side,flip,hi]
      rw [sum_eq_single i,diag _ _ _ sx sy]
      · have sh := switch T B f diag z i (fun a => g i a * letter y a)
          (fun a b h => congrArg₂ (· * ·) (hg i a b h) (letter_same y i ne a b h))
        simp only [Function.comp_def,letter_val] at sh
        simp only [mains,Pi.add_apply,keep,rest,hx,hy,predict,hi,
          correction,single,↓reduceIte,Bool.false_eq_true,zero_add,zero_mul,mul_zero,
          Frame.zero,add_zero,delta,sub_mul,Frame.sub]
        rw [sh,← add_sub_assoc,add_sub_cancel_left]
        rfl
      · intro j _ hji
        simp [correction,keep,hx,single,Ne.symm hji,ite_self]
      · simp
  · have sx : Side (other z) true x := by cases x <;> simp [Side,other] at hx ⊢; exact hx
    have sy : Side (other z) false y := by cases y <;> simp [Side,other] at hy ⊢; exact hy
    rw [diag _ _ _ sx sy,sum_eq_zero (fun i _ => by simp [correction,keep,hx,hy])]
    simp [mains,keep,rest,hx,hy]

/-- Entropy upper bound for one anchored pair. This constructs the pure
words, including their values on the previously unspecified diagonal. -/
theorem upper {T : Array I W F} (h : Anchored T) :
    ∃ (U : Array I W F) (n : ℕ), Price U n ∧ (∀ x y, Spec x y → U x y = T x y) ∧
      2 * log 2 * n ≤ 2 * log 2 * (3 * Fintype.card W) + (Fintype.card W:ℝ) * log (Fintype.card W) := by
  choose B f diag using h.frame
  obtain ⟨z,g,hg,bound⟩ := orientation f
  have he := Price.sum _ _ (fun i => correction_price z (B (flip i z)) (f (flip i z)) i (g i))
  refine ⟨_,_,(mains_price z B f g).add he,exact_completion T B f diag z g hg,?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add]
  exact add_le_add le_rfl bound

end Anchor
end
