module
public import ParityDistance

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ}

private theorem empty_field (N t : ℕ) (l : List ℕ) :
    finish t l (first N) 0 0 false = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [finish_bit, first]

private theorem factor_field (j : Group N) (f : Mask (labels N)) (s a : ℕ) (b : Bool) :
    f.val (finish t l j s a b) = f.val (finish t l j 0 0 false) *
      (slot (N:=N) t l f s * f.val (finish t l (first N) 0 a false) *
        (if b then half (N:=N) t l f else 1)) := by
  have bit : (if b then half (N:=N) t l f else 1) = f.val (finish t l (first N) 0 0 b) := by
    cases b
    · rw [empty_field, f.zero]; rfl
    · rfl
  rw [bit, slot, ← f.add, ← f.add, ← f.add]
  apply congrArg f.val
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, finish_bit]
  split_ifs <;> simp [first]

/-- Passing from draws to arbitrary field values is exact: the label and rank
    together enumerate every pattern, and `finish` truncates the other fields. -/
private theorem draws_iff (v : Valid N) (g : Mask (labels N)) (f : Group N → Mask (labels N))
    (c : ℝ) : (∀ x d, row v t l f x d = c * g.val x) ↔
      ∀ (s : ℕ) (a : Group N → ℕ) (b : Group N → Bool),
        (∏ j, (f j).val (finish t l j s (a j) (b j))) = c * g.val (reader N b).val := by
  constructor
  · intro h s a b
    let : NeZero (weight (bits N) l) := ⟨by rw [weight_dyadic]; positivity⟩
    let : NeZero (Fintype.card (Letter t) / 2) := ⟨by
      rw [Fintype.card_fin]
      exact (Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)).ne'⟩
    obtain ⟨r,hr⟩ := (selectPattern (reader N) (Fin.ofNat _ (reader N b).val)
      (v.count _) v.le).surjective ⟨b,(Fin.ofNat_val_eq_self _).symm⟩
    let d : Draw N t l := (Fin.ofNat _ s, r, fun i => Fin.ofNat _ (a i))
    refine Eq.trans ?_ (h (reader N b).val d)
    refine prod_congr rfl fun j _ => ?_
    simp only [out, assemble, d, halfBit, Fin.ofNat_val_eq_self, hr, finish]
  · intro h x d
    let p := selectPattern (reader N) (Fin.ofNat _ x) (v.count _) v.le d.2.1
    have ans := h d.1.val (fun j => (d.2.2 j).val) p.val
    rw [p.property, Fin.val_ofNat, g.trunc] at ans
    simpa only [row, out, assemble, halfBit, Fin.ofNat_val_eq_self, p] using ans

/-- Compatibility is precisely transmission of the parent mask up to one
    fixed sign, with no dependence on any part of the draw. -/
theorem compatible_iff (v : Valid N) (g : Mask (labels N)) (f : Group N → Mask (labels N)) :
    compatible N t l g f ↔ ∃ s : ℝ, s*s = 1 ∧ ∀ x a, row v t l f x a = s * g.val x := by
  let c := ∏ j, (f j).val (finish t l j 0 0 false)
  have sq : c*c = 1 := by
    unfold c
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => (f j).sq _
  have factor (s : ℕ) (a : Group N → ℕ) (b : Group N → Bool) :
      (∏ j, (f j).val (finish t l j s (a j) (b j))) =
        c * ((∏ j, slot (N:=N) t l (f j) s) *
          (∏ j, (f j).val (finish t l (first N) 0 (a j) false)) *
          (∏ j, if b j then half (N:=N) t l (f j) else 1)) := by
    unfold c
    simp only [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => factor_field j (f j) s (a j) (b j)
  have slot0 (j : Group N) : slot (N:=N) t l (f j) 0 = 1 := by
    rw [slot, empty_field, Mask.zero]
  constructor
  · rintro ⟨low,bits,slots⟩
    refine ⟨c, sq, (draws_iff v g f c).mpr ?_⟩
    intro s a b
    rw [factor, slots, column_product]
    simp only [show ∀ j a, (f j).val (finish t l (first N) 0 a false) = 1 from low,
      bits, prod_const_one, one_mul]
  · rintro ⟨u,_,h⟩
    have ans := (draws_iff v g f u).mp h
    simp only [factor, column_product] at ans
    have base : c = u := by
      simpa only [slot0, empty_field, Mask.zero, Bool.false_eq_true, ite_false,
        prod_const_one, one_mul, mul_one, c] using ans 0 (fun _ => 0) (fun _ => false)
    subst u
    have nz : c ≠ 0 := fun e => by rw [e, zero_mul] at sq; exact zero_ne_one sq
    refine ⟨?_,?_,?_⟩
    · intro j a
      have single (i : Group N) : (f i).val (finish t l (first N) 0 (if i = j then a else 0) false) =
          if i = j then (f i).val (finish t l (first N) 0 a false) else 1 := by
        split <;> simp [empty_field, Mask.zero]
      simpa only [slot0, single, prod_ite_eq', mem_univ, ite_true, Bool.false_eq_true,
        ite_false, prod_const_one, one_mul, mul_one] using
        mul_left_cancel₀ nz (ans 0 (fun i => if i = j then a else 0) (fun _ => false))
    · intro j
      simpa only [slot0, empty_field, Mask.zero, decide_eq_true_eq, prod_ite_eq', mem_univ,
        ite_true, prod_const_one, one_mul] using
        mul_left_cancel₀ nz (ans 0 (fun _ => 0) (fun i => decide (i = j)))
    · intro s
      simpa only [empty_field, Mask.zero, Bool.false_eq_true, ite_false, prod_const_one, mul_one]
        using mul_left_cancel₀ nz (ans s (fun _ => 0) (fun _ => false))

#check compatible_iff
#print axioms compatible_iff
end
end PartialComposition.Secret.Linear.ParityPrice
