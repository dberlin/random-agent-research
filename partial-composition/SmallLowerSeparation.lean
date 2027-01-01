module
public import SmallLowerFaces

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset
open scoped Classical
namespace Face
open Function

variable {I : Type} {p q : Cube I → ℝ} {d : ℕ}

theorem kills (l : List I) (len : l.length = d+1) (h : Deg (ordinary I).coord d p) :
    ∀ x, mixed l p x = 0 := by
  induction d generalizing p l with
  | zero =>
    obtain ⟨c,hc⟩ := Deg.zero_const h
    cases l with
    | nil => simp at len
    | cons i l =>
      have e : l = [] := List.length_eq_zero_iff.mp (Nat.succ.inj len)
      subst l
      intro x
      simp only [mixed,step,hc,sub_self]
  | succ d ih =>
    cases l with
    | nil => simp at len
    | cons i l => exact ih l (Nat.succ.inj len) (loss i h d le_rfl)

theorem stability (l : List I) {δ : ℝ} (h : ∀ x, |p x - q x| ≤ δ) (x : Cube I) :
    |mixed l p x - mixed l q x| ≤ 2^l.length * δ := by
  induction l generalizing p q δ with
  | nil => simpa only [mixed,List.length_nil,pow_zero,one_mul] using h x
  | cons i l ih =>
    have a (z : Cube I) : |step i p z - step i q z| ≤ δ+δ := by
      unfold step
      rw [sub_sub_sub_comm]
      exact (abs_sub ..).trans (add_le_add (h _) (h _))
    rw [mixed,mixed,List.length_cons,pow_succ]
    exact (ih a).trans_eq (by ring)

private lemma even_mixed (l : List I) (h : ∀ x, ∃ m : ℤ, p x = 2*(m:ℝ)) (x : Cube I) :
    ∃ m : ℤ, mixed l p x = 2*(m:ℝ) := by
  induction l generalizing p with
  | nil => exact h x
  | cons i l ih =>
    rw [mixed]
    apply ih
    intro y
    obtain ⟨m,e⟩ := h (update y i true)
    obtain ⟨n,f⟩ := h (update y i false)
    exact ⟨m-n,by rw [step,e,f,Int.cast_sub,mul_sub]⟩

lemma separation (F : Cube I → Bool) (l : List I) (ne : l ≠ []) (x : Cube I)
    (h : mixed l (fun z => sgn (F z)) x ≠ 0) : 2 ≤ |mixed l (fun z => sgn (F z)) x| := by
  cases l with
  | nil => exact (ne rfl).elim
  | cons i l =>
    have even (y : Cube I) : ∃ m : ℤ, step i (fun z => sgn (F z)) y = 2*(m:ℝ) := by
      refine ⟨(F (update y i true)).toNat - ((F (update y i false)).toNat : ℤ),?_⟩
      rw [step]
      cases F (update y i true) <;> cases F (update y i false) <;> norm_num [sgn]
    obtain ⟨m,e⟩ := even_mixed l even x
    rw [mixed,e] at h ⊢
    have nz : m ≠ 0 := by intro t; simp [t] at h
    rcases lt_or_gt_of_ne nz with a|a
    · have b : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      exact le_trans (by linarith) (neg_le_abs _)
    · have b : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      exact le_trans (by linarith) (le_abs_self _)

/-- If exact representation fails at degree d, one genuine (d+1)-face has
unnormalized top Walsh coefficient of magnitude at least two, while on that
same face the degree-d approximant contributes zero. -/
theorem obstruction [Fintype I] (F : Cube I → Bool) {δ : ℝ}
    (high : ¬ Deg (ordinary I).coord d (fun x => sgn (F x)))
    (deg : Deg (ordinary I).coord d p) (h : ∀ x, |sgn (F x) - p x| ≤ δ) :
    ∃ l : List I, l.Nodup ∧ l.length = d+1 ∧ ∃ x,
      2 ≤ |mixed l (fun z => sgn (F z)) x| ∧ |mixed l (fun z => sgn (F z)) x| ≤ 2^(d+1) * δ := by
  obtain ⟨l,len,x,hx⟩ := witness high
  have nonempty : l ≠ [] := by intro e; simp [e] at len
  refine ⟨l,distinct l x hx,len,x,separation F l nonempty x hx,?_⟩
  have stat := stability l h x
  rw [kills l len deg x,sub_zero,len] at stat
  exact stat

end Face

end PartialComposition.SmallError
