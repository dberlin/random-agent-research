module

public import FilterLower
public import RoundingProfile

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset MvPolynomial
open scoped Classical Pointwise
variable {J : Type} [Fintype J] {w : J → ℝ} {p q : MvPolynomial J ℝ} {a b : ℝ}

/-- Bound every exponent vector after the class variables have been
    renamed. This also works for vanishing images and cancellations. -/
def Priced (w : J → ℝ) (d : ℝ) (p : MvPolynomial J ℝ) : Prop :=
  ∀ m ∈ p.support, (∑ i, (m i:ℝ) * w i) ≤ d

lemma Priced.mono (h : Priced w a p) (le : a ≤ b) : Priced w b p :=
  fun _ hm => (h _ hm).trans le

lemma Priced.degree (h : Priced w a p) (ha : 0 ≤ a) : wdeg w p ≤ a := by
  unfold wdeg
  split
  · apply sup'_le
    intro m hm
    refine le_trans ?_ (h m hm)
    apply le_of_eq
    exact sum_subset (subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi]; simp
  · exact ha

lemma constant (c : ℝ) : Priced w 0 (C c) := by
  intro m hm
  rw [support_C] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · rw [mem_singleton.mp hm]
    simp

lemma variable_price (i : J) : Priced w (w i) (X i) := by
  intro m hm
  rw [support_X,mem_singleton] at hm
  subst m
  simp [Finsupp.single_apply,ite_mul]

lemma Priced.mul (h : Priced w a p) (k : Priced w b q) : Priced w (a+b) (p*q) := by
  intro m hm
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
  exact add_le_add (h u hu) (k v hv)

lemma product {K : Type} {r : K → MvPolynomial J ℝ} {f : K → ℝ} (s : Finset K)
    (h : ∀ i ∈ s, Priced w (f i) (r i)) : Priced w (∑ i ∈ s, f i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (constant (w := w) 1)
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A form in local coordinates can be realized by a polynomial in just
    those indeterminates, with the cost charged on its global renaming. -/
theorem realize {I Ω : Type} {x : I → Ω → ℝ} {n : ℕ} {f : Ω → ℝ} (e : I → J)
    (ha : 0 ≤ a) (hw : ∀ i, w (e i) ≤ a) (d : Deg x n f) :
    ∃ p : MvPolynomial I ℝ, Priced w (n*a) (rename e p) ∧ ∀ z, eval (fun i => x i z) p = f z := by
  induction d with
  | const c => exact ⟨C c,by rw [rename_C,Nat.cast_zero,zero_mul]; exact constant c,fun _ => by rw [eval_C]⟩
  | var i => exact ⟨X i,by rw [rename_X,Nat.cast_one,one_mul]; exact (variable_price _).mono (hw i),
      fun _ => by rw [eval_X]⟩
  | add _ _ hp hq =>
    obtain ⟨P,u,r⟩ := hp
    obtain ⟨Q,v,s⟩ := hq
    refine ⟨P+Q,?_,fun z => by rw [map_add,r,s]⟩
    rw [map_add]
    intro m hm
    exact (mem_union.mp (support_add hm)).elim (u m) (v m)
  | mul _ _ hp hq =>
    obtain ⟨P,u,r⟩ := hp
    obtain ⟨Q,v,s⟩ := hq
    exact ⟨P*Q,by rw [map_mul,Nat.cast_add,add_mul]; exact u.mul v,fun z => by rw [map_mul,r,s]⟩
  | mono _ h hp =>
    obtain ⟨P,u,r⟩ := hp
    exact ⟨P,u.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ha),r⟩

end PartialComposition.TensorUpper
