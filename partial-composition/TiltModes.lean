module

public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical

/-- A finite exponential expansion, recording only its lower endpoint. -/
def Modes (a : ℝ) (f : ℂ → ℂ) : Prop := ∃ (K : Type) (_ : Fintype K) (c : K → ℂ) (w : K → ℝ),
  (∀ j, a ≤ w j) ∧ ∀ z, f z = ∑ j, c j * Complex.exp (w j * z)

namespace Modes
variable {f g : ℂ → ℂ} {a b : ℝ}

lemma mono (h : Modes a f) (l : b ≤ a) : Modes b f := by
  obtain ⟨K,fi,c,w,p,e⟩ := h
  exact ⟨K,fi,c,w,fun j => l.trans (p j),e⟩

lemma single (a : ℝ) (c : ℂ) : Modes a (fun z => c*Complex.exp (a*z)) :=
  ⟨Unit,inferInstance,fun _ => c,fun _ => a,fun _ => le_rfl,fun _ => by simp⟩

lemma fixed (c : ℂ) : Modes 0 (fun _ => c) := by simpa using single 0 c

lemma add (h : Modes a f) (k : Modes a g) : Modes a (fun z => f z + g z) := by
  obtain ⟨J,_,c,w,hc,ec⟩ := h
  obtain ⟨K,_,d,v,hd,ed⟩ := k
  refine ⟨J ⊕ K,inferInstance,Sum.elim c d,Sum.elim w v,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact hc j
    | inr k => exact hd k
  · intro z
    change f z + g z = _
    rw [Fintype.sum_sum_type,ec,ed]
    rfl

lemma mul (h : Modes a f) (k : Modes b g) : Modes (a+b) (fun z => f z * g z) := by
  obtain ⟨J,_,c,w,hc,ec⟩ := h
  obtain ⟨K,_,d,v,hd,ed⟩ := k
  refine ⟨J × K,inferInstance,fun p => c p.1*d p.2,fun p => w p.1+v p.2,
    fun p => add_le_add (hc _) (hd _),fun z => ?_⟩
  change f z * g z = _
  rw [Fintype.sum_prod_type,ec,ed,sum_mul]
  dsimp only
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

lemma sum {J : Type} (s : Finset J) {u : J → ℂ → ℂ} (p : ∀ i ∈ s, Modes a (u i)) :
    Modes a (fun z => ∑ i ∈ s, u i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using single a 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (p i (mem_insert_self ..)).add (ih fun j hj => p j (mem_insert_of_mem hj))

lemma prod {J : Type} (s : Finset J) {u : J → ℂ → ℂ} {w : J → ℝ}
    (p : ∀ i ∈ s, Modes (w i) (u i)) : Modes (∑ i ∈ s, w i) (fun z => ∏ i ∈ s, u i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using fixed 1
  | insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (p i (mem_insert_self ..)).mul (ih fun j hj => p j (mem_insert_of_mem hj))

lemma attenuate (h : Modes 0 f) (p : ∀ y : ℝ, ‖f (y*Complex.I)‖ ≤ b) : ‖f (-1)‖ ≤ b := by
  obtain ⟨J,_,c,w,hw,e⟩ := h
  have q := norm_sum_cexp_neg_le univ c w (fun i _ => hw i) zero_lt_one (M := b)
  have eq (i : J) (y : ℝ) : Complex.I * (w i * y : ℝ) = w i * (y*Complex.I) := by
    push_cast; ring
  simp_rw [eq,← e] at q
  simpa only [e,mul_neg,mul_one,one_mul] using q p

lemma upper (h : Modes (-a) f) (p : ∀ y : ℝ, ‖f (y*Complex.I)‖ ≤ b) :
    ‖f (-1)‖ ≤ Real.exp a * b := by
  have shifted := (single a 1).mul h
  rw [add_neg_cancel] at shifted
  have q := shifted.attenuate (b := b) (by
    intro y
    rw [one_mul,norm_mul,← mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact p y)
  rw [one_mul,mul_neg,mul_one,norm_mul,← Complex.ofReal_neg,← Complex.ofReal_exp,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at q
  exact q

end Modes
end PartialComposition.ProductLaw.Tilt
