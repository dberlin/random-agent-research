module

public import PromiseEndpointLaws
public import Spectral

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i j d : ℕ}
    {α β p q u v : V Ω}

def amp (μ : V Ω) (x : Ω) := Real.sqrt (μ x)
def encode (μ : V Ω) (f : V Ω) := fun x => amp μ x * f x

/-- A relation, not a choice of polynomial representatives. It therefore
also applies to singular laws. -/
def Matched (B : Bits I Ω) (α β : V Ω) (i : ℕ) (p q : V Ω) :=
  ∃ a, Deg B.coord i a ∧ encode α a = p ∧ encode β a = q

lemma encode_mean (μ : V Ω) (nn : ∀ x, 0 ≤ μ x) (a b f : V Ω) :
    (∑ x, encode μ a x * encode μ b x * f x) = mean μ (fun x => a x*b x*f x) := by
  apply sum_congr rfl
  intro x _
  unfold encode amp
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (nn x),mul_assoc]

lemma cross_link (law : Oriented B g r α β) (a : Matched B α β i p q)
    (b : Matched B α β j u v) {f : V Ω} (deg : Deg B.coord d f) (fit : i+j+d ≤ 2*r) :
    (∑ x, p x*u x*f x) = ∑ x, q x*v x*f x := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  obtain ⟨t,ht,rfl,rfl⟩ := b
  rw [encode_mean α (fun x => (law.nonneg x).1),encode_mean β (fun x => (law.nonneg x).2)]
  exact law.agreement _ (((hs.mul ht).mul deg).mono fit)

lemma matched_dot (law : Oriented B g r α β) (a : Matched B α β i p q)
    (b : Matched B α β j u v) (fit : i+j ≤ 2*r) : dot p u = dot q v := by
  simpa only [dot,mul_one] using cross_link law a b (Deg.const 1) fit

lemma dot_zero_iff (u : V Ω) : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro z
    have e := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun x _ => mul_self_nonneg (u x))).mp z
    exact funext fun x => mul_self_eq_zero.mp (e x (mem_univ x))
  rintro rfl; simp [dot]

omit [Fintype Ω] in
lemma Matched.sub (a : Matched B α β i p q) (b : Matched B α β i u v) :
    Matched B α β i (p-u) (q-v) := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  obtain ⟨t,ht,rfl,rfl⟩ := b
  refine ⟨_,hs.sub ht,?_,?_⟩ <;> funext x <;> simp only [encode,Pi.sub_apply,mul_sub]

omit [Fintype Ω] in
lemma Matched.mono (a : Matched B α β i p q) (le : i ≤ j) : Matched B α β j p q := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  exact ⟨_,hs.mono le,rfl,rfl⟩

lemma match_unique (law : Oriented B g r α β) (le : i ≤ r)
    (a : Matched B α β i p q) (b : Matched B α β i u v) : p = u ↔ q = v := by
  have e := matched_dot law (a.sub b) (a.sub b) (by omega)
  rw [← sub_eq_zero (a:=p) (b:=u),← sub_eq_zero (a:=q) (b:=v),← dot_zero_iff,← dot_zero_iff,e]

lemma match_orientation (law : Oriented B g r α β) (a : Matched B α β r p q) :
    (∑ x, q x*q x*label g x) ≤ (∑ x, p x*p x*label g x) + 1/5 * dot p p := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  have meanSq : dot (encode α s) (encode α s) = mean α (fun x => s x^2) := by
    simpa only [dot,mul_one,sq] using encode_mean α (fun x => (law.nonneg x).1) s s (fun _ => 1)
  rw [meanSq,encode_mean α (fun x => (law.nonneg x).1),encode_mean β (fun x => (law.nonneg x).2)]
  simpa only [sq,mul_comm (label g _) (_ * _)] using law.orient s hs

end PartialComposition.Endpoint
