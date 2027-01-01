module

public import FaceMatchingRate
public import FaceCornerComparison

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real Finset Disphenoid

def minor (a b c : ℝ) := 1-a^2-b^2-c^2-2*a*b*c

def numerator (a A b B c C : ℝ) := (1-a^2)*A+b*c+B*C+a*(b*B+c*C)

def delta (a A b B c C : ℝ) :=
  1-a^2-A^2-b^2-B^2-c^2-C^2 - 2*(a*b*C+a*B*c+A*b*c+A*B*C) +
    (a*A)^2+(b*B)^2+(c*C)^2-2*(a*A*b*B+a*A*c*C+b*B*c*C)

lemma minor_product (a A b B c C : ℝ) :
    minor a b C*minor a c B = (1-a^2)*delta a A b B c C + numerator a A b B c C ^ 2 := by
  unfold minor delta numerator; ring

lemma delta_swap (a A b B c C : ℝ) : delta A a b B C c = delta a A b B c C := by
  unfold delta; ring

lemma numerator_gap {a A b B c C : ℝ} (hd : 0 < a-A) :
    numerator A a b B C c - numerator a A b B c C =
      (a-A)*(1+a*A-(b*B+c*C)-(b-B)*(c-C)/(a-A)) := by
  unfold numerator; field_simp; ring

lemma delta_rect (h d p q r u : ℝ) :
    let a := -h+d/2
    let A := -h-d/2
    let b := p+r/2
    let B := p-r/2
    let c := q+u/2
    let C := q-u/2
    delta a A b B c C = (1-a^2)*(1-A^2)-2*(1+a*A)*(p^2+q^2)+8*h*p*q-
      (1-a*A)*(r^2+u^2)/2+d*r*u+(b*B-c*C)^2 := by
  dsimp only [delta]; ring

lemma asin_to_atan (L : ℝ) {z : ℝ} (hz : 0 < z) :
    arcsin (L/√(z^2+L^2)) = arctan (L/z) := by
  have h : sin (arctan (L/z)) = L/√(z^2+L^2) := by
    rw [Real.sin_arctan,show 1+(L/z)^2 = (z^2+L^2)/z^2 by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_sq hz.le]
    field_simp
  rw [← h,Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le]

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {i j k l : ι} {M : ArrayOn ι}
variable {a A b B c C : ℝ}

structure Edges (M : ArrayOn ι) (i j k l : ι) (a A b B c C : ℝ) : Prop where
  symm : ∀ i j, M i j = M j i
  diag : ∀ i, M i i = 1
  ij : M i j = -a
  kl : M k l = -A
  ik : M i k = -b
  jl : M j l = -B
  il : M i l = -c
  jk : M j k = -C

omit [DecidableEq ι] in
lemma Edges.swap (p : Edges M i j k l a A b B c C) : Edges M k l i j A a b B C c :=
  ⟨p.symm,p.diag,p.kl,p.ij,(p.symm k i).trans p.ik,(p.symm l j).trans p.jl,
    (p.symm k j).trans p.jk,(p.symm l i).trans p.il⟩

omit [DecidableEq ι] in
lemma Edges.schur (p : Edges M i j k l a A b B c C) (ha : 0 < 1-a^2) :
    pairDet M i j = 1-a^2 ∧ conditional M i j k l = -numerator a A b B c C/(1-a^2) ∧
    conditional M i j k k = minor a b C/(1-a^2) ∧ conditional M i j l l = minor a c B/(1-a^2) := by
  have h : pairDet M i j = 1-a^2 := by rw [pairDet,p.diag,p.diag,p.ij]; ring
  refine ⟨h,?_,?_,?_⟩
  all_goals
    simp only [conditional,correction,h,p.diag,p.ij,p.kl,(p.symm k i).trans p.ik,
      (p.symm k j).trans p.jk,(p.symm l i).trans p.il,(p.symm l j).trans p.jl,numerator,minor]
    field_simp
    ring

lemma factor_arctan (h : Quad I i j k l) (p : Edges M i j k l a A b B c C)
    (hp : Positive I M) (hd : 0 < delta a A b B c C) :
    factor I M i j = (2/π)*(theta (numerator a A b B c C/(√(delta a A b B c C)*√(1-a^2)))/√(1-a^2)) := by
  have hi : i ∈ I := by simp [h.eq]
  have hj : j ∈ I := by simp [h.eq]
  have he : rest I i j = {k,l} := by
    ext x
    simp only [rest,h.eq,mem_erase,mem_insert,mem_singleton]
    grind [h.hij,h.hki,h.hkj,h.hli,h.hlj,h.hlk]
  have ha := positive_pair_det hp hi hj h.hij
  rw [pairDet,p.diag,p.diag,p.ij,one_mul,neg_sq] at ha
  obtain ⟨he',h₁,h₂,h₃⟩ := p.schur ha
  let L := numerator a A b B c C
  let z := √(delta a A b B c C)*√(1-a^2)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z^2+L^2 = minor a b C * minor a c B := by
    unfold z L; rw [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt ha.le,minor_product,mul_comm]
  have ho : opposite M i j k l = L/√(z^2+L^2) := by
    rw [opposite,h₁,h₂,h₃,div_mul_div_comm,← sq,← hz',Real.sqrt_div (by positivity),Real.sqrt_sq ha.le]
    unfold L; field_simp
  rw [four_factor (plackett ι) hp hi hj h.hij he h.hlk.symm,he',ho,asin_to_atan L hz]
  change (1-2/π*arctan (L/z))/√(1-a^2) = 2/π*(theta (L/z)/√(1-a^2))
  rw [theta]; field_simp

end PachSelection.Orthant.Matching
