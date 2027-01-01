module

public import FaceDisphenoidTransfer

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B : ArrayOn ι} {i j k l : ι}
variable {x y z a : ℝ}

structure Quad (I : Finset ι) (i j k l : ι) : Prop where
  hij : i ≠ j
  hki : k ≠ i
  hkj : k ≠ j
  hl : l ∉ ({i,j,k} : Finset ι)
  eq : I = {i,j,k,l}

lemma Quad.hli (h : Quad I i j k l) : l ≠ i := by simpa using (show l ∉ ({i} : Finset ι) from
  fun hm => h.hl (by simp only [mem_singleton] at hm; simp [hm]))
lemma Quad.hlj (h : Quad I i j k l) : l ≠ j := fun he => h.hl (by simp [he])
lemma Quad.hlk (h : Quad I i j k l) : l ≠ k := fun he => h.hl (by simp [he])

lemma Quad.swap_last (h : Quad I i j k l) : Quad I i j l k := by
  refine ⟨h.hij,h.hli,h.hlj,by simp [h.hki,h.hkj,h.hlk.symm],?_⟩
  rw [h.eq]; ext; simp; tauto

lemma Quad.rotate (h : Quad I i j k l) : Quad I i k l j := by
  refine ⟨h.hki.symm,h.hli,h.hlk,by simp [h.hij.symm,h.hkj.symm,h.hlj.symm],?_⟩
  rw [h.eq]; ext; simp; tauto

omit [DecidableEq ι] in
lemma Pattern.swap_last (h : Pattern A i j k l x y z) : Pattern A i j l k x z y :=
  ⟨h.symm,h.diag,h.ij,(h.symm l k).trans h.kl,h.il,h.jk,h.ik,h.jl⟩

omit [DecidableEq ι] in
lemma Pattern.rotate (h : Pattern A i j k l x y z) : Pattern A i k l j y z x :=
  ⟨h.symm,h.diag,h.ik,(h.symm l j).trans h.jl,h.il,(h.symm k j).trans h.jk,h.ij,h.kl⟩

def pair (i j p q : ι) := (p = i ∧ q = j) ∨ (p = j ∧ q = i)

instance pairDec (i j p q : ι) : Decidable (pair i j p q) := by unfold pair; infer_instance

def model (i j k l : ι) (x y z : ℝ) : ArrayOn ι := fun p q =>
  if p = q then 1 else if pair i j p q ∨ pair k l p q then -x else
    if pair i k p q ∨ pair j l p q then -y else -z

lemma model_pattern (h : Quad I i j k l) (x y z : ℝ) :
    Pattern (model i j k l x y z) i j k l x y z := by
  constructor
  · intro p q
    have hs (r s : ι) : pair r s p q ↔ pair r s q p := by unfold pair; tauto
    simp only [model,hs,eq_comm (a := p) (b := q)]
  all_goals simp [model,pair,h.hij,h.hki,h.hkj,h.hli,h.hlj,h.hlk,h.hij.symm,h.hki.symm,
    h.hkj.symm,h.hli.symm,h.hlj.symm,h.hlk.symm]

lemma Quad.sum (h : Quad I i j k l) (g : ι → ℝ) :
    (∑ p ∈ I, g p) = g i + (g j + (g k + g l)) := by
  rw [h.eq,sum_insert (by simp [h.hij,h.hki.symm,h.hli.symm]),
    sum_insert (by simp [h.hkj.symm,h.hlj.symm]),sum_insert (by simp [h.hlk.symm]),sum_singleton]

lemma positive (h : Quad I i j k l) (p : Pattern A i j k l x y z) (ht : 0 ≤ x+y+z)
    (ht' : x+y+z < 1) (hx : x < 1/2) (hy : y < 1/2) (hz : z < 1/2) : Positive I A := by
  refine ⟨fun a _ b _ => p.symm a b,?_⟩
  intro v hv
  let a := v i + v j + v k + v l
  let b := v i + v j - v k - v l
  let c := v i - v j + v k - v l
  let d := v i - v j - v k + v l
  have H : 0 < a^2+b^2+c^2+d^2 := by
    obtain ⟨r,hr,hr'⟩ := hv
    rw [h.eq] at hr
    simp only [mem_insert,mem_singleton] at hr
    have he : a^2+b^2+c^2+d^2 = 4*(v i^2+v j^2+v k^2+v l^2) := by unfold a b c d; ring
    rw [he]
    rcases hr with hr | hr | hr | hr <;> rw [hr] at hr' <;>
      nlinarith only [sq_pos_of_ne_zero hr',sq_nonneg (v i),sq_nonneg (v j),sq_nonneg (v k),
        sq_nonneg (v l)]
  let m := min (min (1-x-y-z) (1-x+y+z)) (min (1+x-y+z) (1+x+y-z))
  have hm : 0 < m := by simp only [m,lt_min_iff]; constructor <;> constructor <;> linarith
  have h₁ := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_left _ _) : m ≤ 1-x-y-z) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _) : m ≤ 1-x+y+z) (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _) : m ≤ 1+x-y+z) (sq_nonneg c)
  have h₄ := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _) : m ≤ 1+x+y-z) (sq_nonneg d)
  have he : 4 * (∑ r ∈ I, ∑ s ∈ I, v r * A r s * v s) =
      (1-x-y-z)*a^2+(1-x+y+z)*b^2+(1+x-y+z)*c^2+(1+x+y-z)*d^2 := by
    simp only [h.sum,p.diag,p.symm j i,p.symm k i,p.symm k j,p.symm l i,p.symm l j,p.symm l k,
      p.ij,p.ik,p.il,p.jk,p.jl,p.kl]
    unfold a b c d
    ring
  linarith only [mul_pos hm H,h₁,h₂,h₃,h₄,he]

/-- Two Plackett comparisons reduce the ordered disphenoid to its worst
corner. No condition number or derivative premise is needed. -/
theorem corner (hP : Plackett ι) (h : Quad I i j k l) (p : Pattern A i j k l x y z)
    (ht : 0 ≤ x+y+z) (ht' : x+y+z < 1) (ha : a < 1/2) (hx : x ≤ a) (hy : y ≤ a)
    (h₁ : z ≤ x) (h₂ : z ≤ y) :
    probability I A ≤ probability I (model i j k l a a (x+y+z-2*a)) := by
  have hp := positive h p ht ht' (hx.trans_lt ha) (hy.trans_lt ha) (h₂.trans_lt (hy.trans_lt ha))
  let B := model i j k l a y (z-(a-x))
  let E := model i j k l a a (x+y+z-2*a)
  have pB : Pattern B i j k l a y (z-(a-x)) := model_pattern h _ _ _
  have pE : Pattern E i j k l a a (x+y+z-2*a) := model_pattern h _ _ _
  have hB := positive h pB (by linarith) (by linarith) ha (hy.trans_lt ha) (by linarith)
  have hE := positive h pE (by linarith) (by linarith) ha ha (by linarith)
  have hb : Pattern B i j l k (x+(a-x)) (z-(a-x)) y := by
    rw [show x+(a-x) = a by ring]; exact pB.swap_last
  have he : Pattern E i k l j (y+(a-y)) (z-(a-x)-(a-y)) a := by
    rw [show y+(a-y) = a by ring,show z-(a-x)-(a-y) = x+y+z-2*a by ring]; exact pE.rotate
  refine (transfer hP hp hB p.swap_last hb h.swap_last.hij h.swap_last.hki h.swap_last.hkj
    h.swap_last.hl h.swap_last.eq h₁ (sub_nonneg.mpr hx) (by linarith) (by linarith)
    (by linarith) (by linarith)).trans ?_
  exact transfer hP hB hE pB.rotate he h.rotate.hij h.rotate.hki h.rotate.hkj h.rotate.hl
    h.rotate.eq (by linarith) (sub_nonneg.mpr hy) (by linarith) (by linarith) (by linarith) ha

end PachSelection.Orthant.Disphenoid
