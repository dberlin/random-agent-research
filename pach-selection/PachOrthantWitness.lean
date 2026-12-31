module

public import PachSteiner

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open Real MeasureTheory Submodule Module
open scoped RealInnerProductSpace

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def axis (j : Fin d) := ℝ ∙ (EuclideanSpace.single j (1:ℝ))

def flip (j : Fin d) := (axis j)ᗮ.reflection

lemma axis_rank (j : Fin d) : finrank ℝ (axis j) = 1 := by
  exact finrank_span_singleton (by simp : EuclideanSpace.single j (1:ℝ) ≠ 0)

lemma flip_apply (j : Fin d) (x : V d) (i : Fin d) : flip j x i = if i = j then -x i else x i := by
  unfold flip axis
  rw [reflection_orthogonal_apply,reflection_singleton_apply,EuclideanSpace.inner_single_left,
    two_smul]
  by_cases h : i = j
  · subst i; simp
  · simp [h]

lemma flip_comm (i j : Fin d) (x : V d) : flip i (flip j x) = flip j (flip i x) := by
  ext k
  simp only [flip_apply]
  split_ifs <;> rfl

lemma flip_flip (j : Fin d) (x : V d) : flip j (flip j x) = x := reflection_reflection _ _

lemma flip_axis {j i : Fin d} (h : i ≠ j) {x : V d} (hx : x ∈ axis j) : flip i x = x := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
  ext k
  by_cases hk : k = i
  · subst k; simp [flip_apply,h]
  · rw [flip_apply,ite_eq_right hk]

/-- `true` means a strictly positive coordinate, `false` a strictly negative one. -/
def Agrees (s : Fin d → Bool) (v : V d) := ∀ i, 0 < (if s i then v i else -v i)

def Supports (E : Fin d → Set (V d)) (v : V d) := ∀ i, ∀ x ∈ E i, ⟪x,v⟫ ≤ |v i|

def Admissible (E : Fin d → Set (V d)) := ∀ s, ∃ v, Agrees s v ∧ Supports E v

def toggle (s : Fin d → Bool) (j : Fin d) := fun i => if i = j then !(s i) else s i

variable {s : Fin d → Bool} {E : Fin d → Set (V d)} {v w : V d}

lemma normalized (h : Admissible E) (s : Fin d → Bool) (j : Fin d) :
    ∃ v : V d, Agrees s v ∧ Supports E v ∧ v j = (if s j then 1 else -1) := by
  obtain ⟨v,hv,he⟩ := h s
  have hj := hv j
  have hp : 0 < |v j| := abs_pos.mpr (by intro hx; simp [hx] at hj)
  refine ⟨|v j|⁻¹ • v,?_,?_,?_⟩
  · intro i
    have hi := hv i
    simp only [PiLp.smul_apply,smul_eq_mul]
    split_ifs at hi ⊢ with hu
    · exact mul_pos (inv_pos.mpr hp) hi
    · rw [← mul_neg]; exact mul_pos (inv_pos.mpr hp) hi
  · intro i x hx
    rw [real_inner_smul_right,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_left (he i x hx) (inv_pos.mpr hp).le
  · rw [PiLp.smul_apply,smul_eq_mul]
    split_ifs at hj ⊢ with hu
    · rw [abs_of_pos hj,inv_mul_cancel₀ hj.ne']
    · have hn := inv_mul_cancel₀ hp.ne'
      rw [abs_of_neg (neg_pos.mp hj)] at hn ⊢
      rw [mul_neg] at hn
      linarith only [hn]

lemma reflected_agrees (j : Fin d) (h : Agrees (toggle s j) w) : Agrees s (flip j w) := by
  intro i
  have hi := h i
  by_cases he : i = j
  · subst i
    cases hsj : s j <;> simp [toggle,hsj,flip_apply] at hi ⊢ <;> exact hi
  · simpa only [toggle,flip_apply,ite_eq_right he] using hi

lemma agrees_add (h : Agrees s v) (h' : Agrees s w) :
    Agrees s (v+w) ∧ ∀ i, |(v+w) i| = |v i|+|w i| := by
  have ha (i : Fin d) : 0 < (if s i then (v+w) i else -(v+w) i) ∧
      |(v+w) i| = |v i|+|w i| := by
    have hv := h i
    have hw := h' i
    simp only [PiLp.add_apply]
    split_ifs at hv hw ⊢ with hi
    · exact ⟨add_pos hv hw,by rw [abs_of_pos (add_pos hv hw),abs_of_pos hv,abs_of_pos hw]⟩
    · have hv' := neg_pos.mp hv
      have hw' := neg_pos.mp hw
      rw [abs_of_neg (add_neg hv' hw'),abs_of_neg hv',abs_of_neg hw',neg_add]
      exact ⟨add_pos hv hw,rfl⟩
  exact ⟨fun i => (ha i).1,fun i => (ha i).2⟩

end PachSelection.OrthantWitness
