module

public import FaceRoundLaw

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {m : ℕ} {E : Expect ι}

lemma Law.congr (h : Law m p E) {f g : (ι → ℝ) → ℝ} (he : ∀ z, Outcome m p z → f z = g z) : E f = E g := by
  have ht {a b : (ι → ℝ) → ℝ} (hh : ∀ z, Outcome m p z → a z = b z) : E a ≤ E b := by
    have hs := h.upper (a-b) 0 (fun z hz => sub_nonpos.mpr (hh z hz).le)
    rwa [map_sub,sub_nonpos] at hs
  exact (ht he).antisymm (ht (fun _ hz => (he _ hz).symm))

omit [Fintype ι] in
lemma map_total (E : Expect ι) {α : Type} (I : Finset α) (f : α → (ι → ℝ) → ℝ) :
    E (fun z => ∑ i ∈ I, f i z) = ∑ i ∈ I, E (f i) := by
  have he : (fun z => ∑ i ∈ I, f i z) = ∑ i ∈ I, f i := by ext z; rw [Finset.sum_apply]
  rw [he,map_sum]

omit [Fintype ι] in
lemma map_factor (E : Expect ι) (a : ℝ) (f : (ι → ℝ) → ℝ) : E (fun z => a*f z) = a*E f :=
  E.map_smul a f

def defect (p : ι → ℝ) (E : Expect ι) (i j : ι) := p i*p j-E (fun z => z i*z j)

lemma Law.defect_row (h : Law m p E) (hp : Feasible m p) (i : ι) :
    (∑ j, defect p E i j) = 0 := by
  unfold defect
  rw [sum_sub_distrib,← mul_sum,hp.2,← map_total E univ (fun j z => z i*z j)]
  have hh := h.congr (f := fun z => ∑ j, z i*z j) (g := fun z => (m:ℝ)*z i) (fun z hz => by
    rw [← mul_sum,hz.1.2,mul_comm])
  rw [hh,map_factor,h.mean,mul_comm,sub_self]

lemma Law.defect_diag (h : Law m p E) (i : ι) : defect p E i i = p i^2-p i := by
  have he : E (fun z => z i*z i) = E (fun z => z i) := h.congr (fun z hz => by
    rcases hz.2.1 i with e|e <;> simp [e])
  rw [defect,he,h.mean,sq]

omit [Fintype ι] in
lemma defect_symm (p : ι → ℝ) (E : Expect ι) (i j : ι) : defect p E i j = defect p E j i := by
  rw [defect,defect,mul_comm (p i),show (fun z : ι → ℝ => z i*z j) = (fun z => z j*z i) by
    funext z; ring]

lemma Law.defect_fixed (h : Law m p E) {i : ι} (hi : i ∉ fractional p) (j : ι) :
    defect p E i j = 0 := by
  have he : E (fun z => z i*z j) = E (fun z => p i*z j) := h.congr (fun z hz => by rw [hz.2.2 i hi])
  rw [defect,he,map_factor,h.mean,sub_self]

lemma Law.defect_degree [DecidableEq ι] (h : Law m p E) (hp : Feasible m p) (i : ι) :
    (∑ j ∈ univ.erase i, defect p E i j) ≤ p i := by
  have hs := h.defect_row hp i
  rw [← sum_erase_add _ _ (mem_univ i),h.defect_diag] at hs
  linarith only [hs,sq_nonneg (p i)]

end PachSelection.GramLift.Rounding
