module
public import SlotModel
public import LinearSlot
public import PadDistance
import all LinearSyndrome

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {N d : ℕ}

/-- Compare two reader labels, leaving all other words outside the promise. -/
def fiber (N : ℕ) (a b : Label N) : Promise (Cube (Group N)) := fun x =>
  if reader N x = a then some true else if reader N x = b then some false else none

/-- Each variable can destroy balance in at most one factor. -/
private theorem cancel_product {I : Type} [Fintype I] [DecidableEq I] {p : Cube I → ℝ}
    (deg : Deg (ordinary I).coord d p) :
    ∀ (w : I → Bool → ℝ) (S : Finset I), d < S.card → (∀ i ∈ S, ∑ b, w i b = 0) →
      ∑ x : Cube I, (∏ i, w i (x i)) * p x = 0 := by
  apply deg.by_var (fun n q => ∀ (w : I → Bool → ℝ) (S : Finset I), n < S.card →
    (∀ i ∈ S, ∑ b, w i b = 0) → ∑ x : Cube I, (∏ i, w i (x i)) * q x = 0)
  · intro a w S small bal
    obtain ⟨i,hi⟩ := card_pos.mp small
    rw [← sum_mul, ← Fintype.prod_sum (κ:=fun _ => Bool) w,
      prod_eq_zero (mem_univ i) (bal i hi), zero_mul]
  · intro n f g h k w S small bal
    simp only [mul_add, sum_add_distrib,h w S small bal,k w S small bal,add_zero]
  · intro n f h i w S small bal
    let u (j : I) (b : Bool) := w j b * if j = i then sgn b else 1
    have lt : n < (S.erase i).card := by
      by_cases mem : i ∈ S
      · rw [card_erase_of_mem mem]; omega
      · rw [erase_eq_of_notMem mem]; omega
    have z := h u (S.erase i) lt (by
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      simpa [u,ne] using bal j mem)
    simp only [u,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at z
    refine Eq.trans (sum_congr rfl fun x _ => ?_) z
    change _ * (f x * sgn (x i)) = _
    rw [mul_comm (f x), ← mul_assoc]
  · intro n m f h le w S small bal
    exact h w S (le.trans_lt small) bal

/-- Below the column distance, each nonconstant parity of the reader is
    orthogonal to every polynomial on the input cube. -/
private theorem parity_zero (large : 16 ≤ depth N) {p : Cube (Group N) → ℝ}
    (deg : Deg (ordinary _).coord d p) (small : d < 4 * groups N / 11 + 1)
    (v : Finset (Fin (labels N))) (ne : v.Nonempty) :
    ∑ x, (∏ j ∈ v, sgn (signs (labels N) (reader N x) j)) * p x = 0 := by
  let H := greedyColumns (Equiv.refl (Fin (labels N))) (groups N)
  let w (i : Group N) (b : Bool) := ∏ j ∈ v, if b then sgn (H i j) else 1
  have expand (x : Cube (Group N)) :
      (∏ j ∈ v, sgn (signs (labels N) (reader N x) j)) = ∏ i, w i (x i) := by
    simp_rw [reader,readBits,Equiv.apply_symm_apply,parity_sign]
    exact prod_comm
  simp_rw [expand]
  obtain ⟨hk,hp,_⟩ := group_bound large
  apply cancel_product deg w _ (small.trans_le (RecoveryBound.distance hk (by omega) v ne))
  intro i hi
  simp [w,H,(mem_filter.mp hi).2]

/-- The centered indicator of any label has vanishing low moments. -/
private theorem fiber_moment (large : 16 ≤ depth N) {p : Cube (Group N) → ℝ}
    (deg : Deg (ordinary _).coord d p) (small : d < 4 * groups N / 11 + 1) (s : Label N) :
    (2 : ℝ)^labels N * (∑ x : Cube (Group N) with reader N x = s, p x) = ∑ x, p x := by
  have expand (x : Cube (Group N)) :
      (if reader N x = s then (2 : ℝ)^labels N else 0) - 1 =
        ∑ v ∈ (univ : Finset (Fin (labels N))).powerset.erase ∅,
          (∏ j ∈ v, sgn (signs (labels N) s j)) *
          ∏ j ∈ v, sgn (signs (labels N) (reader N x) j) := by
    have h := label_expansion (signs (labels N) s) (signs (labels N) (reader N x))
    simp only [Equiv.apply_eq_iff_eq,Fintype.card_fin] at h
    rw [h]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have zero : ∑ x, ((if reader N x = s then (2 : ℝ)^labels N else 0) - 1) * p x = 0 := by
    simp_rw [expand,sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro v hv
    rw [← mul_sum,parity_zero large deg small v
      (nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1),mul_zero]
  simp only [sub_mul,one_mul,ite_mul,zero_mul,sum_sub_distrib,sub_eq_zero,← sum_filter,
    ← mul_sum] at zero
  exact zero

theorem fiber_sdeg (large : 16 ≤ depth N) {a b : Label N} (hab : a ≠ b) :
    4 * groups N / 11 + 1 ≤ sdeg (ordinary (Group N)) (fiber N a b) := by
  unfold sdeg
  apply le_csInf
  · refine ⟨_,label (fiber N a b),exactDegree _ _,?_⟩
    intro x w h
    rw [(label_ne h).1,← sq,sgn_sq]; norm_num
  rintro d ⟨p,deg,sign⟩
  by_contra! small
  have eq := (fiber_moment large deg small a).trans (fiber_moment large deg small b).symm
  have same := mul_left_cancel₀ (by positivity : (2 : ℝ)^labels N ≠ 0) eq
  have pos : 0 < ∑ x : Cube (Group N) with reader N x = a, p x := by
    apply sum_pos
    · intro x hx
      simpa [sgn] using sign x true (by simp [fiber,(mem_filter.mp hx).2])
    · let v := valid large
      let x := selectPattern (reader N) a (v.count a) v.le 0
      exact ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
  rw [same] at pos
  apply pos.not_ge
  apply sum_nonpos
  intro x hx
  exact le_of_lt (by simpa [sgn] using sign x false (by simp [fiber,(mem_filter.mp hx).2,hab.symm]))

#check fiber
#check fiber_sdeg
#print axioms fiber_sdeg
end
end PartialComposition.Secret.Linear.Slot
