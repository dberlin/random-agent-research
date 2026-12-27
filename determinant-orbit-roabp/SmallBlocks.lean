module

public import SmallLink

/-! The signed disjointness blocks at translation I. The connector depends
only on the two index differences. Inside one block the normalized entry
is independent of the choices of matching for each pair of index sets. -/

@[expose] public section
namespace DetOrbit.Block
open Finset Equiv MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {d : ℕ} {D E : Finset (Fin d × Fin d)}

namespace Matching
variable (a : Matching D) (b : Matching E)

def label (l : Fin 3) (j : Fin d) : Fin 3 := if j ∈ a.cols then l else 0

def row := smallRowMon a.perm (a.label 1)
def col := smallColMon a.perm (a.label 2)

def rowSign : ℤˣ := Perm.sign ((bridge a.plus a.minus)⁻¹ * a.leftPerm)
def colSign : ℤˣ := Perm.sign a.rightPerm

def Fits : Prop := a.plus = b.minus ∧ a.minus = b.plus ∧ Disjoint a.core b.core

private theorem pattern : SmallConds a.perm (a.label 1) b.perm (b.label 2) ↔ a.Fits b := by
  have ha (j) : a.label 1 j = 1 ↔ j ∈ a.cols := by simp [label]
  have hb (j) : b.label 2 j = 2 ↔ j ∈ b.cols := by simp [label]
  have ar (x) : (∃ j, a.label 1 j = 1 ∧ a.perm j = x) ↔ x ∈ a.rows := by
    simp only [ha,rows,mem_image]
  have br (x) : (∃ j, b.label 2 j = 2 ∧ b.perm j = x) ↔ x ∈ b.rows := by
    simp only [hb,rows,mem_image]
  simp only [SmallConds,ar,br]
  simp only [ha,hb,Fits,plus,minus,core,Finset.ext_iff,disjoint_left,mem_inter,mem_sdiff]
  constructor
  · rintro ⟨hr,hc,hu⟩
    refine ⟨?_,?_,?_⟩ <;> intro x <;> specialize hr x <;> specialize hc x <;>
      specialize hu x <;> tauto
  · rintro ⟨hp,hq,hi⟩
    refine ⟨?_,?_,?_⟩ <;> intro x <;> specialize hp x <;> specialize hq x <;>
      have hx := @hi x <;> tauto

private theorem apart (h : a.Fits b) : Disjoint a.cols b.cols := by
  exact disjoint_left.mpr fun j hj hk => ((a.pattern b).mpr h).2.1 j
    ⟨by simp [label,hj],by simp [label,hk]⟩

def join : Perm (Fin d) := (bridge a.plus a.minus)⁻¹ * a.leftPerm * b.rightPerm

def which (j : Fin d) : Fin 3 := if j ∈ a.cols then 1 else b.label 2 j

private theorem on_left (h : a.Fits b) {j : Fin d} (hj : j ∈ a.cols) :
    a.join b j = a.perm j := by
  have hb := disjoint_left.mp (a.apart b h) hj
  simp [join,right_apply,hb,left_apply,hj]

private theorem on_right (h : a.Fits b) {j : Fin d} (hj : j ∈ b.cols) :
    a.join b j = b.perm j := by
  have ha := disjoint_right.mp (a.apart b h) (b.right_mem hj)
  rw [join,Perm.mul_apply,Perm.mul_apply,left_apply,ite_eq_right ha,
    right_apply,ite_eq_left hj,← h.1,← h.2.1]
  simp

private theorem elsewhere (h : a.Fits b) {j : Fin d} (ha : j ∉ a.cols) (hb : j ∉ b.cols) :
    a.join b j = j := by
  have hp : j ∉ a.plus := by rw [h.1]; exact fun hj => hb (mem_sdiff.mp hj).1
  have hq : j ∉ a.minus := fun hj => ha (mem_sdiff.mp hj).1
  rw [join,Perm.mul_apply,right_apply,ite_eq_right hb,Perm.mul_apply,left_apply,ite_eq_right ha]
  exact (Equiv.symm_apply_eq _).mpr (a.bridge_fixed hp hq).symm

private theorem present (h : a.Fits b) : SmallValid D E (a.join b) (a.which b) := by
  intro j
  by_cases ha : j ∈ a.cols
  · exact Or.inr (Or.inl ⟨by simp [which,ha],by rw [on_left a b h ha]; exact a.valid j ha⟩)
  by_cases hb : j ∈ b.cols
  · exact Or.inr (Or.inr ⟨by simp [which,label,ha,hb],by rw [on_right a b h hb]; exact b.valid j hb⟩)
  exact Or.inl ⟨by simp [which,label,ha,hb],elsewhere a b h ha hb⟩

private theorem mixed (h : a.Fits b) : expo (a.join b) (a.which b) = a.row + b.col := by
  unfold row col smallRowMon smallColMon
  apply (expo_eq_iff _ _ _ _).mpr
  constructor <;> rintro ⟨i,j⟩
  · by_cases ha : j ∈ a.cols
    · simp [which,label,ha,on_left a b h ha]
    · by_cases hb : j ∈ b.cols <;> simp [which,label,ha,hb]
  · by_cases hb : j ∈ b.cols
    · have ha := disjoint_right.mp (a.apart b h) hb
      simp [which,label,ha,hb,on_right a b h hb]
    · by_cases ha : j ∈ a.cols <;> simp [which,label,ha,hb]

private theorem signed {σ : Perm (Fin d)} {ℓ : Fin d → Fin 3} (h : SmallValid D E σ ℓ) :
    (restr (detPoly K d) (smallOne K d) (famA D) (famA E)).coeff (expo σ ℓ) =
      ((Perm.sign σ : ℤ) : K) := by
  classical
  rw [small_coeff, sum_eq_single σ, sum_eq_single ℓ, ite_eq_left ⟨rfl,h⟩]
  · intro l _ hl
    exact ite_eq_right fun hg => hl (small_unique hg.2 h hg.1).2
  · simp
  · intro s _ hs
    exact sum_eq_zero fun l _ => ite_eq_right fun hg => hs (small_unique hg.2 h hg.1).1
  · simp

open scoped Classical in
/-- Lemma `le:blocks`: matching rows have block key `(plus,minus)` and
matching columns have key `(minus,plus)`. The remaining index is `core`. -/
theorem entry :
    (restr (detPoly K d) (smallOne K d) (famA D) (famA E)).coeff (a.row + b.col) =
      if a.Fits b then ((a.rowSign : ℤ) : K) * ((b.colSign : ℤ) : K) else 0 := by
  split
  next h =>
    rw [← mixed a b h,signed (present a b h),join,map_mul,rowSign,colSign]
    simp
  next h =>
    by_contra hn
    exact h ((a.pattern b).mp (small_conds_of_coeff_ne_zero hn))

/-- No nonzero coefficient is omitted by the matching indices. -/
theorem covers {μ : BVar d →₀ ℕ}
    (h : (restr (detPoly K d) (smallOne K d) (famA D) (famA E)).coeff μ ≠ 0) :
    ∃ a : Matching D, ∃ b : Matching E, μ = a.row + b.col ∧ a.Fits b := by
  obtain ⟨σ,ℓ,hv,rfl⟩ := small_exists_of_coeff_ne_zero h
  let u : Matching D := ⟨univ.filter (fun j => ℓ j = 1),σ,by
    intro j hj
    have ht := hv j
    simpa [smallOkc,(mem_filter.mp hj).2] using ht⟩
  let v : Matching E := ⟨univ.filter (fun j => ℓ j = 2),σ,by
    intro j hj
    have ht := hv j
    simpa [smallOkc,(mem_filter.mp hj).2] using ht⟩
  have he : expo σ ℓ = u.row + v.col := by
    unfold row col smallRowMon smallColMon
    apply (expo_eq_iff _ _ _ _).mpr
    constructor <;> intro c <;> simp [u,v,label]
  refine ⟨u,v,he,?_⟩
  rw [he] at h
  exact (u.pattern v).mp (small_conds_of_coeff_ne_zero h)

end Matching
end
end DetOrbit.Block

#print axioms DetOrbit.Block.Matching.entry
#print axioms DetOrbit.Block.Matching.covers
