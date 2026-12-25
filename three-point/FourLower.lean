module
public import FourDescent
public import FourFinite
public import FourPorts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ThreePoint.Four
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {X : Rows I} {L : List (Gate I)}

private theorem clean (X : Rows I) (L : List (Gate I)) : zero ∉ types X L :=
  fun h => (mem_filter.mp h).2.1 rfl

private theorem initial (X : Rows I) (L : List (Gate I)) : types X [] ⊆ types X L := by
  intro t ht
  obtain ⟨_,nz,f,af,rfl⟩ := mem_filter.mp ht
  apply mem_types _ _ nz
  rcases af with c | v | ⟨_,m,_⟩
  · exact .inl c
  · exact .inr (.inl v)
  cases m

variable [Fintype I]

/-- Primary, multiple-use and free-output ports are all counted in the same budget. -/
private theorem balance (X : Rows I) (u : I → ℕ) :
    Fintype.card I + (spanCols X).card ≤ (∑ i, u i) +
      ((spanCols X).filter fun i => u i ≤ 1).card + (univ.filter fun i => u i = 0).card := by
  have h : (∑ i : I, ((1 : ℕ) + if i ∈ spanCols X then 1 else 0)) ≤
      ∑ i : I, (u i + (if i ∈ spanCols X ∧ u i ≤ 1 then 1 else 0) +
        if u i = 0 then 1 else 0) := by
    apply sum_le_sum; intro i _
    by_cases m : i ∈ spanCols X <;> simp only [m, true_and, false_and, ite_true, ite_false] <;>
      split_ifs <;> omega
  simpa [sum_add_distrib, ← filter_filter] using h

private theorem paid (inj : Function.Injective X) (pr : Program L) (out : Avail L (indicator X))
    (stop : ¬ Descent X L) (u : I → ℕ) (ports : (∑ i, u i) ≤ L.length + 1)
    (unused : ∀ i, u i = 0 → Avoids i L ∧ ¬ Signed (indicator X) (input i))
    (once : ∀ i, u i = 1 → ¬ Signed (indicator X) (input i) → Single L i) :
    Fintype.card I + bill X L ≤ L.length + 5 := by
  let V := (spanCols X).filter fun i => u i ≤ 1
  let Z := univ.filter fun i => u i = 0
  let T := types X L
  let col := fun i => tag X (input i)
  have free (i) (h : i ∈ Z) : UniqueAt X i ∧ col i ≠ zero ∧ Double T (col i) := by
    obtain ⟨av,ns⟩ := unused i (mem_filter.mp h).2
    exact unused_edges inj pr out av ns
  have small (i) (h : i ∈ V) : UniqueAt X i ∧ Discount T (col i) := by
    obtain ⟨m,lo⟩ := mem_filter.mp h
    have nz := (mem_filter.mp m).2
    by_cases z : u i = 0
    · obtain ⟨a,_,b⟩ := free i (mem_filter.mpr ⟨mem_univ _,z⟩)
      exact ⟨a,.inl b⟩
    exact (sole inj pr out nz (once i (by omega) (not_signed X nz))).resolve_left stop
  have hits : V.card ≤ (T.filter (Discount T)).card := by
    apply card_le_card_of_injOn col
    · exact fun i hi => mem_filter.mpr ⟨mem_types X (surInput L i)
        (mem_filter.mp (mem_filter.mp hi).1).2,(small i hi).2⟩
    exact fun _ _ j hj eq => (small j hj).1 _ eq
  have zeros : Z.card ≤ (T.filter (Double T)).card := by
    apply card_le_card_of_injOn col
    · exact fun i hi => mem_filter.mpr ⟨mem_types X (surInput L i) (free i hi).2.1,(free i hi).2.2⟩
    exact fun _ _ j hj eq => (free j hj).1 _ eq
  have credit := credits T (clean X L)
  have sum : Fintype.card I + (spanCols X).card ≤ (∑ i, u i) + V.card + Z.card := balance X u
  change Fintype.card I + ((spanCols X).card + fee T) ≤ _
  omega

/-- Ambient lower bound: the surcharge counts even intermediate signals. -/
theorem trace_lower {I : Type} [Fintype I] {X : Rows I} {L : List (Gate I)}
    (inj : Function.Injective X) (pr : Program L) (out : Avail L (indicator X)) :
    Fintype.card I + bill X L ≤ L.length + 5 := by
  by_cases step : Descent X L
  · obtain ⟨Y,M,iy,pm,ans,smaller⟩ := step
    rcases smaller with ⟨len,cost⟩ | ⟨len,less,cost⟩
    · have := trace_lower iy pm ans; omega
    · have := trace_lower iy pm ans; omega
  rcases ports pr out with ⟨u,h,unused,once⟩ | ⟨M,w,pm,ans,len,keep⟩
  · exact paid inj pr out step u h unused once
  · have ih := trace_lower inj pm ans
    have drop := lost_one (X := X) keep
    unfold bill at ih ⊢
    omega
termination_by (L.length, varying X L)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by omega) | (rw [len]; exact Prod.Lex.right _ less)

theorem lower (inj : Function.Injective X) {s : ℕ} (h : Fits (indicator X) s) : price X ≤ s := by
  obtain ⟨L,pr,out,b⟩ := h
  have := fee_mono (initial X L)
  have h := trace_lower inj pr out
  unfold bill at h
  unfold price
  omega

#check trace_lower
#print axioms trace_lower
#check lower
#print axioms lower
end
end ThreePoint.Four
