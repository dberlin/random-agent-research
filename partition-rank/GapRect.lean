module

public import PureFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {I : Type} {F : Type*} [Field F]

/-- Every summand (not just the sum) has its support in the relation. -/
def Rect (P : I → I → Prop) (f : I → I → F) (c : ℝ) : Prop :=
  ∃ (t : ℕ) (a b : Fin t → I → F), (t : ℝ) ≤ c ∧
    (∀ i j, f i j = ∑ l, a l i * b l j) ∧
    ∀ l i j, a l i ≠ 0 → b l j ≠ 0 → P i j

namespace Rect
variable {P Q R : I → I → Prop} {f g : I → I → F} {c d : ℝ}

theorem of_sum {J : Type*} [Fintype J] (a b : J → I → F)
    (le : (Fintype.card J : ℝ) ≤ c) (h : ∀ i j, f i j = ∑ l, a l i * b l j)
    (hp : ∀ l i j, a l i ≠ 0 → b l j ≠ 0 → P i j) : Rect P f c := by
  let e := (Fintype.equivFin J).symm
  exact ⟨_, a ∘ e, b ∘ e, le, fun i j => (h i j).trans (Equiv.sum_comp e
    (fun l => a l i * b l j)).symm, fun l => hp (e l)⟩

theorem nonneg (h : Rect P f c) : 0 ≤ c := by
  obtain ⟨t,_,_,le,_⟩ := h
  exact (Nat.cast_nonneg t).trans le

theorem mono (h : Rect P f c) (le : c ≤ d) : Rect P f d := by
  obtain ⟨t,a,b,ht,eq,hp⟩ := h
  exact ⟨t,a,b,ht.trans le,eq,hp⟩

theorem cong (h : Rect P f c) (eq : ∀ i j, f i j = g i j) : Rect P g c :=
  (funext fun i => funext (eq i) : f = g) ▸ h

theorem weaken (h : Rect P f c) (imp : ∀ i j, P i j → Q i j) : Rect Q f c := by
  obtain ⟨t,a,b,ht,eq,hp⟩ := h
  exact ⟨t,a,b,ht,eq,fun l i j x y => imp i j (hp l i j x y)⟩

theorem support (h : Rect P f c) (i j : I) (ne : f i j ≠ 0) : P i j := by
  obtain ⟨_,a,b,_,eq,hp⟩ := h
  rw [eq] at ne
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact hp l i j (left_ne_zero_of_mul hl) (right_ne_zero_of_mul hl)

theorem zero (le : 0 ≤ c) : Rect P (fun _ _ => (0:F)) c :=
  ⟨0,Fin.elim0,Fin.elim0,by simpa,by simp,fun l => Fin.elim0 l⟩

theorem one (a b : I → F) (hp : ∀ i j, a i ≠ 0 → b j ≠ 0 → P i j) :
    Rect P (fun i j => a i * b j) 1 :=
  ⟨1,fun _ => a,fun _ => b,by simp,by simp,fun _ => hp⟩

theorem scale (h : Rect P f c) (x : F) : Rect P (fun i j => x * f i j) c := by
  obtain ⟨t,a,b,ht,eq,hp⟩ := h
  refine ⟨t,fun l i => x * a l i,b,ht,?_,fun l i j hi => hp l i j (right_ne_zero_of_mul hi)⟩
  simp only [eq,mul_sum,mul_assoc,implies_true]

theorem add (h : Rect P f c) (k : Rect P g d) : Rect P (fun i j => f i j + g i j) (c+d) := by
  obtain ⟨s,a,b,hs,ef,hp⟩ := h
  obtain ⟨t,u,v,ht,eg,hq⟩ := k
  refine of_sum (Sum.elim a u) (Sum.elim b v) ?_ ?_ ?_
  · simpa using add_le_add hs ht
  · simp [Fintype.sum_sum_type,ef,eg]
  · rintro (l|l) <;> [exact hp l; exact hq l]

theorem mul (h : Rect P f c) (k : Rect Q g d) (imp : ∀ i j, P i j → Q i j → R i j) :
    Rect R (fun i j => f i j * g i j) (c*d) := by
  have hc := h.nonneg
  obtain ⟨s,a,b,hs,ef,hp⟩ := h
  obtain ⟨t,u,v,ht,eg,hq⟩ := k
  refine of_sum (fun l : Fin s × Fin t => fun i => a l.1 i * u l.2 i)
    (fun l j => b l.1 j * v l.2 j) ?_ ?_ ?_
  · simpa using mul_le_mul hs ht (Nat.cast_nonneg t) hc
  · intro i j
    rw [ef,eg,sum_mul,Fintype.sum_prod_type]
    simp only [mul_sum]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro m _; ac_rfl
  · exact fun l i j hi hj => imp i j (hp l.1 i j (left_ne_zero_of_mul hi)
      (left_ne_zero_of_mul hj)) (hq l.2 i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))

theorem sum {J : Type*} (s : Finset J) (u : J → I → I → F) (b : J → ℝ)
    (h : ∀ l ∈ s, Rect P (u l) (b l)) : Rect P (fun i j => ∑ l ∈ s, u l i j) (∑ l ∈ s, b l) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (P := P) (F := F) le_rfl)
  | @insert l s hl ih =>
    simp only [sum_insert hl]
    exact (h l (mem_insert_self ..)).add (ih fun m hm => h m (mem_insert_of_mem hm))

theorem rows {J : Type*} [Fintype J] (u : I → J) (v : J → I → F)
    (h : ∀ i j, v (u i) j ≠ 0 → P i j) :
    Rect P (fun i j => v (u i) j) (Fintype.card J) := by
  refine of_sum (fun l i => if u i = l then 1 else 0) v le_rfl ?_ ?_
  · simp [ite_mul]
  · intro l i j hi
    have e : u i = l := by by_contra ne; simp [ne] at hi
    subst l; exact h i j

theorem flip (h : Rect P f c) : Rect (fun i j => P j i) (fun i j => f j i) c := by
  obtain ⟨t,a,b,ht,eq,hp⟩ := h
  exact ⟨t,b,a,ht,fun i j => (eq j i).trans (sum_congr rfl fun _ _ => mul_comm _ _),
    fun l i j x y => hp l j i y x⟩

/-- Sparsify in the pattern space, before lifting patterns to the much larger word box. -/
theorem span {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ev : V →ₗ[F] (I → I → F)) {S : Set V} {x : V} (hx : x ∈ Submodule.span F S)
    (h : ∀ y ∈ S, Rect P (ev y) c) (hc : 0 ≤ c) :
    Rect P (ev x) (Module.finrank F V * c) := by
  obtain ⟨w,hw,hS,he⟩ := (Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hx)
  have le := hw.trans (Submodule.finrank_le (Submodule.span F S))
  have hs := sum w.support (fun y i j => w y * ev y i j) (fun _ => c)
    (fun y hy => (h y (hS hy)).scale _)
  refine (hs.mono ?_).cong ?_
  · rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) hc
  · intro i j
    rw [← he,Finsupp.sum,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end Rect
end PureWords.Gap
end
