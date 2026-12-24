module

public import ReferenceFlow
public import TagMoments

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Settings
open scoped Classical
noncomputable section

/-- The edge tests may depend on the vertex but not on the hidden start. -/
structure Menu (I A : Type) [Fintype A] where
  base : A → ℝ
  nn : ∀ a, 0 ≤ base a
  unit : ∑ a, base a = 1
  H : ℝ
  width : 1 ≤ H
  event : Word I → I → Finset A

namespace Switch
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {S : Word I}

def settingPrice (t : Switch S) (D : Menu I A) (σ : Perm I) :=
  let y := t.Y ∘ σ
  VectorSplit.variation (reference D.base) (fun z (i : Sites y t.b) => Settings.density D.base (D.event y i) D.H z)
    t.k (splitWord (S ∘ σ) y t.b)

def test (t : Switch S) (D : Menu I A) (j : I) (σ : Perm I) :=
  law D.base (D.event (t.Y ∘ σ) (σ.symm j)) D.H

def part (t : Switch S) (D : Menu I A) (s y : Word I) (j : I) (z : Option A) (σ : Perm I) :=
  if σ ∈ joint S t.Y s y then t.test D j σ z else 0

private lemma side (t : Switch S) (s y : Word I) (j : I) (hj : t.Y j = t.b)
    (live : (joint S t.Y s y).Nonempty) (v : I → ℝ) :
    let w := fun i : Sites y t.b => v i
    let X := Split.picked (splitWord s y t.b) w
    (∑ σ ∈ joint S t.Y s y, v (σ.symm j)) = (joint S t.Y s y).card *
      (if S j then X/t.k else ((∑ i, w i) - X)/(t.q-(t.k:ℝ))) := by
  intro w X
  have eq := uniform_site S t.Y s y j v
  dsimp only at eq
  rw [hj,(t.counts s y (S j) live).1,Turn.restrict_sum] at eq
  have p : (0:ℝ) < t.k := Nat.cast_pos.mpr t.left
  have q : (0:ℝ) < t.q - (t.k:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr t.right)
  have id (a : Bool) : (∑ i : Sites y t.b, if s i.val = a then v i.val else 0) =
      if a then X else (∑ i, w i) - X := by
    cases a <;> simp only [X,Split.picked,Bool.false_eq_true,↓reduceIte,← sum_sub_distrib] <;>
      refine sum_congr rfl fun i _ => ?_ <;> cases e : s i.val <;> simp [w,Split.bit,splitWord,e]
  rw [id] at eq
  cases h : S j <;> simp only [h,Bool.false_eq_true,↓reduceIte] at eq ⊢
  · rw [← mul_div_assoc,eq_div_iff q.ne',mul_comm]; exact eq
  · rw [← mul_div_assoc,eq_div_iff p.ne',mul_comm]; exact eq

private lemma mass_at (t : Switch S) (D : Menu I A) (s y : Word I) (j : I) (hj : t.Y j = t.b)
    (live : (joint S t.Y s y).Nonempty) (z : Option A) :
    let w := fun i : Sites y t.b => Settings.density D.base (D.event y i) D.H z
    let X := Split.picked (splitWord s y t.b) w
    Transport.marginal (t.part D s y j) z = reference D.base z * ((joint S t.Y s y).card *
      (if S j then X/t.k else ((∑ i, w i) - X)/(t.q-(t.k:ℝ)))) := by
  intro w X
  unfold Transport.marginal part
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← t.side s y j hj live (fun i => Settings.density D.base (D.event y i) D.H z),mul_sum]
  refine sum_congr rfl fun σ hs => ?_
  rw [test,(mem_filter.mp hs).2.2]; rfl

/-- The equality is unnormalized, including when the joint fibre is empty. -/
theorem setting_gap (t : Switch S) (D : Menu I A) (s y : Word I) :
    (∑ z, |Transport.marginal (t.part D s y t.i) z - Transport.marginal (t.part D s y t.j) z|)/2 =
      ∑ σ ∈ joint S t.Y s y, t.settingPrice D σ := by
  rcases (joint S t.Y s y).eq_empty_or_nonempty with empty|live
  · simp [Transport.marginal,part,empty]
  obtain ⟨σ,hs⟩ := live
  have sz := t.size (y := y) (σ := σ) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.2⟩)
  let v := fun z (i : Sites y t.b) => Settings.density D.base (D.event y i) D.H z
  have const : (∑ σ ∈ joint S t.Y s y, t.settingPrice D σ) = (joint S t.Y s y).card *
      VectorSplit.variation (reference D.base) v t.k (splitWord s y t.b) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    obtain ⟨_,start,vertex⟩ := mem_filter.mp hτ
    unfold settingPrice; rw [start,vertex]
  rw [const,VectorSplit.variation,mul_sum,sum_div]
  refine sum_congr rfl fun z _ => ?_
  have nn : 0 ≤ reference D.base z := by
    cases z with
    | none => norm_num [reference]
    | some a => exact div_nonneg (D.nn a) (by norm_num)
  rw [t.mass_at D s y t.i t.hi ⟨σ,hs⟩,t.mass_at D s y t.j t.hj ⟨σ,hs⟩,← mul_sub,← mul_sub,
    abs_mul,abs_of_nonneg nn,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),VectorSplit.halfGap,sz,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have opp := t.opp
  cases a : S t.i <;> cases b : S t.j <;> simp only [a,b,Bool.false_eq_true,↓reduceIte] at opp ⊢
  · exact (opp rfl).elim
  · rw [abs_sub_comm]; unfold v; ring
  · unfold v; ring
  · exact (opp rfl).elim

end Switch
end
end GeodesicConsensus.Reference
