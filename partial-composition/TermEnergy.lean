module

public import TermScale

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- The colors outside the selected set are ignored. -/
def colored (T : Cube I → Finset J) (s σ : Cube J) : Promise (Cube I) := fun x =>
  if h : ∃ i, hits (T x) s = {i} then some (σ h.choose) else none

omit [Fintype I] in
lemma colored_unique {T : Cube I → Finset J} {s : Cube J} {x : Cube I} {i : J}
    (h : hits (T x) s = {i}) (σ : Cube J) : colored T s σ x = some (σ i) := by
  have e : ∃ j, hits (T x) s = {j} := ⟨i,h⟩
  rw [colored,dite_eq_left e,singleton_inj.mp (e.choose_spec.symm.trans h)]

def maximum (T : Cube I → Finset J) : ℕ :=
  (univ : Finset (Cube J × Cube J)).sup fun z => bdeg (colored T z.1 z.2)

def mask (T : Cube I → Finset J) (i : J) (x : Cube I) : ℝ := if i ∈ T x then 1 else 0

def coefficient (p : Cube J → Cube I → ℝ) (i : J) (x : Cube I) :=
  ∑ σ, law (1/2) σ * (bit i σ * p σ x)

lemma energy {T : Cube I → Finset J} {w : ℕ}
    (terms : ∀ i, Deg (ordinary I).coord w (mask T i)) (s : Cube J) :
    ∃ q, Deg (ordinary I).coord (w+2*maximum T) q ∧
      (∀ x, 0 ≤ q x) ∧ (∀ x, q x ≤ 1) ∧ (∀ x, T x = ∅ → q x = 0) ∧
      ∀ x, (hits (T x) s).card = 1 → 1/9 ≤ q x := by
  choose p hp using fun σ => optimal (ordinary I) (colored T s σ)
  let q := fun x => ∑ i, mask T i x * (coefficient p i x)^2
  have nonneg (x i) : 0 ≤ mask T i x * (coefficient p i x)^2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold mask
    split <;> norm_num
  have hσ : ∀ σ : Cube J, 0 ≤ law (1/2) σ := positive (by norm_num) (by norm_num)
  refine ⟨q,?_,fun x => sum_nonneg fun i _ => nonneg x i,?_,?_,?_⟩
  · refine Deg.sum _ (fun i x => mask T i x * (coefficient p i x)^2) fun i _ => (terms i).mul ?_
    have d : Deg (ordinary I).coord (maximum T) (coefficient p i) := by
      exact Deg.sum univ (fun σ x => law (1/2) σ * (bit i σ * p σ x)) fun σ _ =>
        (((hp σ).1.mono (le_sup (f:=fun z : Cube J × Cube J => bdeg (colored T z.1 z.2))
          (mem_univ (s,σ)))).smul _).smul _
    exact d.pow 2
  · intro x
    exact color_energy (law (1/2)) (fun σ => p σ x) bit (fun i => mask T i x)
      hσ (mass _) (fun σ => (hp σ).2.1 _) (fun i => by unfold mask; split <;> norm_num) orth
  · intro x hx
    simp [q,mask,hx]
  · intro x hx
    obtain ⟨i,hi⟩ := card_eq_one.mp hx
    have hit : i ∈ T x := (mem_filter.mp (show i ∈ hits (T x) s by rw [hi]; simp)).1
    refine le_trans ?_ (single_le_sum (f:=fun j => mask T j x * (coefficient p j x)^2)
      (fun j _ => nonneg x j) (mem_univ i))
    rw [mask,ite_eq_left hit,one_mul]
    exact isolated_color (law (1/2)) (fun σ => p σ x) (bit i) hσ (mass _)
      (fun σ => (hp σ).2.2 x _ (colored_unique hi σ))

end PartialComposition.Isolation
