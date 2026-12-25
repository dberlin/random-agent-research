module
public import TopEndpoint
public import HalfSeed

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section
variable {N : ℕ} {A B : Type} {D J : Finset (Group N)}

/-- The selected half has a full block. Its opposite has the free block.
    Groups outside the parity test have the fixed sheet values. -/
private def orient (D J : Finset (Group N)) (y : Cube ↥J) (x : Cube (↥J × B))
    (i : Group N × Bool) (b : B) :=
  if h : i.1 ∈ J then
    if i.2 = y ⟨i.1,h⟩ then true else x (⟨i.1,h⟩,b)
  else decide (i.1 ∉ D ∨ i.2 = false)

private theorem invisible (x : Cube (↥J × B)) (i : ↥J) (full : ∀ b, x (i,b) = true)
    (y : Cube ↥J) : orient D J (fun j => if j = i then !(y j) else y j) x = orient D J y x := by
  funext a b
  unfold orient
  split
  · next h =>
      by_cases e : (⟨a.1,h⟩ : ↥J) = i
      · simp [e,full]
      · simp [e]
  · rfl

private theorem collapse [Fintype B] [Nonempty B] (sub : J ⊆ D) (x : Cube (↥J × B))
    (broken : ∀ i, ¬ ∀ b, x (i,b) = true) (y : Cube ↥J) :
    (fun i => decide (∀ b, orient D J y x i b = true)) =
      sheet D (fun j => if h : j ∈ J then y ⟨j,h⟩ else false) := by
  funext i
  by_cases h : i.1 ∈ J
  · by_cases e : i.2 = y ⟨i.1,h⟩
    · simp [sheet,orient,h,e]
    · simp [sheet,orient,h,e,sub h,broken]
  · simp [sheet,orient,h]

/-- After fixing the orientations every physical bit is constant or a single
    variable. Both orientations agree when the free block is also full. -/
theorem orient_degree [Fintype A] [Fintype B] [Nonempty B]
    (sub : J ⊆ D) (c : Cube ↥J → Bool)
    (flip : ∀ (y : Cube ↥J) (i : ↥J), c (fun j => if j = i then !(y j) else y j) = !(c y))
    (f : Promise (Cube (Group N × Bool)))
    (legal : ∀ y : Cube ↥J, f (sheet D (fun j => if h : j ∈ J then y ⟨j,h⟩ else false)) = some (c y))
    (g : Promise (Cube A)) (pack : ((Group N × Bool) → B → Bool) → Cube A)
    (wire : ∀ a, ∃ i b, ∀ x, pack x a = x i b)
    (value : ∀ x, g (pack x) = f (fun i => decide (∀ b, x i b = true)))
    {ε : ℝ} (lo : 0 ≤ ε) (hi : ε * ((2:ℝ)^Fintype.card B - 1)^J.card < 1) :
    J.card * Fintype.card B ≤ udeg (ordinary A) g ε := by
  obtain ⟨p,deg,err⟩ := udeg_spec (ordinary A) g lo
  rw [← Fintype.card_coe] at hi ⊢
  by_contra! small
  apply hi.not_ge
  refine Pairs.necessary ?_ small
  refine pin c flip (fun y x => p (pack (orient D J y x))) ?_ ?_ ?_
  · intro y
    let put := fun x : Cube (↥J × B) => pack (orient D J y x)
    have coord (a : A) : Deg (ordinary (↥J × B)).coord 1 (fun x => (ordinary A).coord a (put x)) := by
      obtain ⟨i,b,eq⟩ := wire a
      change Deg _ 1 (fun x => sgn (pack (orient D J y x) a))
      simp only [eq,orient]
      by_cases h : i.1 ∈ J
      · simp only [dite_eq_left h]
        by_cases e : i.2 = y ⟨i.1,h⟩
        · simp only [ite_eq_left e]; exact Deg.constant _
        · simp only [ite_eq_right e]; exact Deg.var (x:=(ordinary (↥J × B)).coord) (⟨i.1,h⟩,b)
      · simp only [dite_eq_right h]; exact Deg.constant _
    have pull := deg.subst put coord
    rwa [mul_one] at pull
  · intro x i full y
    rw [invisible x i full y]
  · intro x broken y
    apply err
    rw [value,collapse sub x broken y,legal]

#check orient_degree
#print axioms orient_degree
end
end PartialComposition.Secret.Linear.ParityPrice
