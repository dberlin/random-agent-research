module

public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {A F : Type} [Field F] [Fintype A] {X : A → Type}

/-- A retained pair can be one block, or two singleton blocks when its generator splits. -/
def PairForm (R : Set (Pattern A)) (p q : A) (g : X p → X q → F) : Prop :=
  (∃ P ∈ R, P.parts = {{p, q}, (Finset.univ.erase p).erase q}) ∨
    ((∃ P ∈ R, P.parts = {{p}, {q}, (Finset.univ.erase p).erase q}) ∧
      ∃ a : X p → F, ∃ b : X q → F, ∀ x y, g x y = a x * b y)

/-- Replacing the coefficient on the remaining axes preserves the one-term cost. -/
theorem admits_pair {R : Set (Pattern A)} (p q : A) (ne : p ≠ q) (g : X p → X q → F)
    (form : PairForm R p q g) (c : (∀ i, X i) → F)
    (dep : ∀ x y, (∀ i, i ≠ p → i ≠ q → x i = y i) → c x = c y) :
    Admits R (fun x => g (x p) (x q) * c x) 1 := by
  let S := (Finset.univ.erase p).erase q
  have hp : p ∉ S := by simp [S]
  have hq : q ∉ S := by simp [S]
  have rest : ∀ x y, (∀ i ∈ S, x i = y i) → c x = c y := by
    intro x y same
    exact dep x y fun i ip iq => same i (by simp [S, ip, iq])
  rcases form with ⟨P, hP, parts⟩ | ⟨⟨P, hP, parts⟩, a, b, split_g⟩
  · change P.parts = {{p, q}, S} at parts
    let f (B : Finset A) (x : ∀ i, X i) := if p ∈ B then g (x p) (x q) else c x
    refine ⟨fun _ => P, fun _ => hP, fun _ => f, ?_, ?_⟩
    · intro _ B hB x y same
      simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · simp [f, same p (by simp), same q (by simp)]
      · simp [f, hp, rest x y same]
    · intro x
      have d : ({p, q} : Finset A) ≠ S := fun e => hp (by rw [← e]; simp)
      simp [parts, d, f, hp]
  · change P.parts = {{p}, {q}, S} at parts
    let f (B : Finset A) (x : ∀ i, X i) :=
      if p ∈ B then a (x p) else if q ∈ B then b (x q) else c x
    refine ⟨fun _ => P, fun _ => hP, fun _ => f, ?_, ?_⟩
    · intro _ B hB x y same
      simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · simp [f, same p (by simp)]
      · simp [f, ne, same q (by simp)]
      · simp [f, hp, hq, rest x y same]
    · intro x
      have dp : ({p} : Finset A) ≠ S := fun e => hp (by rw [← e]; simp)
      have dq : ({q} : Finset A) ≠ S := fun e => hq (by rw [← e]; simp)
      simp [parts, dp, dq, ne, f, hp, hq, split_g, mul_assoc]

#check PairForm
#check admits_pair
#print axioms admits_pair
end SliceCore.Block.Rectangular
