module

public import JointTensor

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical

variable {A F : Type} [Field F] [Fintype A] {X : A → Type} {R : Set (Pattern A)} {p q : A}

def PairShape (p q : A) (P : Pattern A) : Prop :=
  P.parts = {{p, q}, (Finset.univ.erase p).erase q} ∨
    P.parts = {{p}, {q}, (Finset.univ.erase p).erase q}

def pairGen (p q : A) (P : Pattern A) (f : Finset A → (∀ i, X i) → F)
    (x₀ : ∀ i, X i) (a : X p) (b : X q) : F :=
  ∏ B ∈ P.parts.erase ((Finset.univ.erase p).erase q),
    f B (Function.update (Function.update x₀ p a) q b)

def singleGen (p : A) (f : Finset A → (∀ i, X i) → F) (x₀ : ∀ i, X i) (a : X p) : F :=
  f {p} (Function.update x₀ p a)

theorem extract_pair (ne : p ≠ q) (P : Pattern A) (ok : P ∈ R) (shape : PairShape p q P)
    (f : Finset A → (∀ i, X i) → F)
    (dep : ∀ B ∈ P.parts, ∀ x y, (∀ i ∈ B, x i = y i) → f B x = f B y)
    (x₀ : ∀ i, X i) :
    PairForm R p q (pairGen p q P f x₀) ∧
      ∃ c : (∀ i, X i) → F, (∀ x y, (∀ i, i ≠ p → i ≠ q → x i = y i) → c x = c y) ∧
        ∀ x, (∏ B ∈ P.parts, f B x) = pairGen p q P f x₀ (x p) (x q) * c x := by
  let S := (Finset.univ.erase p).erase q
  change P.parts = {{p, q}, S} ∨ P.parts = {{p}, {q}, S} at shape
  constructor
  · rcases shape with h | h
    · exact Or.inl ⟨P, ok, h⟩
    refine Or.inr ⟨⟨P, ok, h⟩, singleGen p f x₀, singleGen q f x₀, ?_⟩
    intro a b
    have dp : ({p} : Finset A) ≠ S := fun e => (show p ∉ S by simp [S]) (by rw [← e]; simp)
    have dq : ({q} : Finset A) ≠ S := fun e => (show q ∉ S by simp [S]) (by rw [← e]; simp)
    have erase : P.parts.erase S = {{p}, {q}} := by
      rw [h, Finset.erase_insert_of_ne dp, Finset.erase_insert_of_ne dq]
      simp
    unfold pairGen singleGen
    rw [erase, Finset.prod_insert (by simp [ne]), Finset.prod_singleton]
    congr 1
    · apply dep _ (by simp [h])
      simp [ne]
    · apply dep _ (by simp [h])
      simp
  · have hs : S ∈ P.parts := by rcases shape with h | h <;> simp [h]
    refine ⟨f S, ?_, ?_⟩
    · intro x y same
      apply dep S hs
      intro i hi
      simp only [S, Finset.mem_erase] at hi
      exact same i hi.2.1 hi.1
    · intro x
      rw [← Finset.prod_erase_mul _ (fun B => f B x) hs]
      apply congrArg (· * f S x)
      apply Finset.prod_congr rfl
      intro B hB
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hB
      apply dep B hm
      intro i hi
      have axes : i = p ∨ i = q := by
        rcases shape with h | h <;>
          simp only [h, Finset.mem_insert, Finset.mem_singleton, hne, or_false] at hm
        · simpa [hm] using hi
        · rcases hm with rfl | rfl <;> simp_all only [Finset.mem_singleton, true_or, or_true]
      rcases axes with rfl | rfl <;> simp [ne]

theorem extract_single (p : A) (P : Pattern A) (shape : P.parts = {{p}, Finset.univ.erase p})
    (f : Finset A → (∀ i, X i) → F)
    (dep : ∀ B ∈ P.parts, ∀ x y, (∀ i ∈ B, x i = y i) → f B x = f B y)
    (x₀ : ∀ i, X i) :
    ∃ c : (∀ i, X i) → F, (∀ x y, (∀ i, i ≠ p → x i = y i) → c x = c y) ∧
      ∀ x, (∏ B ∈ P.parts, f B x) = singleGen p f x₀ (x p) * c x := by
  let S := Finset.univ.erase p
  change P.parts = {{p}, S} at shape
  refine ⟨f S, ?_, ?_⟩
  · intro x y same
    exact dep S (by simp [shape]) x y fun i hi => same i (Finset.mem_erase.mp hi).1
  · intro x
    have d : ({p} : Finset A) ≠ S := fun e => (show p ∉ S by simp [S]) (by rw [← e]; simp)
    rw [shape, Finset.prod_insert (by simp [d]), Finset.prod_singleton]
    exact congrArg (· * f S x) (dep {p} (by simp [shape]) x (Function.update x₀ p (x p)) (by simp))

#check extract_pair
#print axioms extract_pair
#check extract_single
#print axioms extract_single
end SliceCore.Block.Rectangular
