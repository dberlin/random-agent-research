module
public import LinkedFirstStep
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild
variable {I P F K : Type} {X Y Z : I → Type} {A : Finset I} {d : I} {n t r : ℕ}
  [Fintype I] [Field F] [Fintype K] {m : K → Cut I} {v : K → (∀ i, X i) → F}

theorem gen_point (k : K) (early : (m k).fixed ⊆ A) {x : ∀ i, X i}
    (eq : v k = point (m k).fixed F x) : Gen m v (point A F x) := by
  have dep : Dep (m k).rest (point (A \ (m k).fixed) F x) := fun y z h =>
    dep_point _ _ _ _ fun i hi => h i (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)
  have gen := Gen.single (c := m) (g := v) k dep
  convert gen using 1
  funext y
  have iff : (∀ i ∈ A, y i = x i) ↔ (∀ i ∈ (m k).fixed, y i = x i) ∧
      ∀ i ∈ A \ (m k).fixed, y i = x i := by
    refine ⟨fun h => ⟨fun i hi => h i (early hi),fun i hi => h i (mem_sdiff.mp hi).1⟩,?_⟩
    rintro ⟨u,w⟩ i hi
    by_cases b : i ∈ (m k).fixed
    · exact u i b
    · exact w i (mem_sdiff.mpr ⟨hi,b⟩)
  simp only [eq,point,iff,ite_and,ite_mul,one_mul,zero_mul]

variable [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]
  {e : ∀ i, Y i → X i} {a : ∀ i, Z i → X i} {letter : Fin (t*r+1) ↪ X d}
  {L : Fin n → Cut I} {R : P → (∀ i, Y i) → F}

/-- A marker generator can be multiplied arbitrarily: both sector views still
vanish, so adding these slots cannot destroy the separating witness. -/
theorem LinkedOn.adjoin (h : LinkedOn A R e a letter L) (dv : Fixed m v)
    (off : ∀ k z y, v k (viewAt e (letter z) y) = 0)
    (off' : ∀ k z y, v k (viewAt a (letter z) y) = 0) (s : P × Fin (t*r+1)) :
    ∃ g, Fixed (Sum.elim L m) g ∧ (∀ p, p ≠ s → Gen (Sum.elim L m) g (rows A R e letter p)) ∧
      (∀ f, Gen m v f → Gen (Sum.elim L m) g f) ∧ ¬ Gen (Sum.elim L m) g (rows A R e letter s) := by
  obtain ⟨g,_,φ,dg,other,kill,one,zero,_⟩ := h s
  refine ⟨Sum.elim g v,?_,fun p ne => (other p ne).left m v,fun _ f => f.right L g,?_⟩
  · rintro (i|i)
    · exact dg i
    · exact dv i
  · rintro ⟨u,du,eq⟩
    have vanish {W : I → Type} (f : ∀ i, W i → X i) (hf : ∀ k y, v k (viewAt f (letter s.2) y) = 0) :
        restrictAt f (letter s.2) (eval v fun k => u (.inr k)) = 0 := by
      funext y
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left (hf k y) _
    rw [eq,eval_split,map_add,kill _ (fun i => du (.inl i)),
      zero _ (vanish e (fun k => off k _)) (vanish a (fun k => off' k _)),zero_add] at one
    exact zero_ne_one one

#check gen_point
#print axioms gen_point
#check LinkedOn.adjoin
#print axioms LinkedOn.adjoin
end SliceCore.Block.Joint.TwoList.Linked
