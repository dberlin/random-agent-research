module

public import RankCorrections

@[expose] public section
noncomputable section
namespace PartitionRank.Directions
open Classical Finset

variable {I J X R F : Type*} [CommRing R] [Field F]
variable (d : Directions I X R)

private theorem frozen (i : I) (a : X) (c : R) (hc : d.D i a c = 0)
    (s : Finset J) (l : J → R) (hl : ∀ j ∈ s, d.D i a (l j) = 0) :
    d.D i a (c * ∏ j ∈ s, l j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert j s hj ih =>
    rw [prod_insert hj,mul_left_comm,d.mul,hl j (mem_insert_self _ _),
      ih (fun t ht => hl t (mem_insert_of_mem ht)),mul_zero,zero_mul,add_zero]

/-- Taking each partial once extracts precisely the product of the matching
linear coefficients. Constants and the centers of the affine forms drop out. -/
theorem extract [DecidableEq J] (π : J → I) (l : J → X → R)
    (hl : ∀ i a j b, d.D (π i) a (l j b) = if i = j ∧ a = b then 1 else 0)
    (s : List J) (hs : s.Nodup) (x : I → X) (y : J → X)
    (c : R) (hc : ∀ i a, d.D (π i) a c = 0) :
    d.mixed (s.map π) x (c * ∏ j ∈ s.toFinset, l j (y j)) =
      if ∀ i ∈ s, x (π i) = y i then c else 0 := by
  induction s with
  | nil => simp [mixed]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    have fr := d.frozen (π i) (x (π i)) c (hc _ _) s.toFinset (fun j => l j (y j))
      (fun j hj => by
        have ne : i ≠ j := fun e => hi (e.symm ▸ List.mem_toFinset.mp hj)
        simp [hl,ne])
    rw [List.toFinset_cons,prod_insert (by simpa using hi),mul_left_comm,List.map_cons,
      mixed,d.mul,fr,mul_zero,add_zero,hl]
    by_cases he : x (π i) = y i
    · simp [he,ih hs]
    · simp [he,d.mixed_zero]

/-- A label-specific partial derivative is used, so this recovers *entries*
of the array, with no factorial even over a field of small characteristic. -/
theorem extract_sum [Fintype J] [DecidableEq J] [Fintype X] (π : J → I) (l : J → X → R)
    (hl : ∀ i a j b, d.D (π i) a (l j b) = if i = j ∧ a = b then 1 else 0)
    (s : List J) (hs : s.Nodup) (all : ∀ i, i ∈ s) (x : I → X)
    (w : (J → X) → R) (hw : ∀ y i a, d.D (π i) a (w y) = 0) :
    d.mixed (s.map π) x (∑ y, w y * ∏ j, l j (y j)) = w (x ∘ π) := by
  have hu : s.toFinset = univ := by ext j; simp [all]
  have e (y : J → X) : d.mixed (s.map π) x (w y * ∏ j, l j (y j)) =
      if x ∘ π = y then w y else 0 := by
    have test : (∀ i ∈ s, x (π i) = y i) ↔ x ∘ π = y := by
      constructor
      · intro h; exact funext fun i => h i (all i)
      · intro h i _; exact congrFun h i
    simpa only [hu,test] using d.extract π l hl s hs x y (w y) (hw y)
  rw [d.mixed_sum]
  simp only [e,sum_ite_eq,mem_univ,↓reduceIte]

end PartitionRank.Directions
end
