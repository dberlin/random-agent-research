module

public import JointBinary
public import JointRealize

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.TwoCuts
open Classical Module Submodule JointKernel
local notation "K" => ZMod 2

private theorem no_single {X : Fin 3 → Type} {m : ℕ} {T : (∀ i, X i) → K}
    (d : Supplied family T m) (pat : ∀ i, d.pat i = isolate 2)
    (p : Fin 3) (hp : p ≠ 2) (base : ∀ i, X i) :
    span K (Set.range (d.singles p base)) = ⊥ := by
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨⟨i,h⟩,rfl⟩
  unfold Supplied.single at h
  rw [pat, pair_parts, show (fun a b : Fin 3 => propDecidable (a = b)) = instDecidableEqFin 3 from
    Subsingleton.elim _ _] at h
  have absent : ∀ j : Fin 3, j ≠ 2 → ({j} : Finset (Fin 3)) ∉
      ({{0,1}, (Finset.univ.erase 0).erase 1} : Finset (Finset (Fin 3))) := by decide
  exact (absent p hp (by rw [h]; simp)).elim

/-- The lower example on a supplied list, with the actual quotient kernels.
The rank is exact, not just a lower bound on the number of competing terms. -/
def Attains (m e : ℕ) (s : Fin 3 → ℕ) : Prop :=
  let X := fun i => Fin (s i)
  ∃ (T : (∀ i, X i) → K) (d : Supplied family T m),
    Nonempty (∀ i, X i) ∧ (∀ i, d.pat i = isolate 2) ∧
    rank available T = m - min e (m-1) ∧
    ∀ (base : ∀ i, X i),
      finrank K (span K (Set.range (d.pairs 0 1 base))) = m ∧
      ∀ (P : Module.End K (X 0 → K)) (Q : Module.End K (X 1 → K)),
        LinearMap.ker P = span K (Set.range (d.singles 0 base)) →
        LinearMap.ker Q = span K (Set.range (d.singles 1 base)) →
        let W := span K (Set.range (strip P Q ∘ d.pairs 0 1 base))
        HasTests W 0 (groundCount m e) ∧ ∀ t, HasTests W 0 t → groundCount m e ≤ t

private theorem assemble (m e : ℕ) (s : Fin 3 → ℕ) (base : ∀ i, Fin (s i))
    (z : Fin m ↪ Fin (s 2)) (size : m = 0 ∨ s 0 ≤ m - min e (m-1))
    (W : Submodule K (Fin (s 0) → Fin (s 1) → K)) (dim : finrank K W = m)
    (price : ∀ U : Submodule K (Fin (s 0) → K),
      finrank K (W ⊓ cylinders U ⊥ : Submodule K (Fin (s 0) → Fin (s 1) → K)) ≤
        finrank K U + min e (m-1))
    (upper : HasTests W 0 (groundCount m e)) (lower : ∀ t, HasTests W 0 t → groundCount m e ≤ t) :
    Attains m e s := by
  let X := fun i => Fin (s i)
  let b := finBasisOfFinrankEq K W dim
  let v (i : Fin m) := (b i).val
  have same : span K (Set.range v) = W := by
    change span K (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
  obtain ⟨g,d,rows,pat,pairs⟩ := basis_list (X := X) z v
  rw [same] at rows
  refine ⟨_,d,⟨base⟩,pat,?_,?_⟩
  · have near := (price_iff (X := X) base g (min e (m-1))).mpr (by rw [rows]; exact price)
    rw [rows,dim] at near
    have up := singleton_upper (X := X) g
    change rank available (table (X := X) g) ≤ Fintype.card (Fin (s 0)) at up
    rw [Fintype.card_fin] at up
    have paid := rank_le available (admits_iff_supplied.mpr ⟨d⟩)
    omega
  intro x
  refine ⟨by rw [pairs,same,dim],?_⟩
  intro P Q hp hq
  rw [no_single d pat 0 (by decide) x] at hp
  rw [no_single d pat 1 (by decide) x] at hq
  dsimp only
  rw [Set.range_comp, ← map_span, pairs, same]
  exact ⟨(strip_tests W P Q hp hq _).mpr upper, fun t ht => lower t ((strip_tests W P Q hp hq t).mp ht)⟩

private theorem cap_count (m e : ℕ) (pos : 0 < m) :
    groundCount m (min e (m-1)) = groundCount m e := by
  by_cases h : e ≤ m-1
  · rw [min_eq_left h]
  rw [min_eq_right (by omega : m-1 ≤ e)]
  unfold groundCount
  rw [ite_eq_right (by omega : ¬m ≤ m-1), ite_eq_left (by omega : m ≤ e),
    Nat.sub_add_cancel pos, show m - (m-1) = 1 by omega, Nat.add_sub_cancel, Nat.log_pow (by decide)]

/-- Matching supplied lists over the binary field for every dimension and
slack, even when the input and output coordinates must all be nonempty. -/
theorem binary_list_sharp (m e : ℕ) : ∃ s, Attains m e s := by
  by_cases hm : m = 0
  · subst m
    let s : Fin 3 → ℕ := fun _ => 1
    refine ⟨s,assemble 0 e s (fun _ => 0) ⟨Fin.elim0,fun i => Fin.elim0 i⟩ (.inl rfl) ⊥
      (finrank_bot _ _) (by intro U; rw [bot_inf_eq, finrank_bot]; exact Nat.zero_le _) ?_ ?_⟩
    · exact ⟨Fin.elim0,fun _ => 0,fun M h _ _ => h⟩
    · intro t _
      simp [groundCount]
  have pos := Nat.pos_of_ne_zero hm
  have ex := binary_ground_sharp m (min e (m-1))
  dsimp only at ex
  rw [cap_count m e pos] at ex
  obtain ⟨a,W,ha,hk,dim,price,upper,lower⟩ := ex
  let s : Fin 3 → ℕ := fun i => if i = 0 then a else if i = 1 then groundCount m e else m
  have nonempty (i) : 0 < s i := by
    unfold s
    split
    · omega
    split
    · exact hk pos
    · exact pos
  exact ⟨s,assemble m e s (fun i => ⟨0,nonempty i⟩) (Function.Embedding.refl _)
    (.inr (by change a ≤ m - min e (m-1); omega)) W dim price upper lower⟩

#check Attains
#print Attains
#check binary_list_sharp
#print axioms binary_list_sharp
end SliceCore.Block.Rectangular.TwoCuts
