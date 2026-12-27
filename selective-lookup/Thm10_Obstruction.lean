module

public import FirstBit

/-! The logarithmic gap in the feedback counting bound. Instead of deleting
one parity coordinate, work in the translate of the zero-sum hyperplane.
A missed point gives a family of separating equations, and an independent
column set realizes their values with at most one address per equation. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Module
noncomputable section

private theorem sparse_sum {ι I : Type} [Fintype ι] [Fintype I] {n : ℕ} (hn : n ≤ Fintype.card I)
    (v : ι → Vec (Fin n)) (a : ι) (ha : v a = 0) {z : Vec (Fin n)}
    (hz : z ∈ Submodule.span (ZMod 2) (Set.range v)) :
    ∃ x : I → ι, ∑ i, v (x i) = z := by
  classical
  obtain ⟨κ, b, hb, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) v
  have : Finite κ := Finite.of_injective b hb
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ n := by
    have h := hli.fintype_card_le_finrank
    simpa [Vec, Module.finrank_pi] using h
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, hc'⟩ := hz
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := I) (hc.trans hn)
  let y (j : κ) := if c j = 0 then a else b j
  let x : I → ι := Function.extend e y (fun _ => a)
  refine ⟨x, ?_⟩
  rw [← hc']
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    change ¬∃ j, e j = i at hi
    simp [x, hi, ha]
  · intro j
    rw [show x (e j) = y j from e.injective.extend_apply _ _ _]
    rcases FirstBit.zmod2_cases (c j) with hj | hj <;> simp [y, hj, ha]

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

omit [Fintype ι] in
private theorem odd_difference (a : ι) (x : I → ι) :
    oddVec x - oddVec (fun _ : I => a) =
      ∑ i, (Pi.single (x i) 1 - Pi.single a 1 : Vec ι) := by
  rw [sum_sub_distrib]
  have h (y : I → ι) : oddVec y = ∑ i, (Pi.single (y i) 1 : Vec ι) := by
    funext j
    simp only [oddVec, Finset.card_filter, Nat.cast_sum, Finset.sum_apply, Pi.single_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : y i = j
    · simp [hi]
    · simp [hi, Ne.symm hi]
  rw [h x, h (fun _ => a)]

/-- The linear tests on any point of the translated parity hyperplane can
all be reproduced by one tuple, provided their count fits in the tuple. -/
theorem reproduce (a : ι) {n : ℕ} (hn : n ≤ Fintype.card I)
    (L : Vec ι →ₗ[ZMod 2] Vec (Fin n)) (u : Vec ι) (hu : ∑ j, u j = 0) :
    ∃ x : I → ι, L (oddVec x) = L (u + oddVec (fun _ : I => a)) := by
  let v (j : ι) := (Pi.single j 1 - Pi.single a 1 : Vec ι)
  have hv : ∑ j, u j • v j = u := by
    simp only [v, smul_sub, sum_sub_distrib, ← Finset.sum_smul, hu, zero_smul, sub_zero]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hmem : L u ∈ Submodule.span (ZMod 2) (Set.range (L ∘ v)) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨u, by simpa only [map_sum, map_smul, Function.comp_apply] using congrArg L hv⟩
  obtain ⟨x,hx⟩ := sparse_sum hn (L ∘ v) a (by simp [v]) hmem
  refine ⟨x, ?_⟩
  have h : L (oddVec x - oddVec (fun _ : I => a)) = L u := by
    rw [odd_difference, map_sum]
    exact hx
  rw [map_sub] at h
  rw [map_add, sub_eq_iff_eq_add.mp h]

private theorem cover_whole (a : ι) {n : ℕ} (hn : n ≤ Fintype.card I)
    (F : Fin n → Vec ι × Submodule (ZMod 2) (Vec ι))
    (hc : ∀ x : I → ι, ∃ i, oddVec x - (F i).1 ∈ (F i).2)
    (u : Vec ι) (hu : ∑ j, u j = 0) :
    ∃ i, u + oddVec (fun _ : I => a) - (F i).1 ∈ (F i).2 := by
  by_contra! h
  choose f hf hk using fun i => Submodule.exists_le_ker_of_notMem (h i)
  obtain ⟨x,hx⟩ := reproduce a hn (LinearMap.pi f) u hu
  obtain ⟨i,hi⟩ := hc x
  have he : f i (oddVec x) = f i (u + oddVec (fun _ : I => a)) := congrFun hx i
  have hz : f i (oddVec x - (F i).1) = 0 := hk i hi
  apply hf i
  rwa [map_sub, ← he, ← map_sub]

/-- A cover by no more than B flats covers the full affine parity layer. -/
theorem layer_price [Nonempty ι] {q n : ℕ} (hn : n ≤ Fintype.card I)
    (hc : Covered (Set.range (oddVec : (I → ι) → Vec ι)) q n) :
    2 ^ (Fintype.card ι - 1) ≤ n * 2 ^ q := by
  classical
  obtain ⟨F,hd,hcov⟩ := hc
  let a : ι := Classical.arbitrary ι
  let T : Finset (Vec ι) := {1}
  let W := perp T
  have hdim : finrank (ZMod 2) W = Fintype.card ι - 1 := by
    have h := finrank_perp_add T
    rw [show (T : Set (Vec ι)) = {(1 : Vec ι)} by simp [T],
      finrank_span_singleton (one_ne_zero : (1 : Vec ι) ≠ 0)] at h
    unfold W
    omega
  have he (u : W) : ∃ i, (u : Vec ι) + oddVec (fun _ : I => a) - (F i).1 ∈ (F i).2 := by
    apply cover_whole a hn F (fun x => hcov _ ⟨x,rfl⟩)
    simpa [dotProduct] using (mem_perp.mp u.2) 1 (by simp [T])
  choose i hi using he
  let y (u : W) : Σ j, (F j).2 := ⟨i u, ⟨_, hi u⟩⟩
  have hy : Function.Injective y := by
    intro u v h
    have h' := congrArg (fun t : Σ j, (F j).2 => (t.2 : Vec ι) + (F t.1).1) h
    have hv : (u : Vec ι) + oddVec (fun _ : I => a) =
        (v : Vec ι) + oddVec (fun _ : I => a) := by
      simpa only [y, sub_add_cancel] using h'
    exact Subtype.ext (add_right_cancel hv)
  let _ : Fintype W := Fintype.ofFinite _
  let _ : ∀ j, Fintype (F j).2 := fun _ => Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective y hy
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, hdim, Fintype.card_sigma] at hcard
  refine hcard.trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2 ^ q := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      exact Nat.pow_le_pow_right (by decide) (hd j)
    _ = n * 2 ^ q := by simp

/-- Theorem 10, counting obstruction, without a sparsity or scaling assumption. -/
theorem affineCover_lower [Nonempty ι] (I : Type) [Fintype I] (q : ℕ) :
    min (Fintype.card I + 1) (2 ^ (Fintype.card ι - 1 - q)) ≤
      affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q := by
  classical
  let S := Set.range (oddVec : (I → ι) → Vec ι)
  have hne : {n | Covered S q n}.Nonempty := by
    let e := Fintype.equivFin (Vec ι)
    exact ⟨_, fun i => (e.symm i, ⊥), fun i => by simp, fun s _ => ⟨e s, by simp⟩⟩
  have hc : Covered S q (affineCover S q) := Nat.sInf_mem hne
  by_cases hb : affineCover S q ≤ Fintype.card I
  · apply min_le_of_right_le
    by_cases hq : q ≤ Fintype.card ι - 1
    · have h := layer_price hb hc
      rw [← Nat.sub_add_cancel hq, pow_add] at h
      exact Nat.le_of_mul_le_mul_right h (by positivity)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hq), pow_zero]
      obtain ⟨F,_,hcov⟩ := hc
      obtain ⟨i,_⟩ := hcov _ ⟨fun _ => Classical.arbitrary ι, rfl⟩
      exact i.pos
  · exact min_le_of_left_le (Nat.lt_of_not_ge hb)

end
end SelectiveLookup.Feedback
