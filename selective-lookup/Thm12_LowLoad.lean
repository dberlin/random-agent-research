module

public import Wires5

/-! # Theorem 12 converse: deterministic pruning for arbitrary coordinate restrictions

Maximising free coordinates minus three times surviving price simultaneously
kills live medium occurrences and caps the remaining live incidence. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset
open scoped Classical
noncomputable section
variable {b B : ℕ}

lemma restrict_price {J : Type} [Fintype J] (kills : J → Fin B → Fin b → Bool → Prop)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (a : ℕ) (ha : (a : ℝ) + 3 * (∑ e, p e) ≤ B * (b : ℝ)) :
    ∃ π : PA b B, (freeBits π univ).card = a ∧ ∀ i j, π i j = none → load kills p π i j < 1 := by
  let score := fun π : PA b B => ((freeBits π univ).card : ℝ) - 3 * surv kills p π
  obtain ⟨π, -, hmax⟩ := exists_max_image univ score univ_nonempty
  have hload (i : Fin B) (j : Fin b) (hn : π i j = none) : load kills p π i j < 1 := by
    have h (v : Bool) : 3 * killed kills p π i j v ≤ 1 := by
      have he : freeBits (π.set i j v) univ = (freeBits π univ).erase (i,j) := by
        ext z
        by_cases h : z.1 = i ∧ z.2 = j
        · have h' : z = (i,j) := Prod.ext h.1 h.2
          subst z; simp [freeBits,PA.set_apply]
        · have h' : z ≠ (i,j) := fun e => h (Prod.ext_iff.mp e)
          simp [freeBits,PA.set_apply,h,h']
      have hc : ((freeBits (π.set i j v) univ).card : ℝ) + 1 = (freeBits π univ).card := by
        rw [he]; exact_mod_cast card_erase_add_one (show (i,j) ∈ freeBits π univ by simp [freeBits,hn])
      have hm := hmax (π.set i j v) (mem_univ _)
      unfold score at hm
      rw [surv_set kills p hn v] at hm
      linarith
    linarith [h false,h true,load_le_killed kills p hp π i j]
  have hc : a ≤ (freeBits π univ).card := by
    have h := hmax PA.empty (mem_univ _)
    unfold score at h
    rw [surv_empty] at h
    have h0 : (freeBits (PA.empty : PA b B) univ).card = B*b := by simp [freeBits,PA.empty]
    rw [h0,Nat.cast_mul] at h
    exact Nat.cast_le.mp (by linarith [surv_nonneg kills p hp π] : (a : ℝ) ≤ (freeBits π univ).card)
  obtain ⟨S,hs'⟩ := powersetCard_nonempty.mpr hc
  obtain ⟨hS,hs⟩ := mem_powersetCard.mp hs'
  let π' : PA b B := fun i j => if (i,j) ∈ S then none else some ((π i j).getD false)
  have he : freeBits π' univ = S := by ext z; simp [freeBits,π']
  refine ⟨π', by rw [he,hs], fun i j hij => ?_⟩
  have hbit (k : Fin B) (l : Fin b) (h : (k,l) ∈ S) : π k l = none :=
    (mem_filter.mp (hS h)).2.2
  have hsub (e : J) (h : survives kills π' e) : survives kills π e := by
    intro k l v hkl
    have hn : (k,l) ∉ S := fun h' => by rw [hbit k l h'] at hkl; cases hkl
    exact h k l v (by simp [π',hn,hkl])
  have hn : (i,j) ∈ S := by simpa [π'] using hij
  refine lt_of_le_of_lt ?_ (hload i j (hbit i j hn))
  exact sum_le_sum_of_subset_of_nonneg (fun e h => mem_filter.mpr ⟨mem_univ _,
    hsub e (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩) (fun e _ _ => hp e)

variable (C : Circuit b B 5)

lemma light_restriction (lo hi a : ℕ) (D : ℝ) (hD : 0 < D)
    (ha : (a : ℝ) + 3 * (medWires C lo hi + (C.outWires 0 : ℝ) / (b : ℝ)^2 +
      (C.outWires 0 : ℝ) / D) ≤ B * (b : ℝ)) :
    ∃ π : PA b B, (freeBits π univ).card = a ∧
      (∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) ∧
      ((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π univ, e.src = some s).card : ℝ) ≤ a * D := by
  let p := fun e : PinIx C => price4 C lo hi e + if e.src ≠ none then 1 / D else 0
  have hle (e : PinIx C) : price4 C lo hi e ≤ p e := by
    unfold p; exact le_add_of_nonneg_right (by split <;> positivity)
  have hp (e : PinIx C) : 0 ≤ p e := (Wires4.price4_nonneg C lo hi e).trans (hle e)
  have ha' : (a : ℝ) + 3 * (∑ e, p e) ≤ B * (b : ℝ) := by
    unfold p
    rw [sum_add_distrib, ← sum_filter, sum_const, Wires4.card_src, nsmul_eq_mul,mul_one_div]
    linarith [Wires4.sum_price4_le C lo hi]
  obtain ⟨π,hπ,hload⟩ := restrict_price (wireKills C) p hp a ha'
  refine ⟨π,hπ,fun i j h => lt_of_le_of_lt (sum_le_sum (fun e _ => hle e)) (hload i j h),?_⟩
  let incident := fun z : Fin B × Fin b => univ.filter fun e : PinIx C =>
    survives (wireKills C) π e ∧ touches (wireKills C) e z.1 z.2
  have hinc (z : Fin B × Fin b) (hz : z ∈ freeBits π univ) : ((incident z).card : ℝ) ≤ D := by
    have he : ∑ _e ∈ incident z, 1 / D ≤ load (wireKills C) p π z.1 z.2 := by
      refine sum_le_sum fun e h => ?_
      obtain ⟨_,s,hs,_⟩ := (mem_filter.mp h).2.2
      unfold p
      rw [hs]
      simp only [ne_eq,reduceCtorEq,not_false_eq_true,↓reduceIte]
      exact le_add_of_nonneg_left (Wires4.price4_nonneg C lo hi e)
    rw [sum_const, nsmul_eq_mul, mul_one_div] at he
    exact (div_le_one hD).mp (he.trans (hload z.1 z.2 (mem_filter.mp hz).2.2).le)
  have hsub : (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π univ, e.src = some s) ⊆
      (freeBits π univ).biUnion incident := by
    intro e he
    obtain ⟨s,hs,hsrc⟩ := (mem_filter.mp he).2
    obtain ⟨hsv,z,hz,ht⟩ := Wires4.live_wire C π univ hs hsrc
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hsv,ht⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum hinc).trans (by rw [sum_const,nsmul_eq_mul,hπ])

end
end SelectiveLookup.Thm12
