import SparsePacking

namespace LocalAcceptance.Sparse
open Finset RestrictionEnvelope
open scoped Classical
noncomputable section
variable {m r w L H d C q : ℕ} {G : Program m} {P : GrowingBudget.Lists m r w}
  {Y : Finset (Cube m)} {f : Fin r → Segment G}

/-- The recursive restriction sampler weights each particular live set,
not the entire shell of that cardinality. -/
theorem sample_masks (θ : ℝ) (l : List (Fin m)) (hl : l.Nodup) (g : Cube m → ℝ) :
    sample θ l g = ∑ F ∈ l.toFinset.powerset, retention θ l.length F.card * g F := by
  induction l generalizing g with
  | nil => simp [sample,retention]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    let U := l.toFinset.powerset
    let add (F : Cube m) := insert i F
    have no (F) (hF : F ∈ U) : i ∉ F := fun h => hi (List.mem_toFinset.mp (mem_powerset.mp hF h))
    have split : (insert i l.toFinset).powerset = U ∪ U.image add := by
      ext F
      rw [mem_powerset,mem_union,mem_image]
      constructor
      · intro hs
        by_cases hm : i ∈ F
        · right
          refine ⟨F.erase i,mem_powerset.mpr ?_,insert_erase hm⟩
          intro j hj
          exact (mem_insert.mp (hs (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
        · exact Or.inl (mem_powerset.mpr fun j hj => (mem_insert.mp (hs hj)).resolve_left
            (fun e => hm (e ▸ hj)))
      · rintro (h|⟨A,hA,rfl⟩)
        · exact (mem_powerset.mp h).trans (subset_insert ..)
        · exact insert_subset_insert i (mem_powerset.mp hA)
    have dis : Disjoint U (U.image add) := by
      apply disjoint_left.mpr
      intro F hF h
      obtain ⟨A,_,rfl⟩ := mem_image.mp h
      exact no _ hF (mem_insert_self ..)
    have inj : Set.InjOn add U := by
      intro F hF A hA e
      simpa [add,no F hF,no A hA] using congrArg (fun Z => erase Z i) e
    rw [sample,ih hn,ih hn,List.toFinset_cons,split,sum_union dis,sum_image inj,
      List.length_cons,mul_sum,mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro F hF
      have hc : F.card ≤ l.length := (card_le_card (mem_powerset.mp hF)).trans_eq
        (List.toFinset_card_of_nodup hn)
      rw [retention,retention,show l.length+1-F.card = l.length-F.card+1 by omega,pow_succ]
      ring
    · apply sum_congr rfl
      intro F hF
      unfold add
      rw [card_insert_of_notMem (no _ hF),retention,retention,Nat.add_sub_add_right,pow_succ]
      ring

theorem sample_layers (θ : ℝ) (g : Cube m → ℝ) :
    sample θ univ.toList g = ∑ M ∈ range (m+1), retention θ m M * ∑ F ∈ live m M, g F := by
  rw [sample_masks θ _ (nodup_toList _),toList_toFinset,length_toList,card_univ,Fintype.card_fin]
  have bounds : Set.MapsTo (fun F : Cube m => F.card) (↑(univ : Cube m).powerset)
      (↑(range (m+1))) := by
    intro F hF
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ F))
  rw [← sum_fiberwise_of_maps_to bounds]
  apply sum_congr rfl
  intro M _
  have he : ((univ : Cube m).powerset.filter fun F => F.card = M) = live m M := by
    ext; simp [mem_live]
  rw [he,mul_sum]
  exact sum_congr rfl fun F hF => by rw [mem_live.mp hF]

def counted (P : GrowingBudget.Lists m r w) (f : Fin r → Segment G)
    (d L H C q : ℕ) (σ : ℕ → Scale) (F : Cube m) :=
  if usable (σ F.card) m d L H C q P.domain.card F.card (colorings G (List.ofFn f)).card then
    successes (σ F.card) f P F else ∅

theorem layer_pairs (dom : P.domain = Y.image (word m)) (f : Fin r → Segment G) (s : Scale) :
    (∑ F ∈ live m s.M, (successes s f P F).card) = richPairs s G (List.ofFn f) Y := by
  unfold successes richPairs
  simp only [card_indicator,dom,sum_image (word m).injective.injOn,Equiv.symm_apply_apply]
  rw [sum_comm]

theorem sample_pairs (dom : P.domain = Y.image (word m)) (f : Fin r → Segment G)
    (d L H C q : ℕ) (σ : ℕ → Scale) (θ : ℝ) :
    sample θ univ.toList (fun F => ((counted P f d L H C q σ F).card:ℝ)) =
      ∑ M ∈ range (m+1), retention θ m M *
        (if usable (σ M) m d L H C q Y.card M (colorings G (List.ofFn f)).card
        then (richPairs (σ M) G (List.ofFn f) Y : ℝ) else 0) := by
  have hc : P.domain.card = Y.card := by rw [dom,card_image_of_injective _ (word m).injective]
  rw [sample_layers]
  apply sum_congr rfl
  intro M _
  apply congrArg (retention θ m M * ·)
  split
  · rename_i h
    rw [← layer_pairs dom,show (σ M).M = M from h.1,Nat.cast_sum]
    apply sum_congr rfl
    intro F hF
    rw [counted,mem_live.mp hF,hc,ite_eq_left h]
  · rename_i h
    apply sum_eq_zero
    intro F hF
    rw [counted,mem_live.mp hF,hc,ite_eq_right h,card_empty,Nat.cast_zero]

#print axioms sample_layers
#print axioms sample_pairs
end
end LocalAcceptance.Sparse
