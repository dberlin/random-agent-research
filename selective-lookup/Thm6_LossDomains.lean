module

public import Thm6_Cost

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6

open Finset
open scoped Classical

noncomputable section

variable {b B : ℕ}

def gateCount (C : Circuit b B 6) : ℕ := ∑ l ∈ range 5, C.width l

/-- A signed condition records a full address function and the requested answer. -/
def conditions (C : Circuit b B 6) : Finset (((Fin B → Word b) → Bool) × Bool) :=
  ((range 5).biUnion fun l => (range (C.width l)).biUnion fun i =>
    univ.image fun Y : Word b → Bool => fun x => C.vals (Y, x) 6 l i) ×ˢ univ

theorem conditions_card (C : Circuit b B 6) (ht : TwoFunctions C) :
    (conditions C).card ≤ 4 * gateCount C := by
  let F := fun l i => univ.image fun Y : Word b → Bool => fun x => C.vals (Y, x) 6 l i
  have hF : ∀ l ∈ range 5, ∀ i ∈ range (C.width l), (F l i).card ≤ 2 := by
    intro l hl i hi
    obtain ⟨f, g, h⟩ := ht l (mem_range.mp hl) i (mem_range.mp hi)
    have sub : F l i ⊆ {f, g} := by
      intro u hu
      obtain ⟨Y, -, rfl⟩ := mem_image.mp hu
      simpa only [mem_insert, mem_singleton] using h Y
    exact (card_le_card sub).trans (card_le_two)
  unfold conditions gateCount
  rw [card_product, card_univ, Fintype.card_bool]
  have hi : ((range 5).biUnion fun l => (range (C.width l)).biUnion (F l)).card ≤
      ∑ l ∈ range 5, C.width l * 2 := by
    refine card_biUnion_le.trans (sum_le_sum fun l hl => card_biUnion_le.trans ?_)
    simpa using (sum_le_sum (hF l hl))
  rw [← sum_mul] at hi
  change ((range 5).biUnion fun l => (range (C.width l)).biUnion (F l)).card * 2 ≤ _
  omega

/-- All domains, allowing the table and the branch to vary simultaneously. -/
def domains (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h : ℕ) : Finset (Finset (Fin B → Word b)) :=
  univ.filter fun A => ∃ Y ps, ProbesValid C ps ∧ ps.length ≤ h ∧ A = pathDomain C free pin Y ps

theorem domains_nonempty (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) : (domains C free pin h).Nonempty := by
  refine ⟨_, mem_filter.mpr ⟨mem_univ _, (fun _ => false), [], ?_, Nat.zero_le h, rfl⟩⟩
  simp [ProbesValid]

/-- Repetitions and order do not matter to the intersection. -/
theorem domains_card (C : Circuit b B 6) (ht : TwoFunctions C)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ) :
    (domains C free pin h).card ≤ ∑ j ∈ range (h + 1), (4 * gateCount C).choose j := by
  let S := (range (h + 1)).biUnion fun j => (conditions C).powersetCard j
  let D := fun Q : Finset (((Fin B → Word b) → Bool) × Bool) =>
    (cube free pin).filter fun x => ∀ q ∈ Q, q.1 x = q.2
  have sub : domains C free pin h ⊆ S.image D := by
    intro A hA
    obtain ⟨Y, ps, hv, hl, rfl⟩ := (mem_filter.mp hA).2
    let sign := fun p : Probe => ((fun x => C.vals (Y, x) 6 p.1 p.2.1), p.2.2)
    let Q := ps.toFinset.image sign
    have hQ : Q.card ≤ h := card_image_le.trans (ps.toFinset_card_le.trans hl)
    refine mem_image.mpr ⟨Q, mem_biUnion.mpr ⟨Q.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨?_, rfl⟩⟩, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨hl', hi⟩ := hv p (List.mem_toFinset.mp hp)
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨p.1, mem_range.mpr hl', mem_biUnion.mpr
        ⟨p.2.1, mem_range.mpr hi, mem_image.mpr ⟨Y, mem_univ _, rfl⟩⟩⟩, mem_univ _⟩
    · ext x
      simp only [D, Q, pathDomain, mem_filter, forall_mem_image, List.mem_toFinset, sign]
  refine (card_le_card sub).trans (card_image_le.trans (card_biUnion_le.trans ?_))
  refine sum_le_sum fun j _ => ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose j (conditions_card C ht)

private theorem sum_choose_le (n h : ℕ) :
    ∑ j ∈ range (h + 1), n.choose j ≤ (n + 1) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, pow_succ, mul_add, mul_one, add_comm (_ * n)]
    refine Nat.add_le_add ih ((Nat.choose_le_pow n (h + 1)).trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) h)

theorem domains_log_le (C : Circuit b B 6) (ht : TwoFunctions C)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ) :
    Real.log (domains C free pin h).card ≤ h * Real.log (4 * (gateCount C : ℝ) + 1) := by
  have hp : (0 : ℝ) < (domains C free pin h).card := by
    exact_mod_cast (domains_nonempty C free pin h).card_pos
  have hcard := (domains_card C ht free pin h).trans (sum_choose_le _ _)
  have hlog := Real.log_le_log hp (Nat.cast_le.mpr hcard)
  push_cast at hlog
  rwa [Real.log_pow] at hlog

/-- Counting only functions: every selected tree is covered by the product
of the actual domains and the projection to its full predictions. -/
theorem selects_projection (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) (L : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool)))
    (δ : ℝ) (Y : Word b → Bool) (hs : Selects C free pin h L δ Y) :
    Selects C free pin h (domains C free pin h ×ˢ L.image Prod.snd) δ Y := by
  obtain ⟨T, hv, hd, hl, ha⟩ := hs
  refine ⟨T, hv, hd, fun p hp hn => ?_, ha⟩
  obtain ⟨hlen, hval⟩ := PTree.leaves_spec C.width T hv p hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, Y, p.1, hval, hlen.trans hd, rfl⟩,
    mem_image.mpr ⟨_, hl p hp hn, rfl⟩⟩

#print axioms conditions_card
#print axioms domains_card
#print axioms domains_log_le
#print axioms selects_projection

end
end SelectiveLookup.Thm6
