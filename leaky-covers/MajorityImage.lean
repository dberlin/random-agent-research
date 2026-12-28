module

public import Promise
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace LeakyCovers.Promise
open Finset
open scoped Classical
noncomputable section

abbrev Pins := Fin 10
abbrev Signs := Pins → Bool
abbrev Gates (n : ℕ) := Fin (16*n)
abbrev Wiring (n : ℕ) := Gates n → Pins → Fin n

/-- Ten signed data pins and five copies of the header. -/
def gate (h : Bool) (x σ : Signs) : Bool :=
  decide (8 ≤ (univ.filter fun j => (x j ^^ σ j) = true).card + if h then 5 else 0)

variable {n k : ℕ}

def output (a : Wiring n) (σ : Gates n → Signs) (h : Bool) (x : Input (Fin n)) : Input (Gates n) :=
  fun i => gate h (x ∘ a i) (σ i)

def Expands (a : Wiring n) (k : ℕ) : Prop :=
  ∀ S : Finset (Gates n), S.card ≤ k → 8*S.card ≤ (S.biUnion fun i => univ.image (a i)).card

private theorem allocate {a : Wiring n} (ex : Expands a k) (S : Finset (Gates n)) (hs : S.card ≤ k) :
    ∃ j : S × Fin 8 → Pins, Function.Injective (fun z : S × Fin 8 => a z.1 (j z)) := by
  let t := fun z : S × Fin 8 => univ.image (a z.1)
  have hall : ∀ U : Finset (S × Fin 8), U.card ≤ (U.biUnion t).card := by
    intro U
    let V := U.image fun z => z.1.val
    have sub : V ⊆ S := image_subset_iff.mpr fun z _ => z.1.property
    have count : U.card ≤ (V ×ˢ (univ : Finset (Fin 8))).card := by
      apply card_le_card_of_injOn (fun z : S × Fin 8 => (z.1.val,z.2))
      · exact fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
      · intro x _ y _ eq
        exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at count
    apply (count.trans (ex V ((card_le_card sub).trans hs))).trans
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨z,hz,h⟩
  obtain ⟨f,hf,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have pick (z : S × Fin 8) : ∃ j, a z.1 j = f z := by
    obtain ⟨j,_,eq⟩ := mem_image.mp (mem z)
    exact ⟨j,eq⟩
  choose j eq using pick
  refine ⟨j,fun x y h => hf ?_⟩
  rw [← eq,← eq]; exact h

private theorem eight (h b : Bool) (x σ : Signs) (j : Fin 8 → Pins) (inj : Function.Injective j)
    (fix : ∀ r, (x (j r) ^^ σ (j r)) = b) : gate h x σ = b := by
  have lo : 8 ≤ (univ.filter fun p => (x p ^^ σ p) = b).card := by
    have have8 : (univ.image j).card = 8 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    exact have8.ge.trans (card_le_card (image_subset_iff.mpr fun r _ => mem_filter.mpr ⟨mem_univ _,fix r⟩))
  have total := card_filter_add_card_filter_not (s := univ) (fun p => (x p ^^ σ p) = true)
  simp only [card_univ,Fintype.card_fin,Bool.not_eq_true] at total
  unfold gate
  cases b <;> cases h <;> simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega

theorem rich_output {a : Wiring n} (ex : Expands a k) (σ : Gates n → Signs) :
    Rich (output a σ) k := by
  intro S hs z h
  obtain ⟨j,inj⟩ := allocate ex S hs
  let f := fun u : S × Fin 8 => a u.1 (j u)
  let v := fun u : S × Fin 8 => z u.1 ^^ σ u.1 (j u)
  let x := Function.extend f v (fun _ => false)
  refine ⟨x,?_⟩
  intro i hi
  let b : S := ⟨i,hi⟩
  apply eight h (z i) (x ∘ a i) (σ i) (fun r => j (b,r))
  · intro r s eq
    have same : (b,r) = (b,s) := inj (congrArg (a i) eq)
    exact (Prod.mk.inj same).2
  · intro r
    have hf : Function.Injective f := inj
    change (x (f (b,r)) ^^ σ i (j (b,r))) = z i
    rw [show x (f (b,r)) = v (b,r) from hf.extend_apply _ _ _]
    change ((z i ^^ σ i (j (b,r))) ^^ σ i (j (b,r))) = z i
    cases z i <;> cases σ i (j (b,r)) <;> rfl

end
end LeakyCovers.Promise
