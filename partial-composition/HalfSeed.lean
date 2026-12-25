module
public import ParityStage
public import RailIteration
import all RailSeed

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

/-- Keep the selected half on `D` and enable both halves elsewhere. -/
def sheet {N : ℕ} (D : Finset (Group N)) (z : Group N → Bool) : Cube (Group N × Bool) :=
  fun i => decide (i.1 ∉ D ∨ i.2 = z i.1)

private theorem seed_low {N : ℕ} (v : Valid N) (r : SeedIndex N) :
    (reader N (seedPattern v r)).val < 2 := by
  let s := Fin.ofNat (2^labels N) r.1.toNat
  have label : reader N (seedPattern v r) = s :=
    (selectPattern (reader N) s (v.count s) v.le r.2).property
  rw [label]
  exact (Nat.mod_le _ _).trans_lt (Bool.toNat_lt r.1)

/-- A set distinguishing the two low fibers allows all other groups to
    carry both wires without introducing a second matching term. -/
theorem sheet_seed {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (t : ℕ)
    (D : Finset (Group N))
    (unique : ∀ x y : Group N → Bool, (reader N x).val < 2 → (reader N y).val < 2 →
      (∀ j ∈ D, x j = y j) → x = y) :
    ∃ f : Promise (Cube (Group N × Bool)), Nonempty (Rails v [t] f) ∧
      ∀ z : Group N → Bool, (reader N z).val < 2 →
        f (sheet D z) = some (decide ((reader N z).val = 1)) := by
  let input (r : SeedIndex N) := sheet D (seedPattern v r)
  have hits (r : SeedIndex N) : railHit v [t] (seedWire N t) (input r) (seedTerm t r) := by
    rintro ⟨⟨⟩,j⟩
    exact ⟨(j,seedPattern v r j),rfl,by simp [input,sheet]⟩
  have alone (r : SeedIndex N) (d : Choices N [t])
      (hit : railHit v [t] (seedWire N t) (input r) d) : d = seedTerm t r := by
    let q : SeedIndex N := (d.1,(d.2 ()).2.1)
    -- The first half of each competing symbol determines its pattern,
    -- even when the within-half digit was chosen without restriction.
    have matching (j : Group N) :
        keyAt v [t] d ((),j) = seedWire N t (j,seedPattern v q j) ∧
        input r (j,seedPattern v q j) = true := by
      obtain ⟨⟨k,b⟩,eq,on⟩ := hit ((),j)
      have parts : (((d.2 ()).1,()),j,symbol v t (keyAt v [] d.1 ()) (d.2 ()).2 j) =
          (((0 : Fin 1),()),k,(halves t).symm (b,halfStart t)) :=
        (flatten N t 1).injective (Fin.ext eq)
      have jk : j = k := congrArg (fun a => a.2.1) parts
      have bit : seedPattern v q j = b := congrArg Prod.fst
        ((halves t).symm.injective (congrArg (fun a => a.2.2) parts))
      subst k b
      exact ⟨eq,on⟩
    have same := unique _ _ (seed_low v q) (seed_low v r) (fun j hj => by
      simpa [input,sheet,hj] using (matching j).2)
    apply seed_unique large v r d
    rintro ⟨⟨⟩,j⟩
    exact ⟨(j,seedPattern v q j),(matching j).1,by simp [Secret.single,same]⟩
  let f : Promise (Cube (Group N × Bool)) := fun x =>
    if h : ∃ r, input r = x then some h.choose.1 else none
  refine ⟨f,⟨⟨seedWire N t,seedWire_injective N t,?_,?_⟩⟩,?_⟩
  · intro i
    exact (flatten N t 1 ((0,()),i.1,(halves t).symm (i.2,halfStart t))).isLt
  · intro x b hx
    unfold f at hx
    split at hx
    · next h =>
        rw [← h.choose_spec]
        exact ⟨seedTerm t h.choose,hits _,Option.some.inj hx,alone h.choose⟩
    · contradiction
  · intro z low
    let b := decide ((reader N z).val = 1)
    have val : b.toNat = (reader N z).val := by
      by_cases h : (reader N z).val = 1
      · simp [b,h]
      · simp [b,show (reader N z).val = 0 by omega]
    let s := Fin.ofNat (2^labels N) b.toNat
    have label : s = reader N z := Fin.ext (by
      change b.toNat % 2^labels N = (reader N z).val
      rw [val,Nat.mod_eq_of_lt (reader N z).isLt])
    obtain ⟨k,hk⟩ := (selectPattern (reader N) s (v.count s) v.le).surjective ⟨z,label.symm⟩
    let r : SeedIndex N := (b,k)
    have pat : seedPattern v r = z := congrArg Subtype.val hk
    have hr : input r = sheet D z := congrArg (sheet D) pat
    have h : ∃ a, input a = sheet D z := ⟨r,hr⟩
    rw [show f (sheet D z) = some h.choose.1 from dite_eq_left h]
    have hit : railHit v [t] (seedWire N t) (input r) (seedTerm t h.choose) := by
      rw [hr.trans h.choose_spec.symm]
      exact hits _
    exact congrArg (fun c => some (colorAt N [t] c)) (alone r _ hit)

#check sheet_seed
#print axioms sheet_seed
end
end PartialComposition.Secret.Linear.ParityPrice
