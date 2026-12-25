module
public import SweepColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic
open Finset PrefixRank OrderedFiber

/-- A representative of the requested fibre in each high-bit block is
    necessarily the representative at that rank in the ordered bucket. -/
theorem ordered {N : ℕ} (v : Valid N) (s : Label N) (g : ℕ → ℕ)
    (bounds : ∀ r < 2^(groups N-labels N), g r < 2^groups N)
    (read : ∀ r < 2^(groups N-labels N), sample N (g r) = s)
    (high : ∀ r < 2^(groups N-labels N), g r / 2^labels N = r)
    (r : ℕ) (hr : r < 2^(groups N-labels N)) : g r = bucket v s.val r := by
  let n := 2^(groups N-labels N)
  let V := univ.filter fun i : Fin (2^groups N) => reader N (word (groups N) i) = s
  have size : V.card = n := by
    let map : V ≃ {b // reader N b = s} := Equiv.subtypeEquiv (word (groups N)) (fun _ => by simp [V])
    rw [← Fintype.card_coe, Fintype.card_congr map]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^labels N)
      ((v.count s).trans (Nat.pow_sub_mul_pow 2 v.le).symm)
  let f : Fin n → Fin (2^groups N) := fun i => ⟨g i.val, bounds i.val i.isLt⟩
  have mem (i : Fin n) : f i ∈ V := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have p := read i.val i.isLt
    change reader N (word (groups N) (Fin.ofNat _ (f i).val)) = s at p
    rwa [Fin.ofNat_val_eq_self] at p
  have inc : StrictMono f := by
    intro i j hij
    by_contra! h
    have le : g j.val / 2^labels N ≤ g i.val / 2^labels N := Nat.div_le_div_right h
    rw [high j.val j.isLt, high i.val i.isLt] at le
    exact (not_le_of_gt hij) le
  have eq := orderEmbOfFin_unique size mem inc
  let a : Fin n := ⟨r,hr⟩
  change (f a).val = _
  rw [eq]
  unfold bucket
  dsimp only
  rw [Fin.ofNat_val_eq_self s, show Fin.ofNat (2^(groups N-labels N)) r = a from Fin.ofNat_val_eq_self a]
  change _ = ((word (groups N)).symm (word (groups N) (V.orderIsoOfFin size a).val)).val
  rw [Equiv.symm_apply_apply]
  rfl

#check ordered
#print axioms ordered
end PartialComposition.Secret.Linear.Systematic
