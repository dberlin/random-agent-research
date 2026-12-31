module

public import SeedCount

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {w m : ℕ}

theorem print_with {K : Type} [_root_.Field K] [Fintype K] (fieldSize : Fintype.card K = 2^m)
    (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J) (hw : ∀ i, (F i).card ≤ w)
    (hm : m = levels (Fintype.card J)) : Output F w m := by
  have fit : Fintype.card J ≤ 2^m := by
    rw [hm]
    have e : 2*Fintype.card J ≤ 2^levels (Fintype.card J) := Nat.le_pow_clog (by decide) _
    omega
  obtain ⟨a⟩ : Nonempty (J ↪ K) := Function.Embedding.nonempty_of_card_le (fit.trans_eq fieldSize.symm)
  let order : K ≃ Fin (2^m) := Fintype.equivOfCardEq (fieldSize.trans (Fintype.card_fin _).symm)
  obtain ⟨A⟩ : Nonempty (J ↪ Finset (Fin m)) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_finset,Fintype.card_fin]; exact fit)
  obtain ⟨code⟩ := code_exists fieldSize
  exact ⟨Entry (selected a order),inferInstance,seedTerm F (selected a order) code,
    fun e => colorsAt A e.val.1 e.val.2,entry_count _ code hm hj,width hw _ code,
    seeded_transfer F hj hw hm a order A code⟩

/-- Unconditional finite seeded form of the transfer. A lower bound on
    the DNF's ordinary approximation degree therefore forces one on this
    explicit conjunction-list problem, not just on a chosen restriction. -/
theorem printed (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J)
    (hw : ∀ i, (F i).card ≤ w) : Output F w (levels (Fintype.card J)) := by
  let m := levels (Fintype.card J)
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField 2 m) = 2^m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (levels_pos hj).ne'
  exact print_with h F hj hw rfl

end PartialComposition.Isolation.Seed
