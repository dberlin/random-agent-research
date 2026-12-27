module

public import Lemma4Rows
public import Thm2_Live
public import Depth4Core

/-! The finite restriction lemma, with both exceptional events and all wire
charges explicit. The conditional law identity is for arbitrary observables,
not just the correlation of a particular circuit. -/

@[expose] public section
namespace SelectiveLookup.Thin
open Finset Thm2
open Real (exp log)
open scoped Classical BigOperators
noncomputable section
variable {b B d : ℕ}

theorem product_law (F : Finset (Fin B × Fin b)) (X : Addr b B) (u : Addr b B → ℝ) :
    (𝔼 Y ∈ cubeOf F X, u Y) = ∑ Y, drawMass (rowLaw F X) Y * u Y := by
  let c := ∏ i : Fin B, ((2 : ℝ) ^ (univ.filter fun j => (i,j) ∈ F).card)⁻¹
  have h1 : ∀ Y ∈ cubeOf F X, drawMass (rowLaw F X) Y = c := by
    intro Y hY
    rw [mem_cubeOf] at hY
    unfold drawMass c
    exact prod_congr rfl fun i _ => by rw [rowLaw, ite_eq_left (hY i)]
  have h0 : ∀ Y, Y ∉ cubeOf F X → drawMass (rowLaw F X) Y = 0 := by
    intro Y hY
    rw [mem_cubeOf, SameOff] at hY
    push Not at hY
    obtain ⟨i,j,hj,hn⟩ := hY
    unfold drawMass
    refine prod_eq_zero (mem_univ i) ?_
    rw [rowLaw, ite_eq_right (fun h => hn (h j hj))]
  have hc := card_mul_of_drawMass_support _ (rowLaw_sum F X) _ c h1 h0
  have hpos : (0 : ℝ) < (cubeOf F X).card := by
    exact_mod_cast card_pos.mpr (cubeOf_nonempty F X)
  have hinv : ((cubeOf F X).card : ℝ)⁻¹ = c := by
    rw [← one_div, div_eq_iff hpos.ne', mul_comm, hc]
  rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, hinv, mul_sum]
  refine Eq.trans ?_ (sum_subset (subset_univ (cubeOf F X)) (f := fun Y =>
    drawMass (rowLaw F X) Y * u Y) (fun Y _ hY => by rw [h0 Y hY,zero_mul]))
  exact sum_congr rfl fun Y hY => by rw [h1 Y hY]

/-- The transcript is determined by the priced address exposure followed by
all exterior bits. Conditional on it, the table is still uniform and the
rows are independent with their literal laws, including the pinned rows. -/
theorem disintegrate (S : Strategy b B) (r k : ℕ) (u : (Word b → Bool) → Addr b B → ℝ) :
    (𝔼 X, 𝔼 g, u g X) = 𝔼 X, 𝔼 g, ∑ Y,
      drawMass (rowLaw (free S r k X) X) Y * u g Y := by
  rw [expect_classes (fun X => cubeOf (free S r k X) X) (fun X => self_mem_cubeOf _ X)
    (cubeOf_class (consistent S r k)) (fun X => 𝔼 g, u g X)]
  refine expect_congr rfl fun X _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun g _ => product_law _ _ (u g)

def Successful (C : Circuit b B d) (v : PinIx C → ℝ) (r k : ℕ) (X : Addr b B) : Prop :=
  let S := priceStrategy (wireKills C) v
  let π := S.leaf X
  let F := free S r k X
  let live := liveWires C π (rows r k π)
  (freeRows F).card = k ∧
  (∀ a : Word b, ∑ i ∈ freeRows F, rowLaw F X i a ≤ 64 * k / 2 ^ b) ∧
  (∀ i j, (i,j) ∈ F → load (wireKills C) v π i j < 1) ∧
  (∀ e ∈ live, v e < 1) ∧ ∑ e ∈ live, v e ≤ (k : ℝ) * b

theorem finite (C : Circuit b B d) (v : PinIx C → ℝ) (hv : ∀ e, 0 ≤ v e)
    {r k t : ℕ} (hr : r < b) (ht : 2 * t ≤ (r + 1) * B) (hk : 4 * k ≤ B)
    (hsize : (2 : ℝ)^r * log ((2 : ℝ)^b) ≤ 12 * k) :
    ((univ.filter fun X => ¬ Successful C v r k X).card : ℝ) / Fintype.card (Addr b B) ≤
      exp (∑ e, v e) * ((1 + exp (-1)) / 2) ^ t +
        (2 : ℝ)^b * exp (-(B : ℝ) / (4 * 2^r)) := by
  let S := priceStrategy (wireKills C) v
  let U := univ.filter fun X : Addr b B => t ≤ (S.leaf X).count
  let V := univ.filter fun X : Addr b B => ∃ a : Word b, 2 * (B : ℝ) ≤ ∑ i, Zrow r (S.leaf X) i a
  have hu := steps_tail (wireKills C) v hv t
  have hw : (V.card : ℝ) / Fintype.card (Addr b B) ≤
      (2 : ℝ)^b * exp (-(B : ℝ) / (4 * 2^r)) := by
    simpa [V,one_add_one_eq_two] using load_tail S r univ (δ := 1) one_pos le_rfl
  have hsub : (univ.filter fun X => ¬ Successful C v r k X) ⊆ U ∪ V := by
    intro X hX
    by_contra hn
    simp only [U,V,mem_union,mem_filter,mem_univ,true_and] at hn
    push Not at hn
    have hg := rows_good S X ht hk hsize hn.1 (fun a => (hn.2 a).le)
    obtain ⟨hc,ha⟩ := distribution S X hr hg
    have hl := load_leaf_lt (wireKills C) v X
    refine (mem_filter.mp hX).2 ⟨hc,ha,?_,?_,?_⟩
    · exact fun i j hij => hl i j (mem_filter.mp hij).2.2
    · exact fun _ he => price_lt_one C v hv _ _ hl he
    · refine (live_sum_le C v hv _ _ hl).trans ?_
      have hf := Depth4.card_free_le (free S r k X)
      rw [hc] at hf
      exact_mod_cast hf
  have hcard := (card_le_card hsub).trans (card_union_le U V)
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans ?_
  rw [Nat.cast_add,add_div]
  exact add_le_add hu hw

end
end SelectiveLookup.Thin
