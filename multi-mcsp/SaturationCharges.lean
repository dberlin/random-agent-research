module

public import SaturationScale
public import SaturationSelector

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter Lookup

def extra (B : ℕ) := overhead (columns B) (vertices B) (Fintype.card (CodeBit (vertices B)))
  (aux (vertices B)).card

/-- Both vertex decoders and every actual auxiliary address cost O(m/B).
    The constants absorb dummy entries and the final disjunction. -/
theorem extra_bound {B : ℕ} (hb : 1 ≤ B) (small : digits B + 1 ≤ B) :
    B * extra B ≤ 1024 * columns B := by
  obtain ⟨c,_,auxSize,lo,_⟩ := volume hb
  obtain ⟨_,_,nc,mc⟩ := scales hb
  have nv : Nat.log 2 (vertices B) ≤ 2*B := (Nat.log_le_clog _ _).trans (by omega)
  have d : Fintype.card (CodeBit (vertices B)) ≤ 384*B := by rw [card_codeBit]; omega
  have ep : Fintype.card (CodeBit (vertices B)) + 2*Nat.clog 2 (vertices B) + 6 ≤ 400*B := by omega
  have ap : 2*Nat.clog 2 (columns B) + Fintype.card (CodeBit (vertices B)) + 12 ≤ 410*B := by omega
  have core := Nat.mul_le_mul_left (2*vertices B) ep
  have auxCost := Nat.mul_le_mul auxSize ap
  have cp : 1 ≤ shore B := (Nat.one_le_pow B 2 (by decide)).trans c
  have cb : 1 ≤ shore B * B := Nat.mul_pos cp hb
  have bound : extra B ≤ 1024*1024*shore B*B := by
    unfold extra overhead endpointCost auxiliaryCost
    rw [vertices] at core auxCost ⊢
    nlinarith only [core,auxCost,cb]
  calc
    B * extra B ≤ B * (1024*1024*shore B*B) := Nat.mul_le_mul_left _ bound
    _ = 1024*(shore B*blocks B) := by unfold blocks; ring
    _ ≤ _ := Nat.mul_le_mul_left _ lo

theorem eventual_charges {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, (extra B:ℝ) ≤ ε*columns B ∧ (shore B:ℝ) ≤ ε*columns B := by
  filter_upwards [eventually_gt_atTop 0,negligible 1 zero_lt_one,negligible 1024 hε] with B hb sm big
  have small : digits B + 1 ≤ B := by norm_num at sm; exact_mod_cast sm
  have scale : (1024:ℝ) ≤ ε*B := by norm_num at big; linarith [(Nat.cast_nonneg (α := ℝ) (digits B))]
  have pay (t : ℕ) (bound : B*t ≤ 1024*columns B) : (t:ℝ) ≤ ε * columns B := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by positivity)
    calc
      _ ≤ 1024*(columns B:ℝ) := by exact_mod_cast bound
      _ ≤ (ε*B)*columns B := mul_le_mul_of_nonneg_right scale (by positivity)
      _ = _ := by ring
  exact ⟨pay _ (extra_bound hb small),pay _ ((scales hb).2.1.trans (by omega))⟩

/-- Simultaneous table bound for all descriptor arrays of the given size.
    Its lookup scale is exactly m, not a padded power of two. -/
theorem table_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, CanRead (columns B) (vertices B) ∧
      (lookupPrice (columns B) (vertices B) : ℝ) ≤ (2+ε)*columns B := by
  obtain ⟨N,hN⟩ := binaryLookup_at_length 1 5 (by decide) (half_pos hε)
  filter_upwards [grows.eventually (eventually_ge_atTop N),eventually_gt_atTop 0,
    negligible 3 (half_pos hε),negligible 1 zero_lt_one] with B size hb narrow sm
  have small : digits B + 1 ≤ B := by norm_num at sm; exact_mod_cast sm
  have log := (log_bounds hb).1
  have lp : 0 < logarithm B := lt_of_lt_of_le (by positivity) log
  have w : Fintype.card (WordBit (vertices B)) ≤ 2*B+2*digits B+3 := by
    rw [card_bits]; have := (scales hb).2.2.1; omega
  have cap : (Fintype.card (WordBit (vertices B)):ℝ) ≤ (↑(5:ℕ):ℝ)*Real.logb 2 (columns B) := by
    change _ ≤ _ * logarithm B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (5:ℕ)))
    exact_mod_cast (show Fintype.card (WordBit (vertices B)) ≤ 5*B by omega)
  have use (desc : Descriptor (columns B) (vertices B)) := hN (columns B) size
    (m := columns B) (by simp) cap (Sum.inr : Addr (columns B) → Input (CodeBit (vertices B)) (columns B))
    (word desc)
  refine ⟨fun desc => (use desc).1,?_⟩
  have w' : (Fintype.card (WordBit (vertices B)):ℝ) ≤ 2*(B:ℝ)+2*digits B+3 := by exact_mod_cast w
  have short : (Fintype.card (WordBit (vertices B)):ℝ) ≤ (2+ε/2)*logarithm B := by
    norm_num at narrow
    refine le_trans ?_ (mul_le_mul_of_nonneg_left log (show 0 ≤ 2+ε/2 by positivity))
    linarith [(Nat.cast_nonneg (α := ℝ) (digits B))]
  refine (use (fun _ => none)).2.trans ?_
  have main := mul_le_mul_of_nonneg_left short (Nat.cast_nonneg (α := ℝ) (columns B))
  have ratio : (columns B:ℝ)*Fintype.card (WordBit (vertices B)) / logarithm B ≤
      (2+ε/2)*columns B := by
    rw [div_le_iff₀ lp]
    exact main.trans_eq (by ring)
  unfold logarithm at ratio
  linarith

end Multi.OrderedFamily.Saturation
