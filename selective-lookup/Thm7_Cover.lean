module

public import Thm7_FracSharp
public import Thm7_Entropy

/-! # Exact-size covers and the entropy bound for fractional sharpness -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Thm7 Finset
open scoped Classical

/-- Every tuple lies in a member of the family, with each member padded to
exactly floor(α M) distinct labels. -/
theorem theorem7Cover (η α c₀ : ℝ) (hη : 0 < η) (hη1 : η < 1) (hα : 0 < α) (hc₀ : 0 < c₀) :
    ∃ cs > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B →
      (B : ℝ) * b / 2 ^ b + α ≤ 1 - η →
      ∃ C : Finset (Finset (Word b)), (C.card : ℝ) ≤ Real.exp (cs * B) ∧
        (∀ S ∈ C, S.card = ⌊α * 2^b⌋₊) ∧
        ∀ X : Fin B → Word b, ∃ S ∈ C, ∀ i, X i ∈ S := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 / α + 1) * Real.log 2, by positivity, ⌈2 / α⌉₊ + 1, ?_⟩
  intro b hb B hB1 hB2
  have hb1 : 1 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hαb : 2 ≤ α * b := by
    have h1 : 2 / α ≤ (⌈2 / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / α⌉₊ : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have h3 : 2 / α ≤ b := by linarith
    rwa [div_le_iff₀ hα, mul_comm] at h3
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
  have hB1' : 1 ≤ B := by exact_mod_cast (show 0 < B by exact_mod_cast hBpos)
  -- `B b ≤ (1 - η - α) M`
  have hBb : (B : ℝ) * b ≤ (1 - η - α) * 2 ^ b := by
    have h := hB2
    rw [← le_sub_iff_add_le, div_le_iff₀ hM] at h
    linarith
  set x : ℝ := α * 2 ^ b / B with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ hBpos]
    have : (B : ℝ) * b ≤ 2 ^ b := by nlinarith
    nlinarith
  set s : ℕ := ⌊x⌋₊ with hsdef
  have hsx : (s : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxs : x / 2 ≤ s := by
    have := Nat.lt_floor_add_one x
    linarith
  have hs : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  set m : ℕ := (2 ^ b - 1) / s + 1 with hm
  have htarget : ⌊α * 2^b⌋₊ ≤ (univ : Finset (Word b)).card := by
    have ha : α ≤ 1 := by linarith only [hB2, hη, show 0 ≤ (B : ℝ) * b / 2^b by positivity]
    have h : (⌊α * 2^b⌋₊ : ℝ) ≤ 2^b :=
      (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) ha)
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast h
  have hex (w : ℤ) : ∃ S : Finset (Word b), sset b B s w ⊆ S ∧ S ⊆ univ ∧ S.card = ⌊α * 2^b⌋₊ := by
    have hsmall : (sset b B s w).card ≤ ⌊α * 2^b⌋₊ := by
      refine (card_sset_le s hs w).trans (Nat.le_floor ?_)
      push_cast
      exact (mul_le_mul_of_nonneg_left hsx hBpos.le).trans (le_of_eq (by rw [hx]; field_simp))
    exact exists_subsuperset_card_eq (subset_univ _) hsmall htarget
  choose S hS using hex
  refine ⟨(range (2^m)).image (fun k : ℕ => S k), ?_, ?_, ?_⟩
  · -- the number of messages
    have hm1 : ((2 ^ b - 1) / s : ℕ) ≤ (2 : ℝ) ^ b / s := by
      rw [le_div_iff₀ (by exact_mod_cast hs)]
      have h := Nat.div_mul_le_self (2 ^ b - 1) s
      have h' : ((2 ^ b - 1) / s * s : ℕ) ≤ 2 ^ b := h.trans (Nat.sub_le _ _)
      exact_mod_cast h'
    have hm2 : (2 : ℝ) ^ b / s ≤ 2 * B / α := by
      rw [div_le_div_iff₀ (by exact_mod_cast hs) hα]
      have : (2 : ℝ) ^ b * α = x * B := by rw [hx]; field_simp
      nlinarith
    have hmB : (m : ℝ) ≤ (2 / α + 1) * B := by
      rw [hm]
      push_cast
      have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1'
      have : 2 * (B : ℝ) / α = 2 / α * B := by ring
      nlinarith
    have hi : ((range (2^m)).image (fun k : ℕ => S k)).card ≤ 2^m :=
      card_image_le.trans (card_range _).le
    refine le_trans (show ((((range (2^m)).image (fun k : ℕ => S k)).card : ℕ) : ℝ) ≤
      ((2 ^ m : ℕ) : ℝ) from Nat.cast_le.mpr hi) ?_
    calc ((2 ^ m : ℕ) : ℝ) = Real.exp (m * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          push_cast
          ring
      _ ≤ Real.exp ((2 / α + 1) * Real.log 2 * B) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith
  · intro T hT
    obtain ⟨k,_,rfl⟩ := mem_image.mp hT
    exact (hS k).2.2
  · intro X
    have hn : 0 ≤ msgFS s X := by unfold msgFS; positivity
    have hm' : msgFS s X < ((2^m : ℕ) : ℤ) := by
      rw [hm]; push_cast; exact msgFS_lt s X
    have hmem : (msgFS s X).toNat ∈ range (2^m) := mem_range.mpr (by omega)
    refine ⟨S (msgFS s X), mem_image.mpr ⟨(msgFS s X).toNat, hmem, ?_⟩,
      fun i => (hS _).1 (mem_sset_of_msg s X i)⟩
    rw [Int.toNat_of_nonneg hn]

/-- Correlation one is attainable with entropy at most a constant times B. -/
theorem theorem7FracEntropy (η α c₀ : ℝ) (hη : 0 < η) (hη1 : η < 1) (hα : 0 < α) (hc₀ : 0 < c₀) :
    ∃ cs > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B →
      (B : ℝ) * b / 2 ^ b + α ≤ 1 - η →
      ∃ (u : (Fin B → Word b) → ℤ) (Cf : ℤ → Circuit b B 4),
        (∀ w, (Cf w).WF ∧ (∀ q, 2 ≤ q → (Cf w).GroupOrderLe q) ∧
          ((Cf w).wires : ℝ) ≤ 2 * 2 ^ b ∧ (Cf w).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2) ∧
        selCorr u (fun _ => (0 : ℤ)) Cf = 1 ∧ msgEntropy u (fun _ => (0 : ℤ)) ≤ cs * B := by
  obtain ⟨c,hc,b₀,h⟩ := theorem7FracSharp η α c₀ hη hη1 hα hc₀
  have hl := Real.log_pos one_lt_two
  refine ⟨c / Real.log 2, by positivity, b₀, ?_⟩
  intro b hb B h1 h2
  obtain ⟨N,hN,u,Cf,hu,hf,hcorr⟩ := h b hb B h1 h2
  refine ⟨u,Cf,hf,hcorr,(msgEntropy_le_log_card' _ _).trans ?_⟩
  let T := (univ : Finset (LookupInput b B)).image (fun x => u x.2 + (0 : ℤ))
  have hT : T ⊆ (range N).image (fun k : ℕ => (k : ℤ)) := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb'⟩ := hu x.2
    have hm : (u x.2).toNat ∈ range N := mem_range.mpr (by omega)
    exact mem_image.mpr ⟨(u x.2).toNat, hm, by simp [Int.toNat_of_nonneg ha]⟩
  have hle : T.card ≤ N := (card_le_card hT).trans
    (show ((range N).image (fun k : ℕ => (k : ℤ))).card ≤ N from card_image_le.trans (card_range _).le)
  have hpos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (univ_nonempty.image _).card_pos
  refine (Real.logb_le_logb_of_le one_lt_two hpos ((Nat.cast_le.mpr hle).trans hN)).trans ?_
  rw [Real.logb, Real.log_exp]; exact le_of_eq (by ring)

end SelectiveLookup
