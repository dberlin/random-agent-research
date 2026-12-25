module

public import BandLatticeBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band
open Finset Classical SliceCore.Block.Band.Lattice

/-- The arguments are `L`, `L - max X Y`, and `min X Y`, before normalization. -/
abbrev Portion := ℝ → ℝ → ℝ → Prop

def tailPortion (t : ℝ) : Portion := fun L w _ => w < t * L

def stepTail : Portion := fun L w y => w < stepP * L ∧ (stepR * L < y ∨ w < stepM * L)

def corePortion : Portion := fun L w y => ¬stepTail L w y

def steppedPortion : Portion := fun L w y => stepTail L w y ∧ ¬tailPortion stepK L w y

def shellPortion (t : ℝ) : Portion := fun L w y => tailPortion t L w y ∧ ¬tailPortion (t/2) L w y

/-- Omitted sites in one orientation, with the singleton pivots on the two
low axes at normalized distances `a` and `b`. -/
def omitted (L : ℕ) (P : Portion) (a b : ℝ) : Finset (ℕ × ℕ) :=
  (above L a b).filter fun z => P L ((L : ℝ) - max (z.1 : ℝ) z.2) (min (z.1 : ℝ) z.2)

theorem mem_omitted {L x y : ℕ} {P : Portion} {a b : ℝ} : (x,y) ∈ omitted L P a b ↔
    0 < x ∧ 0 < y ∧ x + y ≤ L ∧ a * L < x ∧ b * L < y ∧
    P L ((L : ℝ) - max (x : ℝ) y) (min (x : ℝ) y) := by
  simp only [omitted,mem_filter,mem_above,and_assoc]

/-- All three orientations, counting equal thresholds with multiplicity. -/
def savedSites (L : ℕ) (P : Portion) (a b c : ℝ) : ℕ :=
  (omitted L P a b).card + (omitted L P a c).card + (omitted L P b c).card

theorem omitted_swap (L : ℕ) (P : Portion) (a b : ℝ) :
    (omitted L P a b).image Prod.swap = omitted L P b a := by
  ext ⟨x,y⟩
  rw [mem_image]
  have eq : (y,x) ∈ omitted L P a b ↔ (x,y) ∈ omitted L P b a := by
    rw [mem_omitted, mem_omitted, add_comm y x,max_comm (y : ℝ),min_comm (y : ℝ)]
    exact ⟨fun ⟨u,v,w,s,t,h⟩ => ⟨v,u,w,t,s,h⟩,fun ⟨u,v,w,s,t,h⟩ => ⟨v,u,w,t,s,h⟩⟩
  exact ⟨fun ⟨z,hz,h⟩ => eq.mp ((show z = (y,x) from Prod.swap_injective h) ▸ hz),
    fun h => ⟨(y,x),eq.mpr h,rfl⟩⟩

theorem omitted_card_swap (L : ℕ) (P : Portion) (a b : ℝ) :
    (omitted L P a b).card = (omitted L P b a).card := by
  rw [← omitted_swap L P a b,card_image_of_injective _ Prod.swap_injective]

namespace Lattice

theorem constants : 0 ≤ stepK ∧ stepK ≤ stepR ∧ stepR ≤ stepM ∧ stepM ≤ stepP ∧ stepP ≤ 1 / 3 := by
  have he : 0 < stepE := by unfold stepE; positivity
  have hp : stepP ≤ 1 / 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    unfold stepP stepE
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_,?_,?_,?_,hp⟩ <;> simp only [stepK,stepR,stepM,stepP] <;> linarith only [he]

/-- The sector with first coordinate large and second coordinate above `d`. -/
def sector (L : ℕ) (u d : ℝ) := above L (1 - u) d

def part (L : ℕ) (P : Portion) (u d : ℝ) := omitted L P (1 - u) d

theorem mem_sector {L x y : ℕ} {u d : ℝ} : (x,y) ∈ sector L u d ↔
    0 < x ∧ 0 < y ∧ x + y ≤ L ∧ (L : ℝ) - x < u * L ∧ d * L < y := by
  rw [sector,mem_above,sub_mul,one_mul,sub_lt_comm]

theorem sector_order {L x y : ℕ} {u d : ℝ} (hu : u ≤ stepP) (h : (x,y) ∈ sector L u d) :
    (y : ℝ) < x := by
  obtain ⟨_,_,hxy,hw,_⟩ := mem_sector.mp h
  have h₁ : (x : ℝ) + y ≤ L := by exact_mod_cast hxy
  have h₂ := mul_le_mul_of_nonneg_right (hu.trans constants.2.2.2.2) (Nat.cast_nonneg L)
  linarith only [h₁,h₂,hw,Nat.cast_nonneg L (α := ℝ)]

theorem mem_part {L x y : ℕ} {u d : ℝ} {P : Portion} (hu : u ≤ stepP) :
    (x,y) ∈ part L P u d ↔ (x,y) ∈ sector L u d ∧ P L ((L : ℝ) - x) y := by
  rw [part,omitted,mem_filter]
  exact and_congr_right fun h => by
    have hxy := (sector_order hu h).le
    rw [max_eq_left hxy,min_eq_right hxy]

theorem sector_estimate (L : ℕ) {u d : ℝ} (hu : u ≤ stepP) (hd : 0 ≤ d) :
    let area : ℝ := max (u - d) 0 ^ 2 / 2 * (L : ℝ) ^ 2
    area - L ≤ (sector L u d).card ∧ ((sector L u d).card : ℝ) ≤ area + 2 * L := by
  have h := triangle_estimate L (show 0 ≤ 1 - u by linarith only [hu,constants.2.2.2.2]) hd
  rw [sub_sub_cancel] at h
  exact h

/-- The notch removed from a sector of width `u`, including the case `u ≤ m`. -/
def notch (L : ℕ) (u d : ℝ) := rectangle L (1 - u) (1 - stepM) d stepR

theorem mem_notch {L x y : ℕ} {u d : ℝ} (hu : u ≤ stepP) (hd : 0 ≤ d) :
    (x,y) ∈ notch L u d ↔ (x,y) ∈ sector L u d ∧ stepM * L ≤ (L : ℝ) - x ∧ (y : ℝ) ≤ stepR * L := by
  obtain ⟨hk,hkr,hrm,hmp,hp⟩ := constants
  rw [notch,mem_rectangle (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 1 - stepM)
    hd (hk.trans hkr),mem_sector,sub_mul,sub_mul,one_mul]
  constructor
  · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
    have xl : 0 < (x : ℝ) := by
      linarith only [hx,mul_nonneg (show 0 ≤ 1 - u by linarith) (Nat.cast_nonneg L)]
    have yl : 0 < (y : ℝ) := (mul_nonneg hd (Nat.cast_nonneg L)).trans_lt hy
    have xy : (x : ℝ) + y ≤ L := by
      linarith only [hx',hy',mul_le_mul_of_nonneg_right hrm (Nat.cast_nonneg L)]
    exact ⟨⟨by exact_mod_cast xl,by exact_mod_cast yl,by exact_mod_cast xy,by linarith,hy⟩,
      by linarith,hy'⟩
  · rintro ⟨⟨_,_,_,hx,hy⟩,hx',hy'⟩
    exact ⟨⟨by linarith,by linarith⟩,hy,hy'⟩

theorem notch_estimate (L : ℕ) {u d : ℝ} (hu : u ≤ stepP) (hd : 0 ≤ d) :
    let area := max (u - stepM) 0 * max (stepR - d) 0 * (L : ℝ) ^ 2
    area - 2 * L ≤ (notch L u d).card ∧ ((notch L u d).card : ℝ) ≤ area + 2 * L := by
  obtain ⟨hk,hkr,hrm,hmp,hp⟩ := constants
  have h := rectangle_estimate L (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 1 - stepM)
    (by linarith) hd (hk.trans hkr) (by linarith)
  rw [show 1 - stepM - (1 - u) = u - stepM by ring] at h
  exact h

/-- Inside a relevant sector the stepped tail is exactly the complement of
its notch. Thus its area has a two-sided lattice estimate. -/
theorem step_sector (L : ℕ) {u d : ℝ} (hu : u ≤ stepP) (hd : 0 ≤ d) :
    let area : ℝ := (max (u - d) 0 ^ 2 / 2 - max (u - stepM) 0 * max (stepR - d) 0) * (L : ℝ) ^ 2
    area - 3 * L ≤ (part L stepTail u d).card ∧
      ((part L stepTail u d).card : ℝ) ≤ area + 4 * L := by
  have sub : notch L u d ⊆ sector L u d := by
    rintro ⟨x,y⟩ h
    exact ((mem_notch hu hd).mp h).1
  have eq : sector L u d \ notch L u d = part L stepTail u d := by
    ext ⟨x,y⟩
    rw [mem_sdiff,mem_part hu,mem_notch hu hd]
    refine and_congr_right fun h => ?_
    have hw := ((mem_sector.mp h).2.2.2.1).trans_le (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg L))
    simp only [stepTail,h,hw,true_and,not_and_or,not_le,or_comm]
  have counts := card_sdiff_add_card_eq_card sub
  rw [eq] at counts
  have e := congrArg (Nat.cast : ℕ → ℝ) counts
  rw [Nat.cast_add] at e
  obtain ⟨l,r⟩ := sector_estimate L hu hd
  obtain ⟨l',r'⟩ := notch_estimate L hu hd
  dsimp only
  exact ⟨by linarith only [e,l,r'], by linarith only [e,r,l']⟩

#check step_sector
#print axioms step_sector
end Lattice
end SliceCore.Block.Band
