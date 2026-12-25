module

public import BandLattice

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band
open Finset Classical SliceCore.Block.Band.Lattice

/-- The one-based inequalities in terms of unscaled integer pivot counts. -/
theorem mem_omitted_nat {L X Y A B : ℕ} {P : Portion} (hL : 0 < L) :
    (X,Y) ∈ omitted L P (A / (L : ℝ)) (B / (L : ℝ)) ↔
      X + Y ≤ L ∧ A < X ∧ B < Y ∧ P L ((L : ℝ) - max (X : ℝ) Y) (min (X : ℝ) Y) := by
  have h : (L : ℝ) ≠ 0 := by positivity
  rw [mem_omitted,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h,Nat.cast_lt,Nat.cast_lt]
  exact ⟨fun t => t.2.2, fun t => ⟨by omega,by omega,t⟩⟩

theorem dyadicWidth_bounds (i : ℕ) : 0 ≤ dyadicWidth i ∧ dyadicWidth i ≤ stepP := by
  obtain ⟨hk,hkr,hrm,hmp,_⟩ := constants
  rw [dyadicWidth]
  exact ⟨by positivity, (div_le_self hk (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
    (hkr.trans (hrm.trans hmp))⟩

/-- At the cutoff even the outermost positive site misses the strict tail. -/
theorem omitted_tail_empty {L : ℕ} {t : ℝ} (stop : t * L ≤ 1) (a b : ℝ) :
    omitted L (tailPortion t) a b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hxy,_,_,hw⟩ := mem_omitted.mp h
  have hmax : max (x : ℝ) y + 1 ≤ L := by
    exact_mod_cast (show max x y + 1 ≤ L by omega)
  unfold tailPortion at hw
  linarith only [hw,hmax,stop]

private theorem cut_card (L : ℕ) (a b : ℝ) (P Q R : Portion)
    (split : ∀ w y, P L w y ↔ Q L w y ∨ R L w y)
    (dis : ∀ w y, Q L w y → ¬R L w y) :
    (omitted L P a b).card = (omitted L Q a b).card + (omitted L R a b).card := by
  have eq : omitted L P a b = omitted L Q a b ∪ omitted L R a b := by
    ext z
    simp only [omitted,mem_filter,mem_union,split,and_or_left]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hq hr => dis _ _ (mem_filter.mp hq).2 (mem_filter.mp hr).2

/-- An exact partition, valid for arbitrary thresholds when they are held
fixed across portions. In particular it counts the uncompressed sites. -/
theorem omitted_partition (L n : ℕ) (stop : dyadicWidth n * L ≤ 1) (a b : ℝ) :
    (omitted L corePortion a b).card + (omitted L steppedPortion a b).card +
      ∑ i ∈ range n, (omitted L (shellPortion (dyadicWidth i)) a b).card = (above L a b).card := by
  have htail (k : ℕ) : (∑ i ∈ range k, (omitted L (shellPortion (dyadicWidth i)) a b).card) +
      (omitted L (tailPortion (dyadicWidth k)) a b).card = (omitted L (tailPortion stepK) a b).card := by
    induction k with
    | zero => simp [dyadicWidth]
    | succ k ih =>
      have hw : dyadicWidth (k+1) = dyadicWidth k / 2 := by rw [dyadicWidth,dyadicWidth,pow_succ,div_div]
      rw [sum_range_succ,add_assoc,hw,← ih]
      congr 1
      symm
      apply cut_card
      · intro w y
        unfold shellPortion tailPortion
        have ht := mul_nonneg (dyadicWidth_bounds k).1 (Nat.cast_nonneg L)
        exact ⟨fun h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩,
          fun h => h.elim (fun z => z.1) (fun z => by linarith only [ht,z])⟩
      · exact fun _ _ h => h.2
  have h := htail n
  rw [omitted_tail_empty stop,card_empty,add_zero] at h
  have hs : (omitted L stepTail a b).card = (omitted L steppedPortion a b).card +
      (omitted L (tailPortion stepK) a b).card := by
    apply cut_card
    · intro w y
      refine ⟨fun h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩, ?_⟩
      rintro (h|h)
      · exact h.1
      obtain ⟨_,hkr,hrm,hmp,_⟩ := constants
      have hm := h.trans_le (mul_le_mul_of_nonneg_right (hkr.trans hrm) (Nat.cast_nonneg L))
      exact ⟨hm.trans_le (mul_le_mul_of_nonneg_right hmp (Nat.cast_nonneg L)), Or.inr hm⟩
    · exact fun _ _ h => h.2
  rw [h,add_assoc,← hs]
  have hfull := cut_card L a b (fun _ _ _ => True) corePortion stepTail
    (fun _ _ => iff_of_true trivial (Or.symm (Classical.em _))) (fun _ _ h => h)
  rw [← hfull]
  simp [omitted]

/-- The cost of the raw singleton slabs in the three orientations. -/
def retainedSites (L : ℕ) (P : Portion) (a b c : ℝ) : ℕ :=
  savedSites L P 0 0 0 - savedSites L P a b c

theorem retained_add_saved (L : ℕ) (P : Portion) (a b c : ℝ) :
    retainedSites L P a b c + savedSites L P a b c = savedSites L P 0 0 0 := by
  have le (x y : ℝ) : (omitted L P x y).card ≤ (omitted L P 0 0).card := by
    apply card_le_card
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj,hl,_,_,hP⟩ := mem_omitted.mp h
    rw [mem_omitted,zero_mul,Nat.cast_pos,Nat.cast_pos]
    exact ⟨hi,hj,hl,hi,hj,hP⟩
  exact Nat.sub_add_cancel (Nat.add_le_add (Nat.add_le_add (le a b) (le a c)) (le b c))

/-- Stage 0 is the core, 1 the step, and `i+2` the shell of width `dyadicWidth i`.
Different stages can have completely unrelated worst-case thresholds. -/
def retainedLayer (L n : ℕ) (a b c : ℕ → ℝ) : ℕ :=
  retainedSites L corePortion (a 0) (b 0) (c 0) +
  retainedSites L steppedPortion (a 1) (b 1) (c 1) +
  ∑ i ∈ range n, retainedSites L (shellPortion (dyadicWidth i)) (a (i+2)) (b (i+2)) (c (i+2))

private theorem retained_bound (L : ℕ) (P : Portion) (a b c S e : ℝ)
    (h : S * (L : ℝ)^2 - e * L ≤ savedSites L P a b c) :
    (retainedSites L P a b c : ℝ) ≤ 3 * (omitted L P 0 0).card - S * (L : ℝ)^2 + e * L := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (retained_add_saved L P a b c)
  conv_rhs at eq => unfold savedSites
  push_cast at eq
  linarith only [eq,h]

/-- Per-layer charge, with the actual clipped triangle partition, including
all boundary losses and the final geometric remainder. -/
theorem lattice_layer_cost (L n : ℕ) (a b c : ℕ → ℝ) (stop : dyadicWidth n * L ≤ 1)
    (simplex : ∀ i < n+2, 0 ≤ c i ∧ c i ≤ b i ∧ b i ≤ a i ∧ a i + b i + c i ≤ 1)
    (step : b 1 + c 1 ≤ stepP) (shell : ∀ i < n, b (i+2) + c (i+2) ≤ dyadicWidth i) :
    (retainedLayer L n a b c : ℝ) ≤ 35965/42336 * (3/2 * (L : ℝ)^2) +
      (53 + 12 * (n : ℝ)) * L + 2/3 := by
  obtain ⟨hc,hcb,hba,hs⟩ := simplex 0 (by omega)
  obtain ⟨hy,hyx,_,hz⟩ := simplex 1 (by omega)
  let u i := b (i+2)
  let v i := c (i+2)
  have rel (i : ℕ) (hi : i < n) : 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ dyadicWidth i := by
    obtain ⟨h,h',_,_⟩ := simplex (i+2) (by omega)
    exact ⟨h.trans h',h,shell i hi⟩
  have areaCost := (step_area_cost (Nat.cast_nonneg L) (dyadicWidth_bounds n).1 stop
    (step_area hc hcb hba hs hy hyx step n u v rel)).1
  have C := retained_bound L corePortion (a 0) (b 0) (c 0) _ 27
    (core_lattice L (hc.trans (hcb.trans hba)) (hc.trans hcb) hc hs)
  have D := retained_bound L steppedPortion (a 1) (b 1) (c 1) _ 20
    (stepped_lattice L (hy.trans hyx) hy hz step)
  have E := sum_le_sum (s := range n) fun i hi =>
    retained_bound L (shellPortion (dyadicWidth i)) (a (i+2)) (u i) (v i) _ 12
      (shell_lattice L (dyadicWidth_bounds i).2 (rel i (mem_range.mp hi)).1
        (rel i (mem_range.mp hi)).2.1 (simplex (i+2) (Nat.add_lt_add_right (mem_range.mp hi) 2)).2.2.2
        (shell i (mem_range.mp hi)))
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,card_range,nsmul_eq_mul] at E
  have raw := congrArg (Nat.cast : ℕ → ℝ) (omitted_partition L n stop 0 0)
  push_cast at raw
  have full := (triangle_estimate L (le_refl (0 : ℝ)) (le_refl (0 : ℝ))).2
  norm_num at full
  unfold retainedLayer
  push_cast
  dsimp only [u,v] at E areaCost
  linarith only [C,D,E,areaCost,raw,full]

/-- This is the input price for `band_budget` with absolute constant `30`,
including the generator charge of `3q²` for each of the `2 + 2√q` stages. -/
theorem lattice_band_cost (q L : ℕ) (hq : 0 < q) (cap : L ≤ q) (a b c : ℕ → ℝ)
    (simplex : ∀ i < 2 * Nat.sqrt q + 2, 0 ≤ c i ∧ c i ≤ b i ∧ b i ≤ a i ∧ a i + b i + c i ≤ 1)
    (step : b 1 + c 1 ≤ stepP)
    (shell : ∀ i < 2 * Nat.sqrt q, b (i+2) + c (i+2) ≤ dyadicWidth i) :
    (q : ℝ) * retainedLayer L (2 * Nat.sqrt q) a b c + (2 + 2 * (Nat.sqrt q : ℝ)) * 3 * (q : ℝ)^2 ≤
      35965/42336 * (3/2 * q * (L : ℝ)^2) + (2 + 2 * (Nat.sqrt q : ℝ)) * 30 * (q : ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left (lattice_layer_cost L (2 * Nat.sqrt q) a b c
    (dyadic_stop q L (by omega)) simplex step shell) (Nat.cast_nonneg q)
  push_cast at h
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have small : (L : ℝ) ≤ q := by exact_mod_cast cap
  have r := mul_le_mul_of_nonneg_left small
    (show 0 ≤ (q : ℝ) * (53 + 12 * (2 * (Nat.sqrt q : ℝ))) by positivity)
  linarith only [h,r,mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg q),
    show 0 ≤ (q : ℝ)^2 * Nat.sqrt q by positivity,Nat.cast_nonneg q (α := ℝ)]

/-- Sum the actual retained lattice counts over all positive bands.
`C = 8` gives the height constant of Theorem 18. -/
theorem lattice_positive_budget (C q : ℕ) (hq : 0 < q) (L : ℕ → ℕ)
    (cap : ∀ j < Nat.sqrt q, L j ≤ q)
    (edge : ∀ j < Nat.sqrt q, 2 ≤ L j → 27 * ((j+1)*q)^2 ≤ C * (q+1-L j)^3)
    (a b c : ℕ → ℕ → ℝ)
    (simplex : ∀ j < Nat.sqrt q, ∀ i < 2 * Nat.sqrt q + 2, 0 ≤ c j i ∧ c j i ≤ b j i ∧
      b j i ≤ a j i ∧ a j i + b j i + c j i ≤ 1)
    (step : ∀ j < Nat.sqrt q, b j 1 + c j 1 ≤ stepP)
    (shell : ∀ j < Nat.sqrt q, ∀ i < 2 * Nat.sqrt q, b j (i+2) + c j (i+2) ≤ dyadicWidth i) :
    (∑ j ∈ range (Nat.sqrt q), ((q : ℝ) * retainedLayer (L j) (2 * Nat.sqrt q) (a j) (b j) (c j) +
      (2 + 2 * (Nat.sqrt q : ℝ)) * 3 * (q : ℝ)^2)) ≤
      7193/24696 * √((C : ℝ)/27) * (q : ℝ)^3 * √q + 122 * (q : ℝ)^3 := by
  rw [show (122 : ℝ) = 2 + 4 * 30 by norm_num]
  apply band_budget C q hq L cap edge 30 (by norm_num)
  exact fun j hj => lattice_band_cost q (L j) hq (cap j hj) (a j) (b j) (c j)
    (simplex j hj) (step j hj) (shell j hj)

#check mem_omitted_nat
#print axioms mem_omitted_nat
#check omitted_partition
#print axioms omitted_partition
#check lattice_layer_cost
#print axioms lattice_layer_cost
#check lattice_band_cost
#print axioms lattice_band_cost
#check lattice_positive_budget
#print axioms lattice_positive_budget
end SliceCore.Block.Band
