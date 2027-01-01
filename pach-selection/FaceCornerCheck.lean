module

public import FaceCornerBands
public import FaceCornerMonotone

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band
open Finset

def bin (i n : ℕ) : Band := ⟨(i:ℚ)/n,((i:ℚ)+1)/n⟩

lemma bin_sound {x : ℝ} {i n : ℕ} (hx : x ∈ Set.Icc ((i:ℝ)/n) (((i:ℝ)+1)/n)) :
    (bin i n).Holds x := by
  dsimp only [Holds,bin]; push_cast; exact hx

lemma exists_bin {x : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hx : 0 ≤ x) (hx' : x ≤ (m:ℝ)/n) :
    ∃ i < m, (bin i n).Holds x := by
  let k := ⌊x*n⌋₊
  have hk : (k:ℝ) ≤ x*n := Nat.floor_le (by positivity)
  have hk' : x*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h : 0 < (n:ℝ) := by positivity
  rcases lt_or_ge k m with ht|ht
  · exact ⟨k,ht,bin_sound ⟨(div_le_iff₀ h).mpr hk,(le_div_iff₀ h).mpr hk'.le⟩⟩
  have he : ((m-1:ℕ):ℝ)+1 = m := by exact_mod_cast (Nat.sub_add_cancel hm)
  have hh : (m:ℝ) ≤ k := by exact_mod_cast ht
  refine ⟨m-1,by omega,bin_sound ⟨(div_le_iff₀ h).mpr ?_,?_⟩⟩
  · linarith only [hk,he,hh]
  rw [he]; exact hx'

def slopeCell (i j : ℕ) : Bool :=
  let c := evalCell (bin i 500) (bin j 100)
  checkSlope c && decide ((slopeBand c).hi ≤ 0)

def topCell (j : ℕ) := evalCell (pt 0.04) (bin j 1024)

/-- Quantize downwards to keep prefixes integral. -/
def coefficient (j : ℕ) : ℤ := ⌊(chartBand (topCell j)).lo*1000000⌋

def topCheck (j : ℕ) : Bool := checkChart (topCell j)

lemma slope_checked (h : ∀ i < 20, ∀ j < 100, slopeCell i j = true) : SlopeTest := by
  intro s v hs hv
  obtain ⟨i,hi,hsi⟩ := exists_bin (n := 500) (m := 20) (by norm_num) (by norm_num) hs.1
    (by norm_num; linarith only [hs.2])
  obtain ⟨j,hj,hvj⟩ := exists_bin (n := 100) (m := 100) (by norm_num) (by norm_num) hv.1
    (by norm_num; exact hv.2)
  have hh := h i hi j hj
  simp only [slopeCell,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact (slope_sound hsi hvj hh.1).2.trans (by exact_mod_cast hh.2)

lemma grid_checked (h : SlopeTest) (ht : ∀ j < 1024, topCheck j = true)
    (hp : ∀ j ≤ 1024, 0 < j → 0 < ∑ i ∈ range j, coefficient i) :
    Grid 1024 (fun i => (coefficient i:ℝ)/1000000) := by
  apply grid_of_top h
  · intro i hi v hv
    have hs : (pt 0.04).Holds 0.04 := by norm_num [pt,Holds]
    have hc := chart_sound hs (bin_sound hv) (ht i hi)
    refine le_trans ?_ hc.1
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000)).mpr
    change (coefficient i:ℝ) ≤ ((chartBand (topCell i)).lo:ℝ)*1000000
    unfold coefficient; exact_mod_cast Int.floor_le ((chartBand (topCell i)).lo*1000000)
  intro j hj hj'
  rw [← sum_div]
  exact div_pos (by exact_mod_cast hp j hj hj') (by norm_num)

end PachSelection.Orthant.Disphenoid.Band
