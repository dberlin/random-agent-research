module

public import FaceMatchingTable

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

lemma bin_index {t z : ℝ} {n : ℕ} (ht : 0 ≤ t) (ht' : t ≤ z)
    (hn' : z ≤ ((n:ℝ)+1)*0.02) :
    ∃ i : ℕ, i ≤ n ∧ (i:ℝ)*0.02 ≤ t ∧ t ≤ min (((i:ℝ)+1)*0.02) z := by
  let k := ⌊t/0.02⌋₊
  have hk : (k:ℝ) ≤ t/0.02 := Nat.floor_le (by positivity)
  have hk' : t/0.02 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (0:ℝ) < 0.02 := by norm_num
  rcases le_total k n with h|h
  · exact ⟨k,h,(le_div_iff₀ hp).mp hk,le_min ((div_lt_iff₀ hp).mp hk').le ht'⟩
  have h' : (n:ℝ) ≤ k := by exact_mod_cast h
  exact ⟨n,le_rfl,(le_div_iff₀ hp).mp (h'.trans hk),le_min (ht'.trans hn') ht'⟩

/-- A finite family of 247 rational certificates, including the two
clipped rows. No continuum quantifier remains in the rectangle test. -/
def Table : Prop := ∀ i j : ℕ, i ≤ 18 → j ≤ 12 → ∃ U V d W e,
  Certificate ((i:ℝ)*0.02) (min (((i:ℝ)+1)*0.02) 0.3728)
    ((j:ℝ)*0.02) (min (((j:ℝ)+1)*0.02) 0.255) U V d W e

theorem negative_of_table (ht : Table) : NegativeTest := by
  apply negative_of_cover
  intro h k hh hh' hk hk'
  obtain ⟨i,hi,hi₁,hi₂⟩ := bin_index (n := 18) hh hh' (by norm_num)
  obtain ⟨j,hj,hj₁,hj₂⟩ := bin_index (n := 12) hk hk' (by norm_num)
  obtain ⟨U,V,d,W,e,c⟩ := ht i j hi hj
  exact ⟨_,_,_,_,U,V,d,W,e,by positivity,by positivity,hi₁,hi₂,hj₁,hj₂,min_le_right _ _,min_le_right _ _,c⟩

end PachSelection.Orthant.Matching
