module

public import FaceLinearMass
public import ArcDihedral

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real FacetWeights FacetWeights.Clipped Finset Orthant
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma strict_pair_minimum (hqn : 2 ≤ n) (hne : ¬T.Regular) : T.minimumAngle hqn < benchmark hqn := by
  have hs : s n < T.weights.M := by
    by_contra! hm
    let F := T.weights
    have le (i j : ι) (h : i ≠ j) : F.x i j ≤ s n := (edge_le F.x h).trans hm
    have row (i : ι) : (∑ j ∈ univ.erase i, F.w j*s n) = (1-F.w i)*s n := by
      rw [← sum_mul,erase_sum,F.mass]
    have hle (i : ι) (_ : i ∈ univ) : F.w i ≤ (1-F.w i)*s n := by
      rw [← row,← F.dependence i]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (le i j (ne_of_mem_erase hj).symm) (F.pos j).le
    obtain ⟨i,j,hij,h⟩ := T.nonflat hne
    have hlt : F.w i < (1-F.w i)*s n := by
      rw [← row,← F.dependence i]
      exact sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (le i k (ne_of_mem_erase hk).symm) (F.pos k).le)
        ⟨j,mem_erase.mpr ⟨hij.symm,mem_univ _⟩,mul_lt_mul_of_pos_left ((le i j hij).lt_of_ne h) (F.pos j)⟩
    have hh := sum_lt_sum hle ⟨i,mem_univ _,hlt⟩
    rw [F.mass,← sum_mul,sum_sub_distrib,F.mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s] at hh
    push_cast at hh
    field_simp at hh
    linarith only [hh]
  exact sub_pos.mp (pos_of_mul_pos_right ((sub_pos.mpr hs).trans_le (T.dihedral_gap hqn)) (by positivity))

lemma linear_descend {m : ℕ} (hm : m ≤ q) (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001) :
    fraction (n-m) (q-m) ≤ 0.000000000001 := by
  rw [fraction,div_le_iff₀ (by positivity)] at hδ ⊢
  rw [Nat.cast_sub hm,Nat.cast_sub (hm.trans hqn)]
  linarith only [hδ,show (0:ℝ) ≤ m by positivity]

end PachSelection.FacetSimplex
