module

public import MultiAnchorExact
public import MultiAnchorUpper

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {k r : ℕ} {F : Type*} [Field F]

/-- The index type of private labels is allowed to vary, with cardinality
fixed. All ordinary alphabet sizes are free and `border` changes only the
objective, never the ordinary disjoint rank constraint. -/
def attainable (F : Type*) [Field F] (k r : ℕ) (border : Bool) : Set ℕ :=
  {c | ∃ (n : Fin k → ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : Tensor n W F),
    Fintype.card W = r ∧ Full T ∧ c = if border then borderRank T else essentialRank T}

theorem cost_upper {border : Bool} {c : ℕ} (h : c ∈ attainable F k r border) :
    (c:ℝ) ≤ r * leading k (bits r) + 6^k * r * (1+bits r)^(k-1) := by
  obtain ⟨n,W,f,d,T,w,h,rfl⟩ := h
  obtain ⟨_,low,up⟩ := upper h
  have le : (if border then borderRank T else essentialRank T) ≤ essentialRank T := by
    split; exact low; exact le_rfl
  rw [w,tariff] at up
  apply le_trans (le_trans (by exact_mod_cast le) up)
  have a := asymptotic (univ : Finset (Fin k)) (bits_nn r)
  rw [card_univ,Fintype.card_fin] at a
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) r)]

/-- Sharp leading constant `1/(2k)^k` with explicit lower and upper
remainders, for both maxima over all anchored arrays of width `r`. -/
theorem extremum (F : Type*) [Field F] (hk : 0 < k) (hr : 0 < r) (border : Bool) :
    ∃ M : ℕ, IsGreatest (attainable F k r border) M ∧
      (r:ℝ) * (bits r / (2*k))^k - 4 * r * (1+bits r)^(k-1) ≤ M ∧
      (M:ℝ) ≤ (r:ℝ) * (bits r / (2*k))^k + 6^k * r * (1+bits r)^(k-1) := by
  obtain ⟨S,hS⟩ := binary r
  obtain ⟨n,W,fW,dW,T,w,_,full,_,b,e⟩ := exact_examples F hk hS
  have mem : exactCost k S ∈ attainable F k r border := ⟨n,W,fW,dW,T,w,full,by simp [b,e]⟩
  obtain ⟨N,hn⟩ := exists_nat_gt ((r:ℝ) * leading k (bits r) + 6^k * r * (1+bits r)^(k-1))
  let D := (range N).filter (· ∈ attainable F k r border)
  have incl (c) (h : c ∈ attainable F k r border) : c ∈ D := by
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (cost_upper h).trans_lt hn),h⟩
  have d : D.Nonempty := ⟨_,incl _ mem⟩
  have m := (mem_filter.mp (max'_mem D d)).2
  exact ⟨D.max' d,⟨m,fun c hc => le_max' _ _ (incl c hc)⟩,
    (cost_lower hk hr hS).trans (by exact_mod_cast le_max' _ _ (incl _ mem)),cost_upper m⟩

end Anchor.Multi
end
