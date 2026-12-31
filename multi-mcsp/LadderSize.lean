module

public import LiteralAllocation

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.TwistedLadder Multi.AdjacentReversal.Histogram

/-- The exceptional six-vertex block is present exactly when n ≡ 2 mod 4. -/
def extraSize (n : ℕ) := (probeExtra n).toNat

/-- Twice the available number of two-rung blocks. The integer quotient
    implements ceil(3(d−min(η,d))/2) before truncating the remaining count. -/
def switchCount (n d : ℕ) := 2*(probeRows n - (3*(d-min (extraSize n) d)+1)/2)

lemma rows_size {n : ℕ} (he : Even n) (hn : 6 ≤ n) : 4*probeRows n + 6*extraSize n = n := by
  obtain ⟨a,ha⟩ := he
  unfold probeRows extraSize probeExtra
  by_cases hm : n % 4 = 2
  · simp [hm]; omega
  · simp [hm]; omega

/-- There is no implicit cofinal subsequence in the parameter convention:
    every advertised width ≥4 on every even n≥6 is realized. -/
theorem params_of_width {n d : ℕ} (he : Even n) (hn : 6 ≤ n) (hb : 4 ≤ switchCount n d) :
    ∃ P : Params, P.n = n ∧ P.d = d ∧ P.b = switchCount n d ∧
      P.r = probeRows n ∧ P.eta = extraSize n := by
  let q := d - min (extraSize n) d
  have price : 3*(q/2)+2*(q-2*(q/2)) = (3*q+1)/2 := by omega
  have limit : 3*(q/2)+2*(q-2*(q/2))+2 ≤ probeRows n := by
    change 4 ≤ 2*(probeRows n - (3*q+1)/2) at hb
    omega
  have η : extraSize n ≤ 1 := by unfold extraSize; cases probeExtra n <;> decide
  let P : Params := ⟨probeRows n, extraSize n, d, η, limit⟩
  refine ⟨P,rows_size he hn,rfl,?_,rfl,rfl⟩
  change 2*(probeRows n - 3*(q/2) - 2*(q-2*(q/2))) = 2*(probeRows n - (3*q+1)/2)
  omega

theorem switch_error {n d : ℕ} (he : Even n) (hn : 6 ≤ n) (hb : 4 ≤ switchCount n d) :
    d < n/6 ∧ switchCount n d + 3*d ≤ n/2 ∧ n/2 ≤ switchCount n d + 3*d + 4 := by
  obtain ⟨P,rfl,rfl,h,_,_⟩ := params_of_width he hn hb
  have h₁ := P.h_le_one
  have h₂ := P.heta
  have h₃ := P.width_exact
  exact ⟨P.level_lt,by omega,by omega⟩

end Multi.OracleReplay
