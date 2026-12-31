module

public import CertifiedAutoRange

@[expose] public section
namespace ThresholdCounting.Certified.Automatic
open Finset ProductPanel Counted

private lemma scan_power {L : ℕ} (big : 2 ≤ L) : scanPrice L ≤ L^24 := by
  have : Fact (2 ≤ L) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  unfold scanPrice entryPrice opB
  exact Pw.bound1 L _ big (by decide)

private lemma score_power {L : ℕ} (big : 2 ≤ L) : scorePrice L ≤ L^36 := by
  have : Fact (2 ≤ L) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have : Pw L 1 (scanPrice L) 24 0 := ⟨by simpa using scan_power big⟩
  unfold scorePrice termPrice entryPrice opB
  exact Pw.bound1 L _ big (by decide)

private lemma total_power {L : ℕ} (big : 2 ≤ L) :
    L * (scorePrice L + (L + L + (L+1+(L+L)) + 1) + 1) ≤ L^42 := by
  have : Fact (2 ≤ L) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have : Pw L 1 (scorePrice L) 36 0 := ⟨by simpa using score_power big⟩
  exact Pw.bound1 L _ big (by decide)

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ}
    [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (J i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (D : K → ℕ)

/-- Write D and the computed U as a pair at every position, including
one binary digit for U=0. The lookup key order is shared with the solver. -/
def store : Counted (List (ℕ × ℕ)) :=
  cmapM (fun i => do
    let u ← compute f a D letters io js i
    tick (ko.items.length + scalarBits (D i : ℚ) + extraBits u + 1)
    pure (D i,u)) ko.items

theorem store_val : (store letters io ko js f a D).val =
    ko.items.map fun i => (D i,ranges f a D i) := by
  simp only [store,cmapM_val,bind_val,pure_val,compute_val]

variable [Fintype I] [Fintype K] (ε : ℚ)

/-- All original inputs plus the supplied positive multipliers, no U. -/
def inputSize := 2 * tableInputSize w letters io ko js f a ε + ∑ i, scalarBits (D i : ℚ)

omit [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (J i)] in
lemma multiplier (i : K) : scalarBits (D i : ℚ) ≤ inputSize w letters io ko js f a D ε :=
  (single_le_sum (f:=fun j => scalarBits (D j : ℚ)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_add_left _ _)

omit [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (J i)] in
lemma raw : tableInputSize w letters io ko js f a ε ≤ inputSize w letters io ko js f a D ε := by
  unfold inputSize; omega

omit [∀ i, DecidableEq (A i)] [Fintype I] in
lemma size_range (i : K) :
    let L := inputSize w letters io ko js f a D ε
    extraBits (ranges f a D i) ≤ L+1+(L+L) := by
  intro L
  have h := ranges_le f a D js i (multiplier w letters io ko js f a D ε i)
    ((tis_bits w letters io ko js f a ε).trans (Nat.le_add_right _ _))
    ((tis_js w letters io ko js f a ε i).trans (raw w letters io ko js f a D ε))
  exact (Nat.log_mono_right (b:=2) h).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

omit [∀ i, DecidableEq (A i)] [Fintype I] in
/-- The full certified input length, with both arrays, is polynomial in
that of the D-only source, even for arbitrarily many comparisons. -/
theorem certificate_length :
    let L := inputSize w letters io ko js f a D ε
    2 * tableInputSize w letters io ko js f a ε + certificateSize D (ranges f a D) ≤ L^10 := by
  intro L
  have h := raw w letters io ko js f a D ε
  have big : 2 ≤ L := (tis_two w letters io ko js f a ε).trans h
  have low : Fintype.card K ≤ L := by
    classical
    exact ko.length.ge.trans ((tis_ko w letters io ko js f a ε).trans h)
  have first : 2 * tableInputSize w letters io ko js f a ε ≤ L := Nat.le_add_right _ _
  refine (Nat.add_le_add first (show certificateSize D (ranges f a D) ≤
    L * (L + (L+1+(L+L)+1)) from ?_)).trans ?_
  · unfold certificateSize
    refine (sum_le_sum fun i _ => Nat.add_le_add (multiplier w letters io ko js f a D ε i)
      (Nat.add_le_add_right (size_range w letters io ko js f a D ε i) 1)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ low
  · have : Fact (2 ≤ L) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 L 1 0 := ⟨by simp⟩
    exact Pw.bound1 L _ big (by decide)

theorem store_cost :
    let L := inputSize w letters io ko js f a D ε
    (store letters io ko js f a D).cost ≤ L^42 := by
  intro L
  have h : tableInputSize w letters io ko js f a ε ≤ L := raw w letters io ko js f a D ε
  have hk := (tis_ko w letters io ko js f a ε).trans h
  have big := (tis_two w letters io ko js f a ε).trans h
  refine (cmapM_cost _ _ (c:=scorePrice L + (L+L+(L+1+(L+L))+1)) ?_).trans
    ((Nat.mul_le_mul_right _ hk).trans (total_power big))
  intro i _
  have hd := multiplier w letters io ko js f a D ε i
  have fee := compute_cost f a D letters io js i hd
    ((tis_bits w letters io ko js f a ε).trans (Nat.le_add_right _ _))
    ((tis_js w letters io ko js f a ε i).trans h) ((tis_io w letters io ko js f a ε).trans h)
    (fun j => (tis_letters w letters io ko js f a ε j).trans h)
  simp only [bind_cost,tick_cost,pure_cost,compute_val,Nat.add_zero]
  exact Nat.add_le_add fee (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hk hd) (size_range w letters io ko js f a D ε i)) 1)

end ThresholdCounting.Certified.Automatic
