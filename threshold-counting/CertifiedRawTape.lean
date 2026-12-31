module

public import CertifiedRawSetup

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Counted Finset ProductPanel Automatic

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ}
    [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (ε : ℚ)

/-- Canonical choices, used in the specification only. -/
abbrev D := commonDen (frac f a)
abbrev U := ranges f a (D f a)

theorem minimal (i : K) (n : ℕ) : widths f a i + 2 ≤ n ↔ 2 ≤ n ∧ 2*U f a i < 2^n := by
  unfold U D
  rw [exact_range]
  exact extraBits_minimal _ _

variable [Fintype K]

theorem payload :
    let L := tableInputSize w letters io ko js f a ε
    certificateSize (D f a) (U f a) ≤ L*(2*(2*L+1)+(2*L+1)) := by
  intro L
  have bits : tableBits f a ≤ 2*L := tis_bits w letters io ko js f a ε
  have count : Fintype.card K ≤ L := by
    classical
    exact ko.length.ge.trans (tis_ko w letters io ko js f a ε)
  have each (i : K) : scalarBits (D f a i : ℚ) + (extraBits (U f a i)+1) ≤ 2*(2*L+1)+(2*L+1) := by
    have den : D f a i ≤ 2^(2*L) := (commonDen_le f a i).trans (two_pow_mono bits)
    have width : extraBits (U f a i) ≤ 2*L := by
      unfold U D
      rw [exact_range]
      exact (width_le_tableV f a i).trans ((tableV_le f a i).trans bits)
    exact Nat.add_le_add (Fits.nat den).bits (Nat.add_le_add_right width 1)
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ count

lemma augmented :
    let L := tableInputSize w letters io ko js f a ε
    2*L + certificateSize (D f a) (U f a) ≤ L^10 := by
  intro L
  have big : 2 ≤ L := tis_two w letters io ko js f a ε
  refine (Nat.add_le_add_left (payload w letters io ko js f a ε) (2*L)).trans ?_
  have : Fact (2 ≤ L) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  exact Pw.bound1 L _ big (by decide)

variable [∀ i, DecidableEq (A i)] [DecidableEq K]

/-- The raw setup writes an aligned array of pairs. Charge each written
integer, even for the range zero, and a full key width per record. -/
def prepare : Counted (K → ℕ × ℕ) := do
  let tape ← setup letters io ko js f a
  tick (tape.map fun p => ko.items.length+1+(scalarBits (p.1:ℚ)+(extraBits p.2+1))).sum
  pure (scales ko tape)

omit [Fintype K] in
lemma prepare_val : (prepare letters io ko js f a).val = fun i => (D f a i,U f a i) :=
  setup_val letters io ko js f a

lemma prepare_cost [Fintype I] :
    let L := tableInputSize w letters io ko js f a ε
    (prepare letters io ko js f a).cost ≤ L^61 := by
  intro L
  have big : 2 ≤ L := tis_two w letters io ko js f a ε
  have h := setup_cost w letters io ko js f a ε
  have layout : (setup letters io ko js f a).val = ko.items.map (fun i => (D f a i,U f a i)) := by
    simp only [setup,bind_val,cmapM_val,pair_val,D,U]
  have sum : (((setup letters io ko js f a).val.map fun p =>
      ko.items.length+1+(scalarBits (p.1:ℚ)+(extraBits p.2+1))).sum) ≤ L^60 := by
    rw [layout,List.map_map]
    simp only [Function.comp_def]
    rw [Order.sum_eq,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    have cap : ko.items.length ≤ L := tis_ko w letters io ko js f a ε
    have num := ko.length.ge.trans cap
    refine (Nat.add_le_add (Nat.mul_le_mul num (Nat.add_le_add_right cap 1))
      (payload w letters io ko js f a ε)).trans ?_
    have : Fact (2 ≤ L) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 L 1 0 := ⟨by simp⟩
    exact Pw.bound1 L _ big (by decide)
  simp only [prepare,bind_cost,tick_cost,pure_cost,Nat.add_zero]
  rw [pow_succ]
  exact (Nat.add_le_add h sum).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

end ThresholdCounting.Certified.Raw
