module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGridA
open SignedGaussianKernel

/-! Each entry bounds the whole indicated block of ℓ-cells: use the
first left endpoint and the last right endpoint in the same sum. -/

structure Row where
  start : ℕ
  b : ℕ
  prob : ℕ
  charge : ℕ
  target : ℕ
  lo : ℕ
  hi : ℕ

def Row.band (p : Row) : Band := ⟨p.b,p.prob,p.charge,400,151,500,2048⟩

def Entry (p : Row) (l r v : ℕ) : Prop := v*(p.band.height*S) ≤ 1000000000000*p.band.total l r

def row6 : Row := ⟨6,250,43,170,645251,70,140⟩

theorem cell6_70 : Entry row6 70 70 24972935436 := by unfold Entry; decide +kernel
theorem cell6_71 : Entry row6 71 71 24961189923 := by unfold Entry; decide +kernel
theorem cell6_72 : Entry row6 72 73 24904794596 := by unfold Entry; decide +kernel
theorem cell6_74 : Entry row6 74 76 24836386902 := by unfold Entry; decide +kernel
theorem cell6_77 : Entry row6 77 81 24711886626 := by unfold Entry; decide +kernel
theorem cell6_82 : Entry row6 82 90 24477465630 := by unfold Entry; decide +kernel
theorem cell6_91 : Entry row6 91 105 24108223729 := by unfold Entry; decide +kernel
theorem cell6_106 : Entry row6 106 128 23569240521 := by unfold Entry; decide +kernel
theorem cell6_129 : Entry row6 129 140 23518216974 := by unfold Entry; decide +kernel

def row8 : Row := ⟨8,245,43,170,606596,34,92⟩

theorem cell8_34 : Entry row8 34 34 26221886022 := by unfold Entry; decide +kernel
theorem cell8_35 : Entry row8 35 36 26165628164 := by unfold Entry; decide +kernel
theorem cell8_37 : Entry row8 37 40 26054269561 := by unfold Entry; decide +kernel
theorem cell8_41 : Entry row8 41 48 25835712731 := by unfold Entry; decide +kernel
theorem cell8_49 : Entry row8 49 64 25412069483 := by unfold Entry; decide +kernel
theorem cell8_65 : Entry row8 65 92 24764554851 := by unfold Entry; decide +kernel

def row15 : Row := ⟨15,235,43,170,584550,15,41⟩

theorem cell15_15 : Entry row15 15 15 28546215866 := by unfold Entry; decide +kernel
theorem cell15_16 : Entry row15 16 17 28478795950 := by unfold Entry; decide +kernel
theorem cell15_18 : Entry row15 18 21 28345722535 := by unfold Entry; decide +kernel
theorem cell15_22 : Entry row15 22 29 28085901516 := by unfold Entry; decide +kernel
theorem cell15_30 : Entry row15 30 41 27805276846 := by unfold Entry; decide +kernel

def row30 : Row := ⟨30,226,43,185,579259,8,18⟩

theorem cell30_8 : Entry row30 8 8 31243161178 := by unfold Entry; decide +kernel
theorem cell30_9 : Entry row30 9 10 31160393043 := by unfold Entry; decide +kernel
theorem cell30_11 : Entry row30 11 14 30997333940 := by unfold Entry; decide +kernel
theorem cell30_15 : Entry row30 15 18 30954561370 := by unfold Entry; decide +kernel

def row50 : Row := ⟨50,220,44,185,567322,0,10⟩

theorem cell50_0 : Entry row50 0 0 32847509796 := by unfold Entry; decide +kernel
theorem cell50_1 : Entry row50 1 1 32835953014 := by unfold Entry; decide +kernel
theorem cell50_2 : Entry row50 2 2 32823860268 := by unfold Entry; decide +kernel
theorem cell50_3 : Entry row50 3 3 32811250668 := by unfold Entry; decide +kernel
theorem cell50_4 : Entry row50 4 4 32798126085 := by unfold Entry; decide +kernel
theorem cell50_5 : Entry row50 5 5 32784504160 := by unfold Entry; decide +kernel
theorem cell50_6 : Entry row50 6 6 32770393345 := by unfold Entry; decide +kernel
theorem cell50_7 : Entry row50 7 7 32755799498 := by unfold Entry; decide +kernel
theorem cell50_8 : Entry row50 8 8 32740737344 := by unfold Entry; decide +kernel
theorem cell50_9 : Entry row50 9 9 32725215765 := by unfold Entry; decide +kernel
theorem cell50_10 : Entry row50 10 10 32709240893 := by unfold Entry; decide +kernel

end SphericalCovering.SignedGaussianGridA
