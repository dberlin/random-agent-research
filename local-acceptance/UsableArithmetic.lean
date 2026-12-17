import UsableMargins

/-! Uniform constants for sparse live layers, with no arithmetic or posterior
hypothesis beyond the marked schedule count and the layer-size interval. -/
namespace LocalAcceptance.Sparse
open GrowingBudget (segments cap unitCost)
open GrowingBudget.Entropy (Sizes completions)
noncomputable section

private theorem fits_window {m C a b D : ℕ} (ha : 0 < a) (hb : b = C*a)
    (hd : 16*C ≤ D) : 16*((b+a-1)/a)*(m/D) ≤ m := by
  have ht : (b+a-1)/a ≤ C := by rw [Nat.div_le_iff_le_mul ha, hb]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ht).trans hd)).trans (Nat.mul_div_le m D)

private theorem layer_large {k : ℝ} {M L c : ℕ} (P : Sizes k M (2^M))
    (hl : 32*(2^cap k)^2*c*L ≤ M) : c*L ≤ P.a := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*(2^cap k)^2 by positivity)
  rw [← mul_assoc]
  exact hl.trans (sizes_low P)

private theorem scale_arithmetic {K m L M n colors g H C D : ℕ} {k : ℝ}
    (hk : 1 ≤ k) (hC : C = 2^15*cap k) (hD : D = 16*C)
    (hm : max (K+2) 2 ≤ m) (hl : Nat.clog 2 g + Nat.clog 2 m ≤ L)
    (hn : 2^m ≤ (g*g*(width K m (segments k)+1))^(segments k)*n*2^L)
    (hc : colors ≤ 2^segments k)
    (hB : 32*(2^cap k)^2*(C^2+4*segments k+16*cap k+100)*L ≤ M)
    (hu : M ≤ 2*H*L) (hJ : 2*C*D*(H*L) ≤ m)
    (hM : GrowingBudget.Entropy.q k^32 ≤ 2*(M:ℝ)) :
    let a := ⌊(M:ℝ)/(16*GrowingBudget.Entropy.q k^2)⌋₊
    ∃ s, usable s m (m/D) L H C (2^(16*cap k)) n M colors ∧ s.a = a ∧
      s.u = a + ⌊(GrowingBudget.D k:ℝ)*(8*unitCost k M)⌋₊ ∧ s.v = completions a := by
  obtain ⟨P⟩ := full_sizes hk hM
  have hcap := GrowingBudget.cap_pos hk
  have cp : 4096 ≤ C := by omega
  have dp : 0 < D := by omega
  have hp : 1 ≤ L := by have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < m); omega
  have ha := layer_large P hB
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, mul_assoc 4, mul_assoc 16] at ha
  have hpa : 0 < P.a := by omega
  have hpb : P.b = C*P.a := by rw [P.b_eq,hC]
  have hbd : C*M ≤ m/D := by
    rw [Nat.le_div_iff_mul_le dp]
    calc
      _ ≤ C*(2*H*L)*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = 2*C*D*(H*L) := by ring
      _ ≤ _ := hJ
  have hMm : M ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < C)).trans
    (hbd.trans (Nat.div_le_self _ _))
  have ham := P.live.trans hMm
  have hac : C^2 * Nat.clog 2 m ≤ P.b := by
    have h1 : Nat.clog 2 m ≤ L := by omega
    exact (Nat.mul_le_mul_left (C^2) h1).trans ((by omega : C^2*L ≤ P.a).trans P.order)
  have hp1 : 32*L+32 ≤ P.a := by omega
  have hsl : 4*segments k*L+L+1+16*cap k ≤ P.a := by
    have hc' : cap k ≤ cap k*L := Nat.le_mul_of_pos_right _ hp
    rw [mul_assoc 4]; omega
  have hbc : 3+segments k+P.a+P.b/256 ≤ P.b/64 := by
    have hs : segments k ≤ segments k*L := Nat.le_mul_of_pos_right _ hp
    have h4 := Nat.mul_le_mul_right P.a cp
    omega
  have hres := reserve hk P
  have hquota : (M-P.c).choose P.b ≤ 8*((M-P.c).choose P.b/4) := by omega
  let s : Scale := ⟨M,P.a,P.b,completions P.a,P.c,⌈GrowingBudget.side P.a⌉₊,
    (M-P.c).choose P.b/4, 2^(m-P.a)⟩
  refine ⟨s,⟨rfl,⟨hpa,P.order,hpb.le,hac,(Nat.mul_le_mul_left C P.upper).trans hbd,
    fits_window hpa hpb hD.ge, rows_large _⟩,⟨hu,?_,rows_fit P.margins,?_,?_⟩,?_⟩,
    P.a_eq,?_,?_⟩
  · change 0 < (M-P.c).choose P.b/4; omega
  · exact far_margin (by omega : Nat.clog 2 m ≤ L) hp1 (rows_large P.a)
  · exact column_margin ham hc hbc hquota (sizes_white hk P)
  · exact exception_size ham hsl (schedule_density hm hl hn)
  · exact P.c_eq.trans (by rw [P.a_eq])
  · exact congrArg completions P.a_eq

/-- Usability for all sufficiently large sparse layers, with constants chosen
before the program, schedule, marked set, and layer are known. -/
theorem usable_arithmetic (K : ℕ) :
    let k := (K:ℝ)+1
    let r := segments k
    let q : ℕ := 2^(16*cap k)
    ∃ D C B J' : ℕ, 7 ≤ D ∧ 4096 ≤ C ∧ 16*C ≤ D ∧
      ∀ m L M n colors g H : ℕ, max (K+2) 2 ≤ m → Nat.clog 2 g + Nat.clog 2 m ≤ L →
        2^m ≤ (g*g*(width K m r+1))^r*n*2^L → colors ≤ 2^r → B*L ≤ M →
        M ≤ 2*H*L → J'*(H*L) ≤ m → GrowingBudget.Entropy.q k^32 ≤ 2*(M:ℝ) →
        let a := ⌊(M:ℝ)/(16*GrowingBudget.Entropy.q k^2)⌋₊
        ∃ s, usable s m (m/D) L H C q n M colors ∧ s.a = a ∧
          s.u = a + ⌊(GrowingBudget.D k:ℝ)*(8*unitCost k M)⌋₊ ∧ s.v = completions a := by
  let k := (K:ℝ)+1
  let C := 2^15*cap k
  let D := 16*C
  have hk : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hc : 4096 ≤ C := by unfold C; have := GrowingBudget.cap_pos hk; omega
  refine ⟨D,C,32*(2^cap k)^2*(C^2+4*segments k+16*cap k+100),2*C*D,
    by unfold D; omega,hc,le_rfl,?_⟩
  intro m L M n colors g H hm hl hn hcol hB hu hJ hM
  exact scale_arithmetic hk rfl rfl hm hl hn hcol hB hu hJ hM

#print axioms usable_arithmetic
end
end LocalAcceptance.Sparse
