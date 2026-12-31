module
public import MixedCertifiedSketch
public import MixedCertifiedSliceCost

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ProductPanel Counted
variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

private theorem sum_budget {S s : ℕ} (f : ℕ → (Fin n → Bool) → ℕ → Counted ℚ)
    (cost : ∀ j u l, j ≤ n → l ≤ 2*j → (f j u l).cost ≤ S ∧ Fits (f j u l).val s)
    (j : ℕ) (u : Fin n → Bool) (hj : j ≤ n) :
    (cmassEst f j u).cost ≤ sumB (2*n+1) (S+(2*(s+1)+3)^2) s ∧
    Fits (cmassEst f j u).val ((s+1)*(2*n+1)) := by
  have len : (List.range (2*j+1)).length ≤ 2*n+1 := by rw [List.length_range]; omega
  let g (l : ℕ) : Counted ℚ := do
    let a ← f j u l
    if l % 2 = 0 then pure a else cneg a
  have each (l) (h : l ∈ List.range (2*j+1)) :
      (g l).cost ≤ S+(2*(s+1)+3)^2 ∧ Fits (g l).val s := by
    obtain ⟨work,fit⟩ := cost j u l hj (Nat.le_of_lt_succ (List.mem_range.mp h))
    simp only [g,bind_cost,bind_val]
    split
    · exact ⟨Nat.add_le_add work (Nat.zero_le _),fit⟩
    · exact ⟨Nat.add_le_add work (opCost_zero_le fit),fit.neg⟩
  exact ⟨csum_cost' g _ len (fun l h => (each l h).1) (fun l h => (each l h).2),
    csum_fits' g _ len (fun l h => (each l h).2)⟩

private theorem search_budget {X E S : ℕ} (big : 2 ≤ X) (exp : 1 ≤ E) (size : n ≤ X)
    (eps : scalarBits τ ≤ X) (inv : ⌈1/τ⌉₊ ≤ X) (pos : 0 < τ)
    (f : ℕ → (Fin n → Bool) → ℕ → Counted ℚ) (hS : S ≤ X^(E+50000))
    (cost : ∀ j u l, j ≤ n → l ≤ 2*j → (f j u l).cost ≤ S ∧ Fits (f j u l).val (X^13303))
    (support : ∀ j, j ≤ n →
      (search (fun j u => (cmassEst f j u).val) (3*τ^2/4) j).length ≤ ⌊2/τ^2⌋₊) :
    (csketch f τ).cost ≤ X^(E+50020) := by
  have sums := sum_budget f cost
  have scan := csearch_cost (cmassEst f) (3*τ^2/4) support
    (fun j u hj => (sums j u hj).1) (fun j u hj => (sums j u hj).2) (Fits.of_bits _) n le_rfl
  have last := support n le_rfl
  rw [← csearch_val] at last
  have endCost := (celimFrom_cost (csearch (cmassEst f) (3*τ^2/4) n).val []
    ⟨by simp,by simp⟩).trans (Nat.mul_le_mul_right _ last)
  have retained : ⌊2/τ^2⌋₊ ≤ X^3 := by
    rw [pow_succ' X 2]
    exact (floor_two_div_sq τ pos).trans (Nat.mul_le_mul big (Nat.pow_le_pow_left inv 2))
  have bound : scalarBits (3*τ^2/4) ≤ X^5 := by
    rw [pow_succ X 4]
    exact (thr_bits τ).trans (le_trans (b:=14*X) (by omega)
      (Nat.mul_le_mul_right _ (pw_const big (by decide))))
  simp only [csketch,bind_cost,searchThreshold_val]
  exact (Nat.add_le_add le_rfl (Nat.add_le_add scan endCost)).trans
    (sketch_arith big exp size retained bound hS (searchThreshold_cost big eps))

/-- The same run whose reduced basis, period kernel and decoding property
    are established by `recovery`. The oracle is at read 2R, not R. -/
theorem run_cost (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (one : τ ≤ 1) :
    (run P D U O q jo ht).cost ≤
      (msize P q τ + Certified.certificateSize D U)^(2*mSketchExpo O d q) := by
  let H := base P D U q τ
  obtain ⟨two,nH,_,eps,inv⟩ := base_le P D U q τ
  have widen : H ≤ H^2 := Nat.le_self_pow (by decide) _
  have acc := accurate P D U O q jo ht hd hu hr one
  have levels (j) (hj : j ≤ n) :
      (search (estimator P D U O q jo ht) (3*τ^2/4) j).length ≤ ⌊2/τ^2⌋₊ := by
    apply Nat.le_floor
    have level := search_length acc (sum_fR_sq P) one ht j hj
    rw [← show ((2/τ^2:ℚ):ℝ) = 2/(τ:ℝ)^2 by push_cast; rfl] at level
    exact_mod_cast level
  change _ ≤ H^(2*mSketchExpo O d q)
  rw [pow_mul]
  have each := slice_cost P D U O q jo ht hd hu hr one
  dsimp only at each
  have total := search_budget (X := base P D U q τ ^ 2) (E := sliceExpo O d q)
    (two.trans widen) (expo_pos (d:=d) O q) (nH.trans widen)
    (eps.trans widen) (inv.trans widen) ht (slice P D U O q jo ht) le_rfl each levels
  refine total.trans ?_
  refine Nat.pow_le_pow_right (show 0 < H^2 by exact Nat.pow_pos (by omega)) ?_
  unfold sliceExpo mSketchExpo
  rw [Nat.add_mul]
  have h : 1 ≤ 2^max (max 1 d) q := Nat.one_le_two_pow
  omega

end ThresholdCounting.Mixed.CertifiedDouble
