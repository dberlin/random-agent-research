module

public import PachRefineMomentTail
public import PachRowsPrice

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
variable {d : ℕ} {lam : ℝ}

def topSlots (d k : ℕ) := univ.filter fun i : Fin d => d-k ≤ i.val

def residualLog (t a : ℝ) := log a-log (1+t*a)

lemma top_size {k : ℕ} (small : k ≤ d) : (topSlots d k).card = k := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin d => i.val < d-k)
  simp only [not_lt,Fin.card_filter_val_lt,card_univ,Fintype.card_fin] at h
  unfold topSlots
  omega

lemma top_clear {A : Mat d} (h : A.IsHermitian) (b : ℝ) {k : ℕ}
    (size : (bottom h b).card + k ≤ d) : Disjoint (bottom h b) (topSlots d k) := by
  refine disjoint_left.mpr fun i hi ti => ?_
  have subset : univ.filter (fun j : Fin d => j.val < i.val+1) ⊆ bottom h b := by
    intro j hj
    have le : j ≤ i := Nat.le_of_lt_succ (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(Tuple.monotone_sort h.eigenvalues le).trans_lt (mem_filter.mp hi).2⟩
  have bound := card_le_card subset
  rw [Fin.card_filter_val_lt] at bound
  have le := (mem_filter.mp ti).2
  omega

lemma log_ratio_lower {a v : ℝ} (lp : 0 < lam) (vp : 0 < v) (le : v ≤ a) :
    log v-lam*v ≤ residualLog lam a := by
  have ap := vp.trans_le le
  have ra : 0 < 1+lam*a := by positivity
  have rv : 0 < 1+lam*v := by positivity
  have cmp : v/(1+lam*v) ≤ a/(1+lam*a) := (div_le_div_iff₀ rv ra).mpr (by linarith only [le])
  have h := log_le_log (div_pos vp rv) cmp
  rw [log_div vp.ne' rv.ne',log_div ap.ne' ra.ne'] at h
  unfold residualLog
  linarith only [h,log_le_sub_one_of_pos rv]

lemma top_credit {A Y : Mat d} {v : Fin d → Vec d} {w : Vec d} {I K : Finset (Fin d)}
    (ha : A.IsHermitian) (hy : Y.PosSemidef) (le : (A-Y).PosSemidef)
    (ki : K ⊆ I) (norm : ∀ i ∈ I \ K, ‖toLp 2 (v i)‖ ≤ 1) (wp : ∀ i, 0 < w i)
    (keep : (Y-∑ i ∈ K, w i • vecMulVec (v i) (v i)).PosSemidef)
    {G : ℝ} (pos : exp G ≤ (rowGram v I).det) (lp : 0 < lam) :
    G+(∑ i ∈ K, log (w i))-lam*Y.trace ≤
      ∑ i ∈ topSlots d K.card, residualLog lam (sorted ha i) := by
  let R := topSlots d K.card
  let b := sorted hy.isHermitian
  have prod : exp G * (∏ i ∈ K, w i) ≤ ∏ i ∈ R, b i :=
    (mul_le_mul_of_nonneg_right pos (prod_nonneg fun i _ => (wp i).le)).trans
      (retained_gram_le_top_product hy ki norm (fun i _ => (wp i).le) keep)
  have init := mul_pos (exp_pos G) (prod_pos (s := K) fun i _ => wp i)
  have nn (i) : 0 ≤ b i := hy.eigenvalues_nonneg _
  have nz := prod_ne_zero_iff.mp (init.trans_le prod).ne'
  have pay := log_le_log init prod
  rw [log_mul (exp_pos _).ne' (prod_pos (s := K) fun i _ => wp i).ne',log_exp,
    log_prod (fun i _ => (wp i).ne'),log_prod nz] at pay
  have cost : ∑ i ∈ R, b i ≤ Y.trace := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => nn i)).trans_eq ?_
    unfold b sorted
    rw [Equiv.sum_comp (Tuple.sort hy.isHermitian.eigenvalues) hy.isHermitian.eigenvalues,
      hy.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have le' (i) : b i ≤ sorted ha i := by
    have step := sorted_eigenvalues_dominate ha hy.isHermitian zero_le_one (by rwa [one_smul]) i
    rw [one_mul] at step
    exact step
  have sum := sum_le_sum (s := R) fun i hi => log_ratio_lower lp
    (lt_of_le_of_ne (nn i) (Ne.symm (nz i hi))) (le' i)
  rw [sum_sub_distrib,← Finset.mul_sum] at sum
  exact (sub_le_sub pay (mul_le_mul_of_nonneg_left cost lp.le)).trans sum

end PachSelection.Refine
