module

public import QueryTail
public import LadderScale

@[expose] public section
noncomputable section
namespace Multi.QueryTail
open Multi.ParityEdges Classical Finset Filter Asymptotics

variable {b p : ℕ}

def strings (ts : List (QueryTree b p)) (x : Cube b) := output (ts.map compileTree) x

def separates (ts : List (QueryTree b p)) :=
  ∀ x y, strings ts x = strings ts y → parity x = parity y

def images (ts : List (QueryTree b p)) (c : Bool) := (side b c).image (strings ts)

private theorem full_bias (hb : 0 < b) {ts : List (QueryTree b p)} (sep : separates ts) (c : Bool) :
    |prob false (accepted (ts.map compileTree) (images ts c)) -
      prob true (accepted (ts.map compileTree) (images ts c))| = 1 := by
  have event : accepted (ts.map compileTree) (images ts c) = side b c := by
    ext x
    constructor
    · intro h
      obtain ⟨y,mem,eq⟩ := mem_image.mp (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,(sep y x eq).symm.trans (mem_filter.mp mem).2⟩
    · exact fun hx => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
  have all (d : Bool) : prob d (side b d) = 1 := by
    rw [prob,inter_self,side_card hb]; exact div_self (by positivity)
  have zero (d e : Bool) (ne : d ≠ e) : prob d (side b e) = 0 := by
    have empty : side b d ∩ side b e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x h
      obtain ⟨left,right⟩ := mem_inter.mp h
      exact ne ((mem_filter.mp left).2.symm.trans (mem_filter.mp right).2)
    rw [prob,empty,card_empty,Nat.cast_zero,zero_div]
  rw [event]
  cases c
  · rw [all,zero _ _ (by decide)]; norm_num
  · rw [zero _ _ (by decide),all]; norm_num

/-- A finite form of the two-sided image bound. The estimates on the
    overhead terms do not involve the cardinality of the output range. -/
theorem image_lower (hp : 1 ≤ p) (pb : p ≤ b) (ts : List (QueryTree b p))
    (nonempty : ts ≠ []) (sep : separates ts)
    (low : (p:ℝ) + Real.logb 2 ts.length ≤ b/100)
    (scale : Real.logb 2 (2*b/(p:ℝ)) ≤ (2*b/(p:ℝ))/128) (c : Bool) :
    (2:ℝ)^((b:ℝ)/(32*p)) ≤ (images ts c).card := by
  have hb : 0 < b := hp.trans pb
  have size : (side b c).Nonempty := card_pos.mp (by rw [side_card hb]; positivity)
  have yes : (images ts c).Nonempty := size.image _
  have bias := adaptive_query_bias hb p hp pb ts nonempty (images ts c) yes
  dsimp only at bias
  rw [full_bias hb sep c] at bias
  have pr : (0:ℝ) < p := by positivity
  have br : (0:ℝ) < b := by positivity
  have kr : (0:ℝ) < (images ts c).card := Nat.cast_pos.mpr yes.card_pos
  have lb : 0 ≤ Real.logb 2 ts.length := Real.logb_nonneg (by norm_num)
    (Nat.one_le_cast.mpr (List.length_pos_of_ne_nil nonempty))
  rw [le_div_iff₀ br,show (2:ℝ)*(images ts c).card*b/p =
      (images ts c).card*(2*b/(p:ℝ)) by ring,Real.logb_mul kr.ne' (by positivity)] at bias
  rw [← Real.le_logb_iff_rpow_le (by norm_num) kr,div_le_iff₀ (by positivity)]
  have cost := mul_le_mul_of_nonneg_left scale pr.le
  rw [show (p:ℝ)*(2*b/(p:ℝ)/128) = b/64 by field_simp; ring] at cost
  linarith

private theorem scale_start : ∃ N : ℝ, 1 ≤ N ∧ ∀ x ≥ N, Real.logb 2 x ≤ x/128 := by
  have lim : (fun x : ℝ => Real.logb 2 x) =o[atTop] (fun x => x) := by
    simpa only [Real.logb,Real.rpow_one,div_eq_inv_mul] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).const_mul_left (Real.log 2)⁻¹
  obtain ⟨N,fromN⟩ := eventually_atTop.1 (lim.bound (by norm_num : (0:ℝ) < 1/128))
  refine ⟨max 1 N,le_max_left _ _,fun x hx => ?_⟩
  have h := fromN x ((le_max_right _ _).trans hx)
  rw [Real.norm_of_nonneg (by linarith [(le_max_left _ _).trans hx] : 0 ≤ x)] at h
  exact (Real.le_norm_self _).trans (h.trans_eq (by ring))

/-- Paper, Theorem 12: if p+log₂ M=o(b), each side separately realizes
    at least 2^(b/(32p)) strings. No bound on M as a function of p is used. -/
theorem parity_images {ι : Type*} {l : Filter ι} {b p : ι → ℕ}
    (ts : ∀ i, List (QueryTree (b i) (p i)))
    (ok : ∀ᶠ i in l, 1 ≤ p i ∧ p i ≤ b i ∧ ts i ≠ [] ∧ separates (ts i))
    (small : (fun i => (p i:ℝ) + Real.logb 2 (ts i).length) =o[l] (fun i => (b i:ℝ))) :
    ∀ᶠ i in l, ∀ c, (2:ℝ)^((b i:ℝ)/(32*p i)) ≤ (images (ts i) c).card := by
  obtain ⟨N,hN,start⟩ := scale_start
  have np : 0 < N := by linarith
  filter_upwards [ok,small.bound (by norm_num : (0:ℝ) < 1/100),
    small.bound (show (0:ℝ) < 1/N by positivity)] with i h rate narrow
  obtain ⟨hp,pb,ne,sep⟩ := h
  have lp : 0 ≤ Real.logb 2 (ts i).length := Real.logb_nonneg (by norm_num)
    (Nat.one_le_cast.mpr (List.length_pos_of_ne_nil ne))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (p i:ℝ) + Real.logb 2 (ts i).length),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at rate narrow
  intro c
  apply image_lower hp pb _ ne sep (by linarith) _ c
  apply start
  change N ≤ 2 * (b i : ℝ) / (p i : ℝ)
  rw [le_div_iff₀ (by positivity)]
  rw [one_div,inv_mul_eq_div,le_div_iff₀ np] at narrow
  nlinarith [mul_nonneg lp np.le,Nat.cast_nonneg (α := ℝ) (b i)]

end Multi.QueryTail
