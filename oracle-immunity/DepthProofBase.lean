module
public import DepthProofTrim
public import DepthProofBias

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Word Finset Filter
open scoped Classical
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def hit (side : Bool) (x : ι → Bool) := if ∃ i, x i = true then side else !side

theorem agree_hit {r : ℕ} {f : TestFn ι} {side : Bool} (hf : Cert r (!side) f)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (ε : ℝ)
    (hε : 0 ≤ ε) (hu : ∀ i, p i ≤ ε) :
    ∑ x, wt (fun i => coin (p i)) x * ind (f x = hit side x) ≤
      1/2 + |(∏ i, (1-p i)) - 1/2| + r * ε := by
  let a : ι → Bool := fun _ => false
  let q := wt (fun i => coin (p i))
  have hq : ∀ x, 0 ≤ q x := pos _ (fun i => coin_pos (hp i) (hp' i))
  have hn : ∑ x, q x = 1 := norm _ (fun i => coin_sum _)
  have he : ∑ x, q x * ind (a = x) = ∏ i, (1-p i) := by
    simp [ind,mul_ite,q,wt,a,coin]
  have hz (x) : hit side x = if a = x then !side else side := by
    by_cases h : ∃ i, x i = true
    · have e : a ≠ x := by rintro rfl; simp [a] at h
      simp [hit,h,e]
    · have e : a = x := funext (fun i => (Bool.eq_false_iff.mpr (fun ht => h ⟨i,ht⟩)).symm)
      simp [hit,h,e]
  have hr : 0 ≤ r * ε := by positivity
  by_cases h : f a = !side
  · obtain ⟨s,hs,hf'⟩ := hf a h
    have hb := union_bound q hq s (fun i x => x i = true) ε (fun i _ => by
      unfold q
      rw [marginal _ (fun _ => coin_sum _) i (fun b => ind (b = true))]
      simpa [coin,ind] using hu i)
    calc
      _ ≤ ∑ x, q x * (ind (a = x) + ind (∃ i ∈ s, x i = true)) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hq x)
        by_cases e : a = x
        · rw [ind_yes e]; exact (ind_le _).trans (le_add_of_nonneg_right (ind_pos _))
        by_cases e' : ∃ i ∈ s, x i = true
        · rw [ind_yes e']; exact (ind_le _).trans (le_add_of_nonneg_left (ind_pos _))
        have hv := hf' x (fun i hi => Bool.eq_false_iff.mpr (fun ht => e' ⟨i,hi,ht⟩))
        rw [hz,ite_eq_right e,hv,ind_no e,ind_no e']; simp
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,he]
        have := hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s.card:ℝ) ≤ r) hε)
        linarith [le_abs_self ((∏ i, (1-p i))-1/2)]
  · calc
      _ ≤ ∑ x, q x * (1 - ind (a = x)) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hq x)
        by_cases e : a = x
        · subst x; rw [hz]; simp [h]
        · rw [ind_no e,sub_zero]; exact ind_le _
      _ ≤ _ := by
        simp only [mul_sub,mul_one,sum_sub_distrib,he,hn]
        linarith [neg_le_abs ((∏ i, (1-p i))-1/2)]

/-- Mask for the initial projection, sampled conditioned on not being the all-ones row. -/
def mask (m : ℕ) (x : Fin m → Bool) := if x = (fun _ => true) then (0:ℝ) else δ m / (1-δ m)

theorem fair_wt (m : ℕ) (x : Fin m → Bool) : wt (fun _ => coin (1/2)) x = δ m := by
  have e (b : Bool) : coin (1/2) b = 1/2 := by cases b <;> norm_num [coin]
  simp only [wt,e,prod_const,card_univ,Fintype.card_fin,δ]

theorem mask_pos {m : ℕ} (x : Fin m → Bool) : 0 ≤ mask m x := by
  unfold mask; split
  · exact le_rfl
  · exact div_nonneg (δpos m).le (sub_nonneg.mpr (δone m))

theorem mask_sum {m : ℕ} (hm : 1 ≤ m) : ∑ x, mask m x = 1 := by
  have hδ : δ m < 1 := (δmono hm).trans_lt (by norm_num [δ])
  have h (x : Fin m → Bool) : mask m x =
      (wt (fun _ => coin (1/2)) x - if x = (fun _ => true) then δ m else 0)/(1-δ m) := by
    rw [fair_wt]; unfold mask; split <;> simp
  simp only [h,← sum_div,sum_sub_distrib,Fintype.sum_ite_eq',norm _ (fun _ => coin_sum _)]
  exact div_self (by linarith)

def draw {m : ℕ} (x : Fin m → Bool) (b : Bool) : Fin m → Bool := if b then fun _ => true else x

theorem split_row {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    wt (fun _ => coin (1/2)) x = ∑ y, mask m y * ∑ b, coin (δ m) b * ind (draw y b = x) := by
  have hδ : δ m < 1 := (δmono hm).trans_lt (by norm_num [δ])
  rw [fair_wt]
  have e (y : Fin m → Bool) : (∑ b, coin (δ m) b * ind (draw y b = x)) =
      δ m * ind ((fun _ => true) = x) + (1-δ m) * ind (y = x) := by rw [Fintype.sum_bool]; rfl
  simp only [e,mul_add,sum_add_distrib,← sum_mul,mask_sum hm,one_mul]
  by_cases hx : x = (fun _ => true)
  · subst x; simp [ind,mul_ite,mask]
  · simp [ind,mul_ite,mask,hx,Ne.symm hx,div_mul_cancel₀ _ (show 1-δ m ≠ 0 by linarith)]

def tribes {m : ℕ} (side : Bool) (x : ι × Fin m → Bool) :=
  if ∃ i, ∀ j, x (i,j) = true then side else !side

theorem tribes_bound {m r : ℕ} (hm : 1 ≤ m) {f : TestFn (ι × Fin m)} {side : Bool}
    (hf : Cert r (!side) f) :
    fair (fun x => ind (f x = tribes side x)) ≤
      1/2 + |(1-δ m)^Fintype.card ι - 1/2| + r * δ m := by
  let C := 1/2 + |(1-δ m)^Fintype.card ι - 1/2| + r * δ m
  rw [fair_rows,disintegrate _ (fun _ => mask m) (fun _ _ => coin (δ m)) (fun _ => draw)
    (fun _ => split_row hm)]
  have hn : ∑ x, wt (fun _ : ι => mask m) x = 1 := norm _ (fun _ => mask_sum hm)
  refine le_trans (b := ∑ x, wt (fun _ : ι => mask m) x * C) ?_ (by rw [← sum_mul,hn,one_mul])
  apply sum_le_sum
  intro y _
  by_cases hy : ∃ i, y i = fun _ => true
  · obtain ⟨i,hi⟩ := hy
    have he : wt (fun _ : ι => mask m) y = 0 := prod_eq_zero (mem_univ i) (by simp [hi,mask])
    rw [he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (pos _ (fun _ => mask_pos) _)
  let σ : (ι → Bool) → ι × Fin m → Bool := fun x i => draw (y i.1) (x i.1) i.2
  have hσ : Project σ := fun i => Or.inr ⟨i.1,fun x z h => by simp only [σ,h]⟩
  have hg : Cert r (!side) (fun x => f (σ x)) := Thin.project (w := 1) (k := 0) hσ hf
  have ht (x : ι → Bool) : tribes side (σ x) = hit side x := by
    have e (i) : (∀ j, draw (y i) (x i) j = true) ↔ x i = true := by
      have he : ¬∀ j, y i j = true := fun h => hy ⟨i,funext h⟩
      cases h : x i <;> simp [draw,he]
    simp only [tribes,σ,e,hit]
  have h := agree_hit hg (fun _ => δ m) (fun _ => (δpos m).le) (fun _ => δone m)
    (δ m) (δpos m).le (fun _ => le_rfl)
  simp only [prod_const,card_univ,← ht] at h
  exact h

#print axioms tribes_bound
end Oracle.PH.Depth
end
