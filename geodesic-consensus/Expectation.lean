module

public import Layer

@[expose] public section

namespace GeodesicConsensus
open Finset Real
open scoped Classical
noncomputable section

/-- The scale T^(1/5) / (log₂(2T))^(2/5). -/
def growth (T : ℕ) : ℝ := (T:ℝ)^((1:ℝ)/5) / (ell T)^((2:ℝ)/5)

lemma growth_fifth {T : ℕ} (pos : 1 ≤ T) : growth T ^ 5 * ell T ^ 2 = T := by
  have q := ell_ge (show (1:ℝ) ≤ T by exact_mod_cast pos)
  have ep : 0 < ell T := by linarith
  unfold growth
  rw [div_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ T),← Real.rpow_mul_natCast ep.le]
  norm_num
  field_simp

set_option maxRecDepth 4096 in
/-- The cost at the integer part of twice the mean suffices, without a
separate large-T cutoff for rounding the target quantile. -/
lemma growth_of_bill {T K : ℕ} {E : ℝ} (pos : 1 ≤ T) (mean : 1 ≤ E)
    (cap : (K:ℝ) ≤ 2*E) (cost : (2:ℝ)^(-142:ℤ)*T < bill K (1/2)) :
    growth T / 2^32 ≤ E := by
  have ep : 1 ≤ ell T := ell_ge (by exact_mod_cast pos)
  have value : weightPrice K (1/2) ≤ 6*E := by
    unfold weightPrice price; norm_num
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show (0:ℝ) ≤ K by positivity]
  have q : 1 ≤ weightPrice K (1/2) := weightPrice_ge K ⟨by norm_num,by norm_num⟩
  have low : 0 < E := by linarith
  have billBound : (T:ℝ) ≤ (2^32 * E)^5 * ell T ^ 2 := by
    by_cases large : weightPrice K (1/2) ≤ T
    · have bound : bill K (1/2) ≤ 3*E * (6*E)^4 * ell T^2 := by
        have p := ell_ge q
        have wp : 0 < weightPrice K (1/2) := by linarith
        have ep' : 0 < ell (weightPrice K (1/2)) := by linarith
        have kc : (K:ℝ)+1 ≤ 3*E := by linarith
        have first := mul_le_mul kc (pow_le_pow_left₀ wp.le value 4) (by positivity) (by positivity)
        exact mul_le_mul first (pow_le_pow_left₀ ep'.le (ell_mono wp large) 2)
          (by positivity) (by positivity)
      norm_num at cost
      linarith only [cost,bound,show 0 ≤ E^5*ell T^2 by positivity]
    · have e : (6*E:ℝ) ≤ (2^32*E)^5 := by
        apply le_trans (b := 2^32*E) (by linarith)
        exact le_self_pow₀ (by linarith) (by norm_num)
      exact le_trans (by linarith : (T:ℝ) ≤ (2^32*E)^5)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ep))
  rw [div_le_iff₀ (by norm_num),mul_comm E]
  apply le_of_not_gt
  intro bad
  have el : 0 < ell T := by linarith
  have strict := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ bad (by positivity) (by norm_num : (5:ℕ) ≠ 0))
    (show 0 < ell T ^ 2 by positivity)
  rw [growth_fifth pos] at strict
  exact not_lt_of_ge billBound strict

variable {J : Type} [Fintype J] [DecidableEq J] {f : Word J → Bool} {T w : ℕ}

lemma Consensus.one (h : Consensus f T) (x : Word J) : 1 ≤ W f x := by
  let y := fun _ : J => !(f x)
  have opposite : f y = !(f x) := h y _ (by simp [dissent,y])
  have paid := endpoint_cost f x (route x y)
  rw [route_walk,opposite] at paid
  have e : jump (f x) (!(f x)) = 1 := by cases f x <;> rfl
  rw [e] at paid
  exact paid.trans (prefix_le f x (route_unique ..))

def uniformOn (S : Finset (Word J)) (g : Word J → ℝ) := (∑ x ∈ S, g x)/S.card

lemma uniform_fair (g : Word J → ℝ) : uniformOn univ g = fair g := by
  have h := fair_const (I := J) 1
  unfold fair at h ⊢
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have p : (0:ℝ) < (univ : Finset (Word J)).card := by positivity
  unfold uniformOn
  rw [div_eq_iff p.ne',mul_right_comm,h,one_mul]

lemma Consensus.mean (h : Consensus f T) (pos : 1 ≤ T) (S : Finset (Word J)) (ne : S.Nonempty)
    (tail : ∀ K, bill K (1/2) ≤ (2:ℝ)^(-142:ℤ)*T → uniformOn S (fun x => bit (W f x ≤ K)) < 1/2) :
    growth T / 2^32 ≤ uniformOn S (fun x => (W f x:ℝ)) := by
  let E := uniformOn S (fun x => (W f x:ℝ))
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have mean : 1 ≤ E := by
    unfold E uniformOn; rw [le_div_iff₀ p,one_mul]
    simpa using sum_le_sum (s := S) (f := fun _ => (1:ℝ)) (g := fun x => (W f x:ℝ))
      (fun x _ => by exact_mod_cast h.one x)
  let K := ⌊2*E⌋₊
  have cap : (K:ℝ) ≤ 2*E := Nat.floor_le (by linarith)
  have above : 2*E < (K:ℝ)+1 := Nat.lt_floor_add_one _
  apply growth_of_bill pos mean cap
  by_contra! small
  have rare := tail K small
  have point (x : Word J) (_ : x ∈ S) : ((K:ℝ)+1)*(1-bit (W f x ≤ K)) ≤ (W f x:ℝ) := by
    by_cases e : W f x ≤ K
    · rw [bit_true e]; simp
    · rw [bit_false e,sub_zero,mul_one]; exact_mod_cast Nat.lt_of_not_ge e
  have lower := sum_le_sum point
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at lower
  have lower' : ((K:ℝ)+1)*(1-uniformOn S (fun x => bit (W f x ≤ K))) ≤ E := by
    unfold E uniformOn
    have scaled := div_le_div_of_nonneg_right lower p.le
    rw [mul_div_assoc,sub_div,div_self p.ne'] at scaled
    exact scaled
  nlinarith [show (0:ℝ) ≤ K by positivity]

theorem Consensus.fair_mean (h : Consensus f T) (pos : 1 ≤ T) :
    growth T / 2^32 ≤ fair (fun x => (W f x:ℝ)) := by
  rw [← uniform_fair]
  apply h.mean pos _ univ_nonempty
  intro K small
  rw [uniform_fair]
  exact h.fair_tail ⟨by norm_num,by norm_num⟩ small

omit [DecidableEq J] in
lemma layer_nonempty (hw : w ≤ Fintype.card J) : (layer J w).Nonempty := by
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := w) (by simpa using hw)
  refine ⟨fun j => decide (j ∈ S),mem_layer.mpr ?_⟩
  rw [ones_card,Fintype.card_subtype]
  simpa using size

theorem Consensus.layer_mean (h : Consensus f T) (pos : 1 ≤ T) (hw : w ≤ Fintype.card J)
    (near : 2*((Fintype.card J-2*w)+(2*w-Fintype.card J)) ≤ T) :
    growth T / 2^32 ≤ layerMean w (fun x => (W f x:ℝ)) :=
  h.mean pos _ (layer_nonempty hw) fun _ small => h.layer_tail ⟨by norm_num,by norm_num⟩ small hw near

end
end GeodesicConsensus
