import Bins
import Balance
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n L : ℕ} {G : Type}

def Safe (s : Finset G) (F : G → Finset (Fin n)) (B : Fin L → Finset (Fin n))
    (a : G → Form n) (m t z : ℝ) (x : Word n) :=
  (∑ g ∈ s, (F g).card * rare m t (a g) x) < z ∧
  ∀ g ∈ s, ∀ j, normCost (a g).w (B j) < 1 → |lin (cut (a g).w (B j)) x| < t

def stageCost (L : ℕ) (W k m t z r : ℝ) :=
  exp ((2*(W/r*(2*(2*t+1)/m))-z/r)/(2*k)) + W * L * (2*exp (-(t^2)/2))

theorem flag_exists {I : Type} (s : Finset I) (P : I → Prop) :
    flag (∃ i ∈ s, P i) ≤ ∑ i ∈ s, flag (P i) := by
  by_cases e : ∃ i ∈ s, P i
  · obtain ⟨i,hi,h⟩ := e
    apply le_trans _ (single_le_sum (s:=s) (f:=fun i => flag (P i)) (fun _ _ => flag_nn _) hi)
    simp [flag,h]; split <;> norm_num
  rw [show flag (∃ i ∈ s, P i) = 0 by simp [flag,e]]
  exact sum_nonneg fun _ _ => flag_nn _

theorem safe_estimate (s : Finset G) (F : G → Finset (Fin n)) (B : Fin L → Finset (Fin n))
    (a : G → Form n) (m t z r W k : ℝ) (hm : 0 < m) (ht : 0 < t) (hr : 0 < r) (hk : 0 < k)
    (hw : (∑ g ∈ s, ((F g).card:ℝ)) ≤ W) (hc : (s.card:ℝ) ≤ W)
    (hf : ∀ g ∈ s, ((F g).card:ℝ) ≤ r) (D : G → Finset (Fin n))
    (hs : ∀ g ∈ s, ∀ i, i ∉ D g → (a g).w i = 0) (hd : ∀ i, (degree s D i:ℝ) ≤ k) :
    av (fun x => flag (¬ Safe s F B a m t z x)) ≤ stageCost L W k m t z r := by
  let f := fun g x => ((F g).card:ℝ)/r * rare m t (a g) x
  have hread (g) (hg : g ∈ s) : Reads (D g) (f g) := by
    intro i hi x; unfold f; rw [rare_reads _ m t _ (hs g hg) i hi x]
  have hf' (g) (hg : g ∈ s) (x) : 0 ≤ f g x ∧ f g x ≤ 1 := by
    unfold f rare flag
    split
    · rw [mul_one]; exact ⟨by positivity, (div_le_one hr).mpr (hf g hg)⟩
    simp
  have he := read_tail s f D hread k hk hd hf' (z/r)
  have mean : ∑ g ∈ s, av (f g) ≤ W/r*(2*(2*t+1)/m) := by
    have hh (g) (hg : g ∈ s) : av (f g) ≤ ((F g).card:ℝ)/r*(2*(2*t+1)/m) := by
      unfold f; rw [av_mul]; exact mul_le_mul_of_nonneg_left (rare_mean _ hm ht) (by positivity)
    refine (sum_le_sum hh).trans ?_
    rw [← sum_mul,← sum_div]; gcongr
  let err := fun g j (x : Word n) => flag (normCost (a g).w (B j) < 1 ∧ t ≤ |lin (cut (a g).w (B j)) x|)
  have errmean (g j) : av (err g j) ≤ 2*exp (-(t^2)/2) := by
    unfold err
    by_cases h : normCost (a g).w (B j) < 1
    · simp only [h,true_and]; exact lin_tail _ t ht (tiny h).1
    simp [flag,h]; positivity
  have total : av (fun x => ∑ g ∈ s, ∑ j, err g j x) ≤ W * L * (2*exp (-(t^2)/2)) := by
    rw [av_sum (f:=fun g x => ∑ j,err g j x)]
    have hh (g) : av (fun x => ∑ j, err g j x) ≤ ∑ _ : Fin L, 2*exp (-(t^2)/2) := by
      rw [av_sum]; exact sum_le_sum fun j _ => errmean g j
    refine (sum_le_sum fun g _ => hh g).trans ?_
    rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]; gcongr
  have point (x : Word n) : flag (¬ Safe s F B a m t z x) ≤
      flag (z/r ≤ ∑ g ∈ s, f g x) + ∑ g ∈ s, ∑ j, err g j x := by
    have nn : 0 ≤ ∑ g ∈ s, ∑ j, err g j x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _
    by_cases h : Safe s F B a m t z x
    · simp only [flag,h,not_true_eq_false,ite_false]; exact add_nonneg (by split <;> norm_num) nn
    rw [show flag (¬ Safe s F B a m t z x) = 1 by simp [flag,h]]
    unfold Safe at h
    push Not at h
    by_cases q : (∑ g ∈ s, (F g).card * rare m t (a g) x) < z
    · obtain ⟨g,hg,j,hj,he⟩ := h q
      apply le_add_of_nonneg_of_le (flag_nn _)
      apply le_trans _ (single_le_sum (f:=fun g => ∑ j,err g j x) (fun _ _ => sum_nonneg fun _ _ => flag_nn _) hg)
      apply le_trans _ (single_le_sum (f:=fun j => err g j x) (fun _ _ => flag_nn _) (mem_univ j))
      simp [err,flag,hj,he]
    apply le_add_of_le_of_nonneg _ nn
    have hs : z/r ≤ ∑ g ∈ s, f g x := by
      simp only [f,div_mul_eq_mul_div,← sum_div]
      exact div_le_div_of_nonneg_right (le_of_not_gt q) hr.le
    simp [flag,hs]
  refine (av_mono point).trans ?_
  rw [av_add]; apply add_le_add _ total
  exact he.trans (exp_le_exp.mpr (by gcongr))

/-- New omissions when all nonconstant balanced gates of moderate fan-in are exposed. -/
def omissions (s : Finset G) (F : G → Finset (Fin n)) (a : G → Form n)
    (t : ℝ) (D B : Finset (Fin n)) (x : Word n) :=
  B ∩ D ∪ s.biUnion fun g =>
    if 2 ≤ (B ∩ F g).card ∧ unstable t (a g) B x then B ∩ F g else ∅

theorem omitted_cost (s : Finset G) (F : G → Finset (Fin n)) (C D : Finset (Fin n))
    (c : Fin n → Fin L) (a : G → Form n) {m t z : ℝ} (x : Word n)
    (hs : ∀ g ∈ s, Scaled (a g).w m) (safe : Safe s F (group C c) a m t z x)
    {k : ℕ} (hL : 0 < L)
    (hc : ∀ g ∈ s, ∀ j, 2 ≤ (group C c j ∩ F g).card →
      L * (group C c j ∩ F g).card ≤ 2*k*(F g).card) :
    (∑ j, ((omissions s F a t D (group C c j) x).card:ℝ)) ≤
      D.card + (2*k/(L:ℝ)*m^2 * (∑ g ∈ s, ((F g).card:ℝ)) + z) := by
  let B := group C c
  let loss := fun g j => if 2 ≤ (B j ∩ F g).card ∧ unstable t (a g) (B j) x then B j ∩ F g else ∅
  have each (j) : ((omissions s F a t D (B j) x).card:ℝ) ≤
      ((B j ∩ D).card:ℝ) + ∑ g ∈ s, ((loss g j).card:ℝ) := by
    exact_mod_cast (card_union_le (B j ∩ D) (s.biUnion fun g => loss g j)).trans
      (Nat.add_le_add_left card_biUnion_le _)
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=s)]
  apply add_le_add
  · simp only [B,group_inter,group_sizes]; exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  apply le_trans _ (add_le_add le_rfl safe.1.le)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g hg => ?_
  let w := (a g).w
  let q := 2*(k:ℝ)/L * (F g).card
  have nn (j) : 0 ≤ q * normCost w (B j) := by unfold q normCost; positivity
  have rn : 0 ≤ rare m t (a g) x := flag_nn _
  have h (j) : ((loss g j).card:ℝ) ≤ q * normCost w (B j) + ((B j ∩ F g).card:ℝ) * rare m t (a g) x := by
    unfold loss; split
    · rename_i he
      obtain ⟨h1,h2⟩ := he
      by_cases e : 1 ≤ normCost w (B j)
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) rn)
        apply le_trans _ (le_mul_of_one_le_right (by unfold q; positivity) e)
        unfold q
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (L:ℝ)]
        exact_mod_cast hc g hg j h1
      have r := (unstable_charge (a g) _ x (hs g hg) (safe.2 g hg j (lt_of_not_ge e)) h2).resolve_left e
      rw [r,mul_one]; exact le_add_of_nonneg_left (nn j)
    · rw [card_empty,Nat.cast_zero]; exact add_nonneg (nn j) (mul_nonneg (by positivity) rn)
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  apply add_le_add
  · simp only [B,normCost,sum_groups]
    have e := (sum_le_sum_of_subset_of_nonneg (subset_univ C)
      (f:=fun i => clip 1 (w i) ^ 2) (fun _ _ _ => sq_nonneg _)).trans (hs g hg).1
    exact (mul_le_mul_of_nonneg_left e (by unfold q; positivity : 0 ≤ q)).trans_eq (by unfold q; ring)
  · simp only [B,group_inter,group_sizes]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) rn

#print axioms safe_estimate
#print axioms omitted_cost
end AlignedCells
