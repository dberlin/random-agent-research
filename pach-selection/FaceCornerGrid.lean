module

public import FaceCornerIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real

/-- Positive prefix sums suffice even if the requested endpoint lies
strictly inside a cell with negative lower bound. -/
theorem mesh_of_prefix {s t : ℝ} (ht : 0 < t) {N : ℕ} (b m : ℕ → ℝ) (hb : b 0 = 0)
    (hm : Monotone b) (hN : t ≤ b N)
    (hl : ∀ i < N, ∀ w ∈ Set.Icc (b i) (b (i+1)), m i ≤ integrand s w)
    (hs : ∀ j ≤ N, 0 < j → 0 < ∑ i ∈ range j, (b (i+1)-b i)*m i) : Mesh s t := by
  classical
  have he : ∃ j, t ≤ b j := ⟨N,hN⟩
  have hi := Nat.find_spec he
  have hj := Nat.find_min' he hN
  have hk : 0 < Nat.find he := Nat.pos_of_ne_zero (fun hz => by rw [hz,hb] at hi; linarith)
  let k := Nat.find he - 1
  have hk' : Nat.find he = k+1 := by unfold k; omega
  have hlt : b k < t := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
  rw [hk'] at hi hj
  let u i := if i ≤ k then b i else t
  have heq (i : ℕ) (h : i ≤ k) : u i = b i := ite_eq_left h
  have hend : u (k+1) = t := ite_eq_right (by omega)
  refine ⟨k+1,u,m,(heq 0 (Nat.zero_le _)).trans hb,hend,?_,?_,?_,?_⟩
  · intro i hi'
    rcases hi'.eq_or_lt with rfl | h
    · rw [hend]; exact ⟨ht.le,le_rfl⟩
    rw [heq i (by omega)]
    exact ⟨hb.symm.trans_le (hm (Nat.zero_le i)),(hm (show i ≤ k by omega)).trans hlt.le⟩
  · intro i hi'
    rw [heq i (by omega)]
    rcases (show i ≤ k by omega).eq_or_lt with h | h
    · rw [h,hend]; exact hlt.le
    rw [heq _ (by omega)]; exact hm (Nat.le_succ i)
  · intro i hi' w hw
    rw [heq i (by omega)] at hw
    refine hl i (by omega) w ⟨hw.1,hw.2.trans ?_⟩
    rcases (show i ≤ k by omega).eq_or_lt with h | h
    · rw [h,hend]; exact hi
    rw [heq _ (by omega)]
  · rw [sum_range_succ,hend,heq k le_rfl]
    have he' : (∑ i ∈ range k, (u (i+1)-u i)*m i) = ∑ i ∈ range k, (b (i+1)-b i)*m i := by
      refine sum_congr rfl fun i hi' => ?_
      have h := mem_range.mp hi'
      rw [heq _ h,heq _ h.le]
    rw [he']
    have hall := hs (k+1) hj (Nat.succ_pos _)
    rw [sum_range_succ] at hall
    rcases le_or_gt (m k) 0 with hn | hp
    · linarith only [hall,mul_le_mul_of_nonpos_right hi hn]
    · exact add_pos_of_nonneg_of_pos (by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h,range_zero,sum_empty]
        · exact (hs k (by omega) h).le) (mul_pos (sub_pos.mpr hlt) hp)

/-- The explicit two-variable endpoint function after eliminating the
common determinant of every principal triangle. -/
def chart (s v : ℝ) :=
  let x := s*(1+5.16*v)
  let y := s*(1-5.16*1.735*v)
  let Z := x*(1+y)/(1-y-2*x^2)
  let U := y+2*x*Z
  2*arccos Z / √(1-x^2) - 1.735*arccos U / √(1-y^2)

lemma integrand_chart {s v : ℝ} (hs : 0 < s) (hs' : s ≤ 0.04) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    integrand s (5.16*s*v) = 2/π * chart s v := by
  let x := s*(1+5.16*v)
  let y := s*(1-5.16*1.735*v)
  have ha : 0 ≤ s*v := mul_nonneg hs.le hv.1
  have hb : s*v ≤ s := mul_le_of_le_one_right hs.le hv.2
  have hx : 0 ≤ x := by unfold x; linarith
  have hx' : x ≤ 0.25 := by unfold x; linarith
  have hy : 0 < 1+y := by unfold y; linarith
  have hy' : y ≤ 0.04 := by unfold y; linarith
  have hp : 0 < 1-y-2*x^2 := by nlinarith only [hy',hx,hx']
  have hc : C x x y = (1+y)*(1-y-2*x^2) := by unfold C; ring
  have hd : C y x x = (1+y)*(1-y-2*x^2) := by unfold C; ring
  have h₁ : score x x y = x*(1+y)/(1-y-2*x^2) := by
    rw [score,hc,N]; field_simp; ring
  have h₂ : score y x x = y+2*x*(x*(1+y)/(1-y-2*x^2)) := by
    rw [score,hd,N]; field_simp; ring
  have he (w : ℝ) : 1-2/π * arcsin w = 2/π * arccos w := by
    rw [Real.arccos]; field_simp
  rw [integrand,show s+5.16*s*v = x by unfold x; ring,
    show s-1.735*(5.16*s*v) = y by unfold y; ring,rate,rate,h₁,h₂,he,he]
  unfold chart
  dsimp only [x,y]
  ring

/-- The remaining endpoint input is only scalar: any fixed mesh enclosing
`chart` on the full rectangle and passing all prefix checks. -/
def Grid (N : ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ i < N, ∀ s v : ℝ, 0 < s → s ≤ 0.04 → v ∈ Set.Icc ((i:ℝ)/N) (((i:ℝ)+1)/N) →
    m i ≤ chart s v) ∧ (∀ j ≤ N, 0 < j → 0 < ∑ i ∈ range j, m i)

theorem mesh_of_grid {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 0.04) (ht : 0 < t) (ht' : t ≤ 5.16*s)
    {N : ℕ} (hN : 0 < N) {m : ℕ → ℝ} (hg : Grid N m) : Mesh s t := by
  let a := 5.16*s
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < (N:ℝ) := by positivity
  let b (i : ℕ) := (i:ℝ)/N*a
  have hm : Monotone b := fun _ _ h => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn.le) ha.le
  have he : b N = a := by unfold b; rw [div_self hn.ne',one_mul]
  refine mesh_of_prefix ht b (fun i => 2/π*m i) (by simp [b]) hm (ht'.trans_eq he.symm) ?_ ?_
  · intro i hi w hw
    have hw₁ := hw.2.trans (hm (show i+1 ≤ N from hi))
    rw [he] at hw₁
    have hw₂ : 0 ≤ w := (show 0 ≤ b i by unfold b; positivity).trans hw.1
    have hv : w/a ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hw₂ ha.le,(div_le_one ha).mpr hw₁⟩
    have hu := integrand_chart hs hs' hv
    change integrand s (a*(w/a)) = _ at hu
    rw [mul_div_cancel₀ w ha.ne'] at hu
    rw [hu]
    refine mul_le_mul_of_nonneg_left (hg.1 i hi s _ hs hs' ⟨(le_div_iff₀ ha).mpr hw.1,
      (div_le_iff₀ ha).mpr ?_⟩) (by positivity)
    simpa only [b,Nat.cast_add,Nat.cast_one] using hw.2
  · intro j hj hj'
    have hd (i : ℕ) : (b (i+1)-b i)*(2/π*m i) = (a/N*(2/π))*m i := by
      unfold b; push_cast; ring
    simp only [hd,← mul_sum]
    exact mul_pos (by positivity) (hg.2 j hj hj')

end PachSelection.Orthant.Disphenoid
