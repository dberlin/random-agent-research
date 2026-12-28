module

public import ApexProfileReduction

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile
open scoped Classical

variable {m : ℕ} {X Y : ℝ}

/-- The last coordinate is the inward distance. All earlier coordinates are
successive differences of ordered coefficients, in transverse scale. -/
def gap (X Y : ℝ) (u : Chart (m+1)) : Chart (m+1) :=
  Fin.snoc (fun i : Fin m => dilation m X Y * (u i.castSucc - u i.succ))
    (exp Y * (1-∑ j, u j))

def chamber (m : ℕ) (X Y : ℝ) := {u ∈ sectionBody m X Y | Antitone u}

def tail (g : Chart (m+1)) (i : Fin (m+1)) :=
  ∑ r : Fin m, if i ≤ r.castSucc then g r.castSucc else 0

def path (g : Chart (m+1)) (i j : Fin (m+1)) :=
  ∑ r : Fin m, if i ≤ r.castSucc ∧ r.castSucc < j then g r.castSucc else 0

def moment (g : Chart (m+1)) := ∑ i, tail g i

def quadratic (g : Chart (m+1)) := (∑ i, ∑ j, path g i j ^ 2) / ((m:ℝ)+2)

def region (m : ℕ) (X Y : ℝ) := {g : Chart (m+1) |
  (∀ i, 0 ≤ g i) ∧ moment g / dilation m X Y + g (Fin.last m) / exp Y ≤ 1 ∧
    quadratic g + (g (Fin.last m))^2 ≤ 2*g (Fin.last m)}

@[simp] theorem gap_cast (X Y : ℝ) (u : Chart (m+1)) (i : Fin m) :
    gap X Y u i.castSucc = dilation m X Y * (u i.castSucc - u i.succ) := by simp [gap]

@[simp] theorem gap_last (X Y : ℝ) (u : Chart (m+1)) :
    gap X Y u (Fin.last m) = exp Y * (1-∑ j,u j) := by simp [gap]

theorem tail_step (g : Chart (m+1)) (i : Fin m) :
    tail g i.castSucc = g i.castSucc + tail g i.succ := by
  have h (r : Fin m) : (if i.castSucc ≤ r.castSucc then g r.castSucc else 0) =
      (if i = r then g r.castSucc else 0) + (if i.succ ≤ r.castSucc then g r.castSucc else 0) := by
    change (if i.val ≤ r.val then _ else _) = _ + (if i.val+1 ≤ r.val then _ else _)
    split_ifs <;> first | omega | simp
  simp only [tail,h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem tail_gap (X Y : ℝ) (u : Chart (m+1)) (i : Fin (m+1)) :
    tail (gap X Y u) i = dilation m X Y * (u i - u (Fin.last m)) := by
  induction i using Fin.reverseInduction with
  | last =>
    have e (r : Fin m) : ¬ Fin.last m ≤ r.castSucc := not_le.mpr r.isLt
    simp [tail,e]
  | cast i ih => rw [tail_step,gap_cast,ih]; ring

theorem moment_gap (X Y : ℝ) (u : Chart (m+1)) :
    moment (gap X Y u) = dilation m X Y * ((∑ j,u j) - ((m:ℝ)+1)*u (Fin.last m)) := by
  simp only [moment,tail_gap,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

theorem moment_eq (g : Chart (m+1)) :
    moment g = ∑ i : Fin m, ((i.val:ℝ)+1)*g i.castSucc := by
  unfold moment tail
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  have e : (Finset.univ.filter fun j : Fin (m+1) => j ≤ i.castSucc) =
      Finset.univ.filter fun j : Fin (m+1) => j.val < i.val+1 := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Nat.lt_succ_iff (m := j.val) (n := i.val)).symm
  rw [← Finset.sum_filter,e,Finset.sum_const,Fin.card_filter_val_lt,min_eq_right (by omega),
    nsmul_eq_mul,Nat.cast_succ]

theorem path_gap (X Y : ℝ) (u : Chart (m+1)) (i j : Fin (m+1)) :
    path (gap X Y u) i j = if i ≤ j then dilation m X Y * (u i-u j) else 0 := by
  split
  · next h =>
    have e : path (gap X Y u) i j = tail (gap X Y u) i - tail (gap X Y u) j := by
      rw [path,tail,tail,← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      split_ifs <;> first | omega | simp
    rw [e,tail_gap,tail_gap]
    ring
  · next h =>
    apply sum_eq_zero
    intro r _
    exact ite_eq_right (by omega)

/-- Each ordered pair contributes on exactly one side of the diagonal. -/
theorem quadratic_gap (X Y : ℝ) (u : Chart (m+1)) :
    quadratic (gap X Y u) = stretch m X Y * transverse u := by
  let f := fun i j => path (gap X Y u) i j ^ 2
  have pair (i j) : f i j + f j i =
      dilation m X Y ^ 2 * ((u i)^2 + (u j)^2 - 2 * u i * u j) := by
    unfold f
    rw [path_gap,path_gap]
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_left h.le,ite_eq_right (not_le.mpr h)]; ring
    · subst j; simp only [le_refl,ite_true]; ring
    · rw [ite_eq_right (not_le.mpr h),ite_eq_left h.le]; ring
  have e : 2 * (∑ i, ∑ j, f i j) = ∑ i, ∑ j, (f i j + f j i) := by
    simp only [Finset.sum_add_distrib,two_mul]
    rw [Finset.sum_comm (f := fun i j => f j i)]
  simp only [pair,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul,
    ← Finset.sum_mul] at e
  have sc : dilation m X Y ^ 2 = stretch m X Y := by
    rw [dilation,sq,← exp_add,stretch]; congr 1; ring
  rw [sc] at e
  change (∑ i, ∑ j, f i j) / ((m:ℝ)+2) = _
  rw [transverse,Nat.cast_succ,show (m:ℝ)+1+1=m+2 by ring]
  field_simp
  linarith only [e]

theorem gap_iff (X Y : ℝ) (u : Chart (m+1)) :
    gap X Y u ∈ region m X Y ↔ u ∈ chamber m X Y := by
  have d : 0 < dilation m X Y := exp_pos _
  have p : 0 < (m:ℝ)+1 := by positivity
  have signs : (∀ i, 0 ≤ gap X Y u i) ↔ Antitone u ∧ ∑ j, u j ≤ 1 := by
    constructor
    · intro h
      refine ⟨Fin.antitone_iff_succ_le.mpr ?_,?_⟩
      · intro l
        have b := h l.castSucc
        rwa [gap_cast,mul_nonneg_iff_of_pos_left d,sub_nonneg] at b
      · have b := h (Fin.last m)
        rwa [gap_last,mul_nonneg_iff_of_pos_left (exp_pos _),sub_nonneg] at b
    · rintro ⟨ha,le⟩ i
      cases i using Fin.lastCases with
      | last => rw [gap_last]; exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr le)
      | cast l => rw [gap_cast]; exact mul_nonneg d.le (sub_nonneg.mpr (ha (Nat.le_succ l.val)))
  have simplex : moment (gap X Y u)/dilation m X Y + gap X Y u (Fin.last m)/exp Y ≤ 1 ↔
      0 ≤ u (Fin.last m) := by
    rw [moment_gap,gap_last,mul_div_cancel_left₀ _ d.ne',mul_div_cancel_left₀ _ (exp_pos _).ne']
    rw [← mul_nonneg_iff_of_pos_left p]
    constructor <;> intro h <;> linarith
  have ball : quadratic (gap X Y u) + gap X Y u (Fin.last m)^2 ≤ 2*gap X Y u (Fin.last m) ↔
      form X Y u ≤ 1 := by
    rw [quadratic_gap,gap_last,form]
    constructor <;> intro h <;> linarith only [h]
  rw [region,Set.mem_ofPred_eq,signs,simplex,ball,chamber,Set.mem_ofPred_eq,
    sectionBody,Set.mem_inter_iff,Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨a,l⟩,h,b⟩ => ⟨⟨⟨fun i => h.trans (a (Fin.le_last i)),l⟩,b⟩,a⟩,
    fun ⟨⟨h,b⟩,a⟩ => ⟨⟨a,h.2⟩,h.1 _,b⟩⟩

#check gap_iff
#check quadratic_gap
#check moment_eq
#print axioms gap_iff
#print axioms quadratic_gap
#print axioms moment_eq

end PachSelection.ApexGap
