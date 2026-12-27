module

public import StablePack
public import RadiusCascade
public import TransportPin

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin StablePack

variable {I E : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cube I → E} {d k s j l K : ℕ}

def level (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) : Finset (Finset I) :=
  univ.filter fun S => S.card = s

def w (F : Cube I → E) (S : Finset I) := ‖coeff F S‖ ^ 2

def L (F : Cube I → E) (s : ℕ) := Real.sqrt (∑ S ∈ level I s, w F S)

def tail (F : Cube I → E) (j d : ℕ) := Real.sqrt (∑ s ∈ Icc j d, L F s ^ 2)

def site (F : Cube I → E) (j : ℕ) (i : I) := ∑ S : Finset I with i ∈ S ∧ j ≤ S.card, w F S

def b [Nonempty I] (F : Cube I → E) (j : ℕ) := Real.sqrt (univ.sup' univ_nonempty (site F j))

def hit (F : Cube I → E) (s : ℕ) (U : Finset I) :=
  ∑ S ∈ level I s with ∃ i ∈ U, i ∈ S, w F S

def coverSize (F : Cube I → E) (s : ℕ) :=
  sInf {n : ℕ | ∃ U : Finset I, U.card = n ∧ L F s ^ 2 / 4 ≤ hit F s U}

theorem w_nn (F : Cube I → E) (S : Finset I) : 0 ≤ w F S := sq_nonneg _

theorem L_sq (F : Cube I → E) (s : ℕ) : L F s ^ 2 = ∑ S ∈ level I s, w F S :=
  Real.sq_sqrt (sum_nonneg fun _ _ => w_nn _ _)

theorem cover_exists (F : Cube I → E) (hs : 0 < s) :
    ∃ U : Finset I, U.card = coverSize F s ∧ L F s ^ 2 / 4 ≤ hit F s U := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ U : Finset I, U.card = n ∧ L F s ^ 2 / 4 ≤ hit F s U})
  refine ⟨_,univ,rfl,?_⟩
  have he : hit F s univ = L F s ^ 2 := by
    rw [hit,L_sq, filter_eq_self.mpr]
    intro S hS
    have hp : 0 < S.card := (mem_filter.mp hS).2.symm ▸ hs
    obtain ⟨i,hi⟩ := card_pos.mp hp
    exact ⟨i,mem_univ _,hi⟩
  rw [he]; linarith [sq_nonneg (L F s)]

theorem cover_pos (hs : 0 < s) (hL : 0 < L F s) : 0 < coverSize F s := by
  obtain ⟨U,hU,h⟩ := cover_exists F hs
  by_contra! hz
  have he : U = ∅ := card_eq_zero.mp (by omega)
  simp [he,hit] at h
  nlinarith

theorem actual_load [Nonempty I] (F : Cube I → E) (j d : ℕ) :
    RadiusCascade.Load j d (L F) (coverSize F) (b F j) := by
  refine RadiusCascade.load_of_cover (level I) (w F) (w_nn F)
    (fun _ _ hs _ => cover_exists F hs) ?_
  intro l hl _ i
  have h : site F j i ≤ univ.sup' univ_nonempty (site F j) := le_sup' (site F j) (mem_univ i)
  rw [b, Real.sq_sqrt ((sum_nonneg fun _ _ => w_nn _ _).trans h)]
  refine le_trans ?_ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => w_nn _ _)
  intro S hS
  obtain ⟨hs,hi⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨mem_univ _,hi,(mem_Icc.mp hl).1.trans_eq (mem_filter.mp hs).2.symm⟩

def above (F : Cube I → E) (l : ℕ) (S : Finset I) :=
  ∑ T ∈ level I l with S ⊆ T, w F T

def amp (s l : ℕ) : ℝ := 2^(l-s+2) * (l.choose s : ℝ)

def Stable (F : Cube I → E) (s d : ℕ) (S : Finset I) :=
  ∀ l ∈ Ico (s+1) (d+1), above F l S * L F s ^ 2 ≤ amp s l * L F l ^ 2 * w F S

theorem total_above (F : Cube I → E) (s l : ℕ) :
    ∑ S ∈ level I s, above F l S = l.choose s * L F l ^ 2 := by
  simp only [above,sum_filter]
  rw [sum_comm,L_sq,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]
  have he : (level I s).filter (· ⊆ T) = T.powersetCard s := by
    ext; simp [level, and_comm]
  rw [he,sum_const,card_powersetCard,(mem_filter.mp hT).2,nsmul_eq_mul]

theorem geometric (s d : ℕ) (hs : s ≤ d) :
    (∑ l ∈ Ico (s+1) (d+1), (1:ℝ) / 2^(l-s)) ≤ 1 := by
  let f (l : ℕ) : ℝ := -(1 / 2^(l-(s+1)))
  have he (l : ℕ) (hl : l ∈ Ico (s+1) (d+1)) : 1 / (2:ℝ)^(l-s) = f (l+1) - f l := by
    have ha := (mem_Ico.mp hl).1
    unfold f
    rw [Nat.add_sub_add_right, show l-s=l-(s+1)+1 by omega, pow_succ]
    ring
  rw [sum_congr rfl he, sum_Ico_sub f (Nat.succ_le_succ hs)]
  simp [f]

private theorem failed_mass (F : Cube I → E) (s l : ℕ) :
    (∑ S ∈ level I s with ¬ above F l S * L F s ^ 2 ≤ amp s l * L F l ^ 2 * w F S, w F S)
      ≤ (1 / 2^(l-s)) * (L F s ^ 2 / 4) := by
  let A := (l.choose s:ℝ) * L F l ^ 2
  have ht : ∑ S ∈ level I s, above F l S = A := total_above F s l
  let bad (S : Finset I) := ¬ above F l S * L F s ^ 2 ≤ amp s l * L F l ^ 2 * w F S
  have nn (S) : 0 ≤ above F l S := sum_nonneg fun _ _ => w_nn _ _
  change (∑ S ∈ level I s with bad S, w F S) ≤ _
  rcases (show 0 ≤ A by unfold A; positivity).eq_or_lt with hz|hp
  · have z := (sum_eq_zero_iff_of_nonneg (s := level I s) (fun S _ => nn S)).mp (ht.trans hz.symm)
    rw [sum_eq_zero]
    · positivity
    intro S hS
    obtain ⟨hs,h⟩ := mem_filter.mp hS
    exfalso; apply h
    rw [z S hs,zero_mul]
    exact mul_nonneg (by unfold amp; positivity) (w_nn _ _)
  apply le_of_mul_le_mul_left _ (show 0 < 2^(l-s+2)*A by positivity)
  rw [mul_sum]
  refine le_trans (b := ∑ S ∈ level I s, above F l S * L F s ^ 2) ?_ ?_
  · rw [sum_filter]
    refine sum_le_sum fun S _ => ?_
    split
    · rename_i h
      simpa only [A,amp,mul_assoc] using (lt_of_not_ge h).le
    exact mul_nonneg (nn _) (sq_nonneg _)
  rw [← sum_mul,ht,pow_add]
  apply le_of_eq
  field_simp
  ring

open scoped Classical in
theorem stable_mass (hs : s ≤ d) :
    (∑ S ∈ level I s with ¬ Stable F s d S, w F S) ≤ L F s ^ 2 / 4 := by
  classical
  let bad (S : Finset I) l := ¬ above F l S * L F s ^ 2 ≤ amp s l * L F l ^ 2 * w F S
  have hu := sum_le_sum (s := Ico (s+1) (d+1)) fun l _ => failed_mass F s l
  simp only [sum_filter] at hu ⊢
  rw [sum_comm, ← sum_mul] at hu
  refine le_trans ?_ (hu.trans (mul_le_of_le_one_left (by positivity) (geometric s d hs)))
  refine sum_le_sum fun S _ => ?_
  have nn (l : ℕ) (_ : l ∈ Ico (s+1) (d+1)) : 0 ≤ if bad S l then w F S else 0 := by
    split; exact w_nn _ _; exact le_rfl
  split
  · rename_i h
    unfold Stable at h
    push Not at h
    obtain ⟨l,hl,he⟩ := h
    have hb : bad S l := not_le.mpr he
    simpa only [ite_eq_left hb] using single_le_sum nn hl
  exact sum_nonneg nn

theorem stable_family (hs : 0 < s) (hsd : s ≤ d) (hL : 0 < L F s) (hk : 0 < K)
    (hkr : s*K ≤ coverSize F s) :
    ∃ A ⊆ level I s, (∀ S ∈ A, Stable F s d S) ∧ L F s ^ 2 / 2 ≤ ∑ S ∈ A, w F S ∧
      ∀ i, load A (w F) i ≤ L F s ^ 2 / K := by
  classical
  let v := load (level I s) (w F)
  let H := univ.filter fun i => L F s ^ 2 / K < v i
  have hc : H.card < coverSize F s := by
    by_cases hn : H.Nonempty
    · have ht := sum_lt_sum_of_nonempty hn (f := fun _ => L F s ^ 2 / K) (g := v)
        (fun i hi => (mem_filter.mp hi).2)
      have hb : ∑ i ∈ H, v i ≤ ∑ i, load (level I s) (w F) i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => w_nn _ _
      rw [sum_load (j := s) (E := level I s) (fun _ h => (mem_filter.mp h).2),← L_sq] at hb
      rw [sum_const,nsmul_eq_mul] at ht
      apply lt_of_lt_of_le _ hkr
      apply Nat.cast_lt (α := ℝ) |>.mp
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ L F s ^ 2 / K)
      refine (ht.trans_le hb).trans_eq ?_
      rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact cover_pos hs hL
  have hh : hit F s H < L F s ^ 2 / 4 := by
    by_contra! hn
    exact hc.not_ge (Nat.sInf_le (s := {n : ℕ | ∃ U : Finset I, U.card = n ∧
      L F s ^ 2 / 4 ≤ hit F s U}) ⟨H,rfl,hn⟩)
  let A := (level I s).filter fun S => Stable F s d S ∧ ¬ ∃ i ∈ H, i ∈ S
  refine ⟨A,filter_subset _ _,fun _ h => (mem_filter.mp h).2.1,?_,?_⟩
  · have h : L F s ^ 2 ≤ (∑ S ∈ A, w F S) + hit F s H +
        ∑ S ∈ level I s with ¬ Stable F s d S, w F S := by
      rw [L_sq]
      simp only [A,hit,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun S _ => ?_
      by_cases he : Stable F s d S <;> by_cases hg : ∃ i ∈ H, i ∈ S <;>
        simp [he,hg,w_nn]
    linarith only [hh,h,stable_mass (F := F) hsd]
  intro i
  by_cases hi : i ∈ H
  · rw [load,sum_eq_zero]
    · positivity
    intro S hS
    obtain ⟨ha,hsi⟩ := mem_filter.mp hS
    exact ((mem_filter.mp ha).2.2 ⟨i,hi,hsi⟩).elim
  have hv : v i ≤ L F s ^ 2 / K := le_of_not_gt fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun _ _ _ => w_nn _ _)) hv

end Layer
#print axioms Layer.actual_load
#print axioms Layer.stable_family
