module

public import FirstBit

/-! Finite differences of the even moments of the sum of a fair table.
Pairing the two values of a single coordinate gives the Gaussian moment
recurrence with a loss of at most the current degree in the dimension. -/

@[expose] public section
namespace SelectiveLookup.FirstBit.Moments
open Finset
noncomputable section

private def avg (n : ℕ) (x : ℝ) := ((x + 1) ^ n + (x - 1) ^ n) / 2
private def diff (n : ℕ) (x : ℝ) := ((x + 1) ^ n - (x - 1) ^ n) / 2

private theorem step (n : ℕ) (x : ℝ) :
    avg (n + 1) x = x * avg n x + diff n x ∧ diff (n + 1) x = x * diff n x + avg n x := by
  unfold avg diff
  rw [pow_succ, pow_succ]
  constructor <;> ring

private theorem scalar_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n ≤ avg n x ∧ 0 ≤ diff n x ∧
    (n + 1 : ℝ) * x ^ n ≤ diff (n + 1) x ∧
    diff (n + 1) x ≤ (n + 1 : ℝ) * avg n x ∧
    avg (n + 1) x - x ^ (n + 1) ≤ (n + 1 : ℝ) * diff n x := by
  induction n with
  | zero => norm_num [avg, diff]
  | succ n ih =>
    obtain ⟨ha,hd,hlo,hhi,hgap⟩ := ih
    have ha' : 0 ≤ avg n x := le_trans (pow_nonneg hx _) ha
    have hd' : 0 ≤ diff (n + 1) x := (by positivity : 0 ≤ (n + 1 : ℝ) * x ^ n).trans hlo
    have hax := mul_le_mul_of_nonneg_left ha hx
    have hlx := mul_le_mul_of_nonneg_left hlo hx
    have hhx := mul_le_mul_of_nonneg_left hhi hx
    have hgx := mul_le_mul_of_nonneg_left hgap hx
    have hs := (step n x).1
    have ht := (step n x).2
    have hu := (step (n + 1) x).1
    have hv := (step (n + 1) x).2
    have hx1 : x ^ (n + 1) ≤ avg (n + 1) x := by rw [pow_succ]; nlinarith
    refine ⟨hx1, hd', ?_, ?_, ?_⟩
    · push_cast
      rw [pow_succ]
      nlinarith
    · push_cast
      nlinarith [mul_nonneg (show 0 ≤ (n + 1 : ℝ) by positivity) hd]
    · push_cast
      rw [pow_succ x (n + 1)]
      nlinarith [mul_nonneg (show 0 ≤ (n + 1 : ℝ) by positivity) ha']

private theorem scalar (n : ℕ) (hn : Even n) (x : ℝ) :
    (n + 1 : ℝ) * (avg n x - n * diff (n - 1) x) ≤ diff (n + 1) x ∧
    diff (n + 1) x ≤ (n + 1 : ℝ) * avg n x := by
  have hpos (u : ℝ) (hu : 0 ≤ u) :
      (n + 1 : ℝ) * (avg n u - n * diff (n - 1) u) ≤ diff (n + 1) u ∧
      diff (n + 1) u ≤ (n + 1 : ℝ) * avg n u := by
    obtain ⟨_,_,hl,hh,_⟩ := scalar_pos n hu
    refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl, hh⟩
    cases n with
    | zero => norm_num [avg]
    | succ k =>
      have hg := (scalar_pos k hu).2.2.2.2
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linarith
  by_cases hx : 0 ≤ x
  · exact hpos x hx
  have ha : avg n (-x) = avg n x := by
    rw [avg, avg, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring,
      hn.neg_pow, hn.neg_pow, add_comm ((x - 1) ^ n)]
  have hd (k : ℕ) (hk : Odd k) : diff k (-x) = diff k x := by
    rw [diff, diff, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring,
      hk.neg_pow, hk.neg_pow]
    ring
  have hp := hpos (-x) (by linarith)
  rw [ha, hd _ (hn.add_odd (by decide : Odd 1))] at hp
  by_cases hz : n = 0
  · simpa only [hz, Nat.cast_zero, zero_mul] using hp
  have hodd : Odd (n - 1) := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨j - 1, by omega⟩
  rwa [hd _ hodd] at hp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def total (g : Vec ι) : ℝ := ∑ i, sgn (g i)

def raw (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : ℝ := ∑ g : Vec ι, |total g| ^ n

private def mid (i : ι) (g : Vec ι) := total g - sgn (g i)

private theorem flip (i : ι) (g : Vec ι) :
    total (g + Pi.single i 1) = mid i g - sgn (g i) := by
  have hi : sgn ((g + Pi.single i 1 : Vec ι) i) = -sgn (g i) := by
    simp [sgn_add, sgn_one]
  unfold mid total
  rw [← add_sum_erase _ _ (mem_univ i), hi]
  have h : ∑ j ∈ univ.erase i, sgn ((g + Pi.single i 1 : Vec ι) j) =
      ∑ j ∈ univ.erase i, sgn (g j) := by
    refine sum_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (mem_erase.mp hj).1]
  rw [h, ← add_sum_erase _ (fun j => sgn (g j)) (mem_univ i)]
  ring

private theorem pair (i : ι) (n : ℕ) :
    (∑ g : Vec ι, avg n (mid i g)) = ∑ g : Vec ι, total g ^ n ∧
    (∑ g : Vec ι, diff n (mid i g)) = ∑ g : Vec ι, sgn (g i) * total g ^ n := by
  let e := Equiv.addRight (Pi.single i 1 : Vec ι)
  have ht (g : Vec ι) : sgn (e g i) = -sgn (g i) := by simp [e, sgn_add, sgn_one]
  have hp (g : Vec ι) :
      avg n (mid i g) = (total g ^ n + total (e g) ^ n) / 2 ∧
      diff n (mid i g) = (sgn (g i) * total g ^ n + sgn (e g i) * total (e g) ^ n) / 2 := by
    rw [ht, show total (e g) = mid i g - sgn (g i) from flip i g]
    have h : total g = mid i g + sgn (g i) := by simp [mid]
    rw [h]
    rcases zmod2_cases (g i) with hz | hz
    · rw [hz, sgn_zero]
      exact ⟨rfl, by unfold diff; ring⟩
    · rw [hz, sgn_one, sub_neg_eq_add, ← sub_eq_add_neg]
      constructor
      · unfold avg
        rw [add_comm ((mid i g + 1) ^ n)]
      · unfold diff
        ring
  constructor
  · simp only [fun g => (hp g).1, ← sum_div, sum_add_distrib]
    rw [Equiv.sum_comp e (fun g => total g ^ n)]
    ring
  · simp only [fun g => (hp g).2, ← sum_div, sum_add_distrib]
    rw [Equiv.sum_comp e (fun g => sgn (g i) * total g ^ n)]
    ring

private theorem diff_sum (n : ℕ) :
    (∑ i : ι, ∑ g : Vec ι, diff n (mid i g)) = ∑ g : Vec ι, total g ^ (n + 1) := by
  simp only [fun i : ι => (pair i n).2]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by rw [← sum_mul, pow_succ']; rfl

theorem recursion (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Even n) :
    (n + 1 : ℝ) * (Fintype.card ι - (n : ℝ)) * raw ι n ≤ raw ι (n + 2) ∧
    raw ι (n + 2) ≤ (n + 1 : ℝ) * Fintype.card ι * raw ι n := by
  have hA : (∑ i : ι, ∑ g : Vec ι, avg n (mid i g)) = Fintype.card ι * raw ι n := by
    simp only [fun i : ι => (pair i n).1, sum_const, card_univ, nsmul_eq_mul, raw, hn.pow_abs]
  have hD : (∑ i : ι, ∑ g : Vec ι, diff (n + 1) (mid i g)) = raw ι (n + 2) := by
    rw [diff_sum, raw]
    exact sum_congr rfl fun _ _ => ((hn.add (by decide : Even 2)).pow_abs _).symm
  have hP : (n : ℝ) * (∑ i : ι, ∑ g : Vec ι, diff (n - 1) (mid i g)) = n * raw ι n := by
    by_cases hz : n = 0
    · simp [hz]
    rw [diff_sum, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp only [raw, hn.pow_abs]
  have hl := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset (Vec ι))) fun g _ => (scalar n hn (mid i g)).1
  have hu := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset (Vec ι))) fun g _ => (scalar n hn (mid i g)).2
  simp only [← mul_sum, sum_sub_distrib] at hl hu
  rw [hA, hP, hD] at hl
  rw [hD, hA] at hu
  constructor <;> linarith

end
end SelectiveLookup.FirstBit.Moments
