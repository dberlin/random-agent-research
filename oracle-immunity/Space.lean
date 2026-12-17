module
public import Hierarchy

@[expose] public section
namespace Oracle.PH

/-- The exact unreduced partial-sum fractions have quadratic bit length.
The stronger middle inequality bounds the unused geometric tail. -/
theorem sum_sizes (r : ℕ) : 0 < (logSum r).2 ∧
    (logSum r).1 * 2^r + (logSum r).2 ≤ (logSum r).2 * 2^r ∧
    (logSum r).2 ≤ 2^(r*(r+1)) := by
  induction r with
  | zero => norm_num [logSum]
  | succ r ih =>
    let a := (logSum r).1
    let b := (logSum r).2
    let d := (r+1)*2^(r+1)
    have hd : 2^(r+1) ≤ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hd' : d ≤ 2^(2*(r+1)) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    simp only [logSum]
    refine ⟨mul_pos ih.1 (by positivity),?_,?_⟩
    · change (a*d+b)*2^(r+1)+b*d ≤ b*d*2^(r+1)
      have h₁ := Nat.mul_le_mul_right (d*2) ih.2.1
      have h₂ := Nat.mul_le_mul_left b hd
      change (a*2^r+b)*(d*2) ≤ b*2^r*(d*2) at h₁
      rw [pow_succ] at h₂ ⊢
      nlinarith only [h₁,h₂]
    · rw [show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring,pow_add 2 (r*(r+1))]
      exact Nat.mul_le_mul ih.2.2 hd'

theorem sum_num_bound (r : ℕ) : (logSum r).1 ≤ (logSum r).2 := by
  have h := (sum_sizes r).2.1
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h) (by positivity)

theorem sum_lower (r : ℕ) (h : 0 < r) : (logSum r).2 ≤ 2*(logSum r).1 := by
  induction r, h using Nat.le_induction with
  | base => norm_num [logSum]
  | succ r _ ih =>
    simp only [logSum]
    have := Nat.mul_le_mul_right ((r+1)*2^(r+1)) ih
    nlinarith

theorem fan_range (m s : ℕ) (hm : 2 ≤ m) (hs : 0 < s) (hs' : s ≤ m) :
    0 < fan m s ∧ fan m s ≤ 2^(2*m) := by
  let t := s*2^m
  have ht : 2 ≤ t := le_trans (Nat.le_pow (by omega : 0 < m)) (Nat.le_mul_of_pos_left _ hs)
  have hu : t ≤ 2^(2*m) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ (hs'.trans Nat.lt_two_pow_self.le)
  have hterms : 0 < terms m s := by unfold terms; split <;> omega
  have hp := (sum_sizes (terms m s)).1
  simp only [fan]
  constructor
  · exact Nat.div_pos ((sum_lower _ hterms).trans (Nat.mul_le_mul_right _ ht)) hp
  · have h := Nat.mul_le_mul_left t (sum_num_bound (terms m s))
    exact le_trans (Nat.div_le_of_le_mul (by rw [mul_comm _ t]; exact h)) hu

theorem path_bound (w b i j : ℕ) (hw : 0 < w) (hw' : w ≤ 2^b) (hi : i < 2^j)
    (bs : List ℕ) : bs.foldl (fun rank a => rank*w + a%w) i < 2^(j + bs.length*b) := by
  induction bs generalizing i j with
  | nil => simpa
  | cons a bs ih =>
    have hs : i*w + a%w < 2^(j+b) := by
      rw [pow_add]
      have h := Nat.mul_le_mul (show i+1 ≤ 2^j from hi) hw'
      rw [Nat.succ_mul] at h
      have := Nat.mod_lt a hw
      omega
    rw [List.length_cons,Nat.succ_mul,show j+(bs.length*b+b) = j+b+bs.length*b by omega]
    exact ih _ _ hs

/-- No wrapping of leaf addresses at a nondegenerate target. -/
theorem leaf_bound (k t : ℕ) (bs : List ℕ) (r : ℕ) (hk : bs.length = k)
    (hm : 2 ≤ t/(8*(k+1))) (hr : r < t/(8*(k+1))) :
    leafRank (t/(8*(k+1))) bs r < 2^t := by
  let m := t/(8*(k+1))
  have hv := fan_range m 1 hm (by decide) (by omega)
  have hw := fan_range m m hm (by omega) le_rfl
  have ha : (match bs with
      | [] => 0
      | a :: l => l.foldl (fun rank b => rank*fan m m + b%fan m m) (a%fan m 1)) < 2^(k*(2*m)) := by
    cases bs with
    | nil => exact pow_pos (by decide) _
    | cons a l =>
      rw [← hk,List.length_cons,Nat.succ_mul,add_comm]
      exact path_bound _ _ _ _ hw.1 hw.2 ((Nat.mod_lt a hv.1).trans_le hv.2) l
  have hb : k*(2*m)+m ≤ t := by
    have hh : 8*(k+1)*m ≤ t := Nat.mul_div_le ..
    nlinarith
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [pow_add]
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt ha) (Nat.lt_two_pow_self (n := m)).le
  rw [Nat.succ_mul] at h
  unfold leafRank rankWith
  dsimp only
  change _ + r < _
  exact lt_of_lt_of_le (Nat.add_lt_add_left hr _) h

/-- A bounded gate is a serial loop, not an allocation of its fan-in. -/
def scanGate (pol : Bool) (f : ℕ → Bool) : ℕ → Bool → Bool
  | 0, acc => acc
  | n+1, acc => scanGate pol f n (if pol then f n || acc else f n && acc)

theorem gate_scan (pol : Bool) (f : ℕ → Bool) (n : ℕ) :
    gate pol f n = scanGate pol f n (!pol) := by
  have aux (k : ℕ) (acc : Bool) : scanGate pol f k acc =
      if pol then gate pol f k || acc else gate pol f k && acc := by
    induction k generalizing acc with
    | zero => cases pol <;> simp [scanGate,gate]
    | succ k ih => rw [scanGate,ih,gate]; cases pol <;> simp [Bool.and_assoc,Bool.or_assoc]
  rw [aux]; cases pol <;> simp

/-- The saturated calendar test never constructs a late tower. -/
def opened (n j : ℕ) := decide (2^capped n j ≤ n)

theorem opened_spec (n j : ℕ) : opened n j = true ↔ calendar.atTime j < n := by
  simp only [opened,capped_eq,decide_eq_true_eq,calendar]
  have h : tally j < 2^tally j := Nat.lt_two_pow_self
  have h' : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  rcases le_total (tally j) (n+1) with e | e
  · rw [min_eq_left e]; omega
  · rw [min_eq_right e]; omega

theorem calendar_bits {n j : ℕ} (hj : j ≤ n) :
    capped n j ^ (j+3) ≤ 2^((n+1)*(n+3)) := by
  rw [capped_eq,pow_mul]
  exact (Nat.pow_le_pow_left ((min_le_right _ _).trans Nat.lt_two_pow_self.le) _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

theorem open_size {n j : ℕ} (h : calendar.atTime j < n) :
    tally j < n ∧ tally (j+1) ≤ n ∧ 2^tally j ≤ n ∧ seedBits j ≤ n^2 := by
  have ht : tally j < 2^tally j := Nat.lt_two_pow_self
  have hc : 2^tally j ≤ n := by simp only [calendar] at h; omega
  exact ⟨ht.trans_le hc,(tally_cap j).trans hc,hc,(seed_cap j).trans (Nat.pow_le_pow_left h _)⟩

#print axioms leaf_bound
end Oracle.PH
