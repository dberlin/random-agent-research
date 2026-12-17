import LLLReduce

/-! Bit bounds for dense rational LLL. Leading and bordered minors are only
proof devices; neither minors nor adjugates are computed by the algorithm. -/

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Matrix Finset

variable {d b w : ℕ} {A : Mat d}

def rowExp (d b : ℕ) := 2*d + (2 + beta d b) * d
def minorExp (d b : ℕ) := (d + beta d b) * d
def width (d b : ℕ) := d + minorExp d b + rowExp d b + beta d b + 1

def Fits (w : ℕ) (r : ℚ) : Prop := r.num.natAbs ≤ 2^w ∧ r.den ≤ 2^w

def Small (w : ℕ) (s : State d) : Prop :=
  (∀ i j, (s.b i j).natAbs ≤ 2^w) ∧ (∀ i j, Fits w (s.μ i j)) ∧ ∀ i, Fits w (s.B i)

lemma rat_abs (x : ℤ) : (x.natAbs : ℚ) = |(x : ℚ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma den_le {q : ℚ} {t z : ℤ} (ht : 0 < t) (h : (t : ℚ) * q = z) : q.den ≤ t.natAbs := by
  have e : q = Rat.divInt z t := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity), mul_comm]; exact h
  rw [e]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr ht.ne') (Int.natCast_dvd.mp (Rat.den_dvd _ _))

lemma ratio {q : ℚ} {t z : ℤ} (ht : 0 < t) (h : (t : ℚ) * q = z)
    (htb : (t : ℚ) ≤ 2^w) (hzb : |(z : ℚ)| ≤ 2^w) : Fits w q := by
  have hd := den_le ht h
  have hd' : (q.den : ℚ) ≤ t := by
    have hc : (q.den : ℚ) ≤ (t.natAbs : ℚ) := by exact_mod_cast hd
    rwa [rat_abs, abs_of_pos (by positivity : (0:ℚ) < t)] at hc
  refine ⟨?_, by exact_mod_cast hd'.trans htb⟩
  have aux : (q.num.natAbs : ℚ) ≤ 2^w := by
    rw [rat_abs, ← Rat.den_mul_eq_num, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← h, abs_mul, abs_of_pos (by positivity : (0:ℚ) < t)] at hzb
    exact (mul_le_mul_of_nonneg_right hd' (abs_nonneg q)).trans hzb
  exact_mod_cast aux

private lemma coeff_ratio {q t : ℚ} (ht : 1 ≤ t) (htz : ∃ z : ℤ, t = z)
    (htb : t ≤ 2^(beta d b * d)) (hq : |q| ≤ 2^(rowExp d b + beta d b))
    (hint : ∃ z : ℤ, t*q = z) : Fits (width d b) q := by
  obtain ⟨u, rfl⟩ := htz
  obtain ⟨z, hz⟩ := hint
  have le : beta d b * d ≤ minorExp d b := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  apply ratio (show 0 < u by exact_mod_cast (show (0:ℚ) < u by linarith)) hz
  · exact htb.trans (pow_le_pow_right₀ (by norm_num) (by unfold width; omega))
  · rw [← hz, abs_mul, abs_of_pos (show (0:ℚ) < u by linarith)]
    refine (mul_le_mul htb hq (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold width; omega)

private lemma det_bound {m : ℕ} (hm : m ≤ d) {Z : Mat m}
    (h : ∀ i j, (Z i j).natAbs ≤ 2 ^ beta d b) : |(Z.det : ℚ)| ≤ 2 ^ minorExp d b := by
  have e : ∀ i j, |((Z i j : ℤ) : ℚ)| ≤ 2 ^ beta d b := fun i j => by
    rw [← rat_abs]; exact_mod_cast h i j
  rw [Int.cast_det]
  have u := Matrix.abs_det_le_pow (A := Z.map (Int.cast : ℤ → ℚ)) e
  rw [Fintype.card_fin] at u
  have md : (m : ℚ) ≤ 2 ^ d := by exact_mod_cast hm.trans Nat.lt_two_pow_self.le
  refine u.trans ?_
  rw [minorExp, pow_mul, pow_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right md (by positivity)) m)
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))) hm

/-- All entries at all stages of the cubic pivot loop, including stage zero. -/
theorem pivot_small (ha : A.det ≠ 0) {m : ℕ} (hm : m ≤ d) (a b : Fin d) :
    Fits (width d (bits A)) (pivots (gram A) m a b) := by
  rw [pivots_eq _ hm]
  let c := min m (min a.val b.val)
  have hc : c+1 ≤ d := by unfold c; omega
  have hc' := Nat.le_of_succ_le hc
  let Z := Aᵀ * A
  let T := lead Z hc'
  let Y := bordered Z hc a (Z.col b)
  have e : gram A = Z.map (Int.castRingHom ℚ) := dense_eq _
  have ht : (lead (gram A) hc').det = (T.det : ℚ) := by rw [e, Int.cast_det]; rfl
  have hy : (bordered (gram A) hc a ((gram A).col b)).det = (Y.det : ℚ) := by
    rw [e, Int.cast_det]; congr 1
    ext i j
    simp only [Y, bordered, of_apply, map_apply, Matrix.col, Int.coe_castRingHom]
    split <;> rfl
  have pos := (gram_int A ha).posDef
  have tp := det_lead_pos pos hc'
  rw [ht] at tp
  have usingMinors := pivoted_mul_det (gsSq_ne_zero pos) (a := a) (b := b) (m := m) hc rfl
  rw [ht, hy, mul_comm] at usingMinors
  apply ratio (by exact_mod_cast tp : 0 < T.det) usingMinors
  · refine (le_abs_self _).trans ((det_bound (b := bits A) (Z := T) hc' (fun _ _ => gram_bits A _ _)).trans ?_)
    exact pow_le_pow_right₀ (by norm_num) (by unfold width; omega)
  · refine (det_bound (b := bits A) (Z := Y) hc ?_).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold width; omega))
    intro i j
    simp only [Y, bordered, of_apply]
    split <;> exact gram_bits A _ _

private lemma row_bound {s : State d} (ha : A.det ≠ 0) (h : Occurs (gram A) s)
    (tame : Tame (2 ^ beta d (bits A)) s) (i j : Fin d) :
    (A.mulVec (s.b i) j).natAbs ≤ 2 ^ rowExp d (bits A) := by
  have hv := (gram_int A ha).row_le_of_tame h tame i
  rw [norm_eq] at hv
  have h1 : (∑ k, (A.mulVec (s.b i) k).natAbs ^ 2) ≤ d ^ 2 * (4 * 2 ^ beta d (bits A)) ^ d := by
    exact_mod_cast hv
  apply le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  apply le_trans (single_le_sum (f := fun k => (A.mulVec (s.b i) k).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ j))
  refine h1.trans ?_
  rw [rowExp, pow_add, Nat.mul_comm 2 d, pow_mul, pow_mul, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)

private lemma transform_bound {s : State d} (ha : A.det ≠ 0) (h : Occurs (gram A) s)
    (tame : Tame (2 ^ beta d (bits A)) s) (i j : Fin d) :
    (s.b i j).natAbs ≤ 2 ^ width d (bits A) := by
  let x := s.b i
  have eq : A.adjugate.mulVec (A.mulVec x) j = A.det * x j := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  have hA (k l) : |A k l| ≤ (2:ℤ) ^ bits A := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry A k l
  have hadj (k l) : (A.adjugate k l).natAbs ≤ 2 ^ minorExp d (bits A) := by
    have aux := Matrix.abs_adjugate_le_pow (by exact one_le_pow₀ (by decide)) hA k l
    rw [← Int.natCast_natAbs, Fintype.card_fin] at aux
    have h' : (A.adjugate k l).natAbs ≤ (d * 2 ^ bits A)^d := by exact_mod_cast aux
    refine h'.trans ?_
    rw [minorExp, pow_mul, pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_right (by decide) (by unfold beta; omega))) _
  change (x j).natAbs ≤ _
  refine (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha)).trans ?_
  rw [← Int.natAbs_mul, ← eq, mulVec, dotProduct]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, 2 ^ minorExp d (bits A) * 2 ^ rowExp d (bits A) := by
      apply sum_le_sum; intro k _; rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hadj _ _) (row_bound ha h tame i k)
    _ = d * (2 ^ minorExp d (bits A) * 2 ^ rowExp d (bits A)) := by simp
    _ ≤ 2^d * (2 ^ minorExp d (bits A) * 2 ^ rowExp d (bits A)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

private lemma mu_bound {s : State d} (tame : Tame (2 ^ beta d b) s) {i j : Fin d} (lt : j < i) :
    |s.μ i j| ≤ 2 ^ (rowExp d b + beta d b) := by
  have pos : 1 ≤ (2:ℚ) ^ beta d b := one_le_pow₀ (by norm_num)
  have hd : (d : ℚ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have h : s.μ i j ^ 2 ≤ (2:ℚ)^d * ((2^2) * 2 ^ beta d b)^d := by
    refine (tame i j lt).trans ?_
    rw [coefBound, mul_pow, mul_left_comm]
    exact mul_le_mul hd (mul_le_mul (by
      rw [show (2:ℚ)^2 = 4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (pow_le_pow_right₀ pos (Nat.sub_le _ _)) (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← pow_add, ← pow_mul, ← pow_add] at h
  have le : s.μ i j ^ 2 ≤ 2 ^ (rowExp d b + beta d b) :=
    h.trans (pow_le_pow_right₀ (by norm_num) (by unfold rowExp; omega))
  have one : (1 : ℚ) ≤ 2 ^ (rowExp d b + beta d b) := one_le_pow₀ (by norm_num)
  exact abs_le.mpr (by constructor <;> nlinarith)

theorem state_small {s : State d} (ha : A.det ≠ 0) (h : Occurs (gram A) s)
    (tame : Tame (2 ^ beta d (bits A)) s) : Small (width d (bits A)) s := by
  have hg := gram_int A ha
  have v := hg.valid h
  have aux (m : ℕ) (hm : m ≤ d) (q : ℚ) (hq : |q| ≤ 2 ^ (rowExp d (bits A) + beta d (bits A)))
      (hint : ∃ z : ℤ, (lead (rowsGram (gram A) s.b) hm).det * q = z) : Fits (width d (bits A)) q := by
    refine coeff_ratio (hg.one_le_minor v _) ?_ ?_ hq hint
    · obtain ⟨Z, e⟩ := hg.exists_gram s.b
      exact ⟨(lead Z hm).det, by rw [e, Int.cast_det]; rfl⟩
    · refine (hg.minor_le h _).trans ?_
      rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hm
  refine ⟨transform_bound ha h tame, fun i j => ?_, fun i => ?_⟩
  · rcases lt_trichotomy j i with lt | rfl | lt
    · exact aux _ j.isLt _ (mu_bound tame lt) (hg.exists_minor_mul_μ v lt)
    · rw [v.diag]; simp [Fits, one_le_pow₀]
    · rw [v.upper _ _ lt]; simp [Fits, one_le_pow₀]
  · apply aux _ i.isLt.le _ _ (hg.exists_minor_mul_B v i)
    rw [abs_of_pos (v.pos i)]
    exact (hg.B_le h i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

/-- Each pass entry and every prefix of its reduction sweep, including the
single pre-test row reduction (`v = []`), satisfies the bit bound. -/
theorem pass_small {s : State d} {k p : Fin d} (ha : A.det ≠ 0)
    (h : Reached (gram A) (s,k.val)) (hs : Sized (gram A) (2 ^ beta d (bits A)) (s,k.val))
    (next : k.val = p.val + 1) (v : List (Fin d)) (hv : ∀ l ∈ v, l < k) (len : v.length ≤ p.val) :
    Small (width d (bits A)) s ∧ Small (width d (bits A)) ((s.reduce k p).sweep k v) := by
  have hg := gram_int A ha
  exact ⟨state_small ha h.occurs (hg.tame_of_sized h.occurs hs),
    state_small ha ((h.occurs.reduce (show p < k by omega)).sweep hv)
      (hg.tame_sweep h.occurs h.situation hs next hv len)⟩

end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.pivot_small
#print axioms NoisyRecovery.LLL.state_small
#print axioms NoisyRecovery.LLL.pass_small
