module

public import Guard7Solve
public import ClockModel

@[expose] public section

/-!
# Sizes of the solutions of the Gram system

The clocked solver of Theorem 7 stores, for every prefix of the selected rows,
the dual basis of that prefix. By uniqueness those stored numbers are exactly
the entries of the inverse Gram matrix, hence ratios of two integer
determinants once a common denominator of the supplied entries is cleared.
Expanding a determinant as a signed sum over permutations bounds both by
`n! c^n`, so every stored number has a representation whose numerator and
denominator are polynomially long. This is the bound that keeps the
elimination's intermediate numbers short; the naive recursion would square the
length at every step.
-/

namespace ThresholdCounting.Gcost
open Finset Matrix

/-! ### Determinants of integer matrices -/

section Det
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Expanding over permutations bounds a determinant by `n!` times the
`n`-th power of an entry bound. -/
theorem intDet_natAbs_le (Z : Matrix κ κ ℤ) (c : ℕ) (h : ∀ i j, (Z i j).natAbs ≤ c) :
    Z.det.natAbs ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have step : ∀ σ : Equiv.Perm κ,
      (Equiv.Perm.sign σ • ∏ i, Z (σ i) i).natAbs ≤ c ^ Fintype.card κ := by
    intro σ
    rw [show (Equiv.Perm.sign σ • ∏ i, Z (σ i) i)
        = ((Equiv.Perm.sign σ : ℤ) * ∏ i, Z (σ i) i) from rfl,
      Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_prod]
    calc ∏ i, (Z (σ i) i).natAbs ≤ ∏ _i : κ, c := Finset.prod_le_prod fun i _ => h _ _
      _ = c ^ Fintype.card κ := by rw [prod_const, card_univ]
  calc ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ • ∏ i, Z (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm κ, c ^ Fintype.card κ := Finset.sum_le_sum fun σ _ => step σ
    _ = (Fintype.card κ).factorial * c ^ Fintype.card κ := by
        rw [sum_const, card_univ, Fintype.card_perm, smul_eq_mul]

/-- A rational matrix all of whose entries are integers has an integer
determinant. -/
theorem det_of_int (M : Matrix κ κ ℚ) (Z : Matrix κ κ ℤ) (h : ∀ i j, M i j = (Z i j : ℚ)) :
    M.det = (Z.det : ℚ) := by
  have hm : M = (Int.castRingHom ℚ).mapMatrix Z := by
    ext i j
    simpa using h i j
  rw [hm, ← RingHom.map_det]
  simp

end Det

/-! ### Clearing the denominators of the supplied rows -/

section Clear
variable {ι D : Type} [Fintype D] [Fintype ι]

/-- A common denominator of every supplied entry. -/
def clearDen (L : ι → D → ℚ) : ℕ := ∏ i : ι, ∏ k : D, (L i k).den

theorem clearDen_pos (L : ι → D → ℚ) : 0 < clearDen L :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (L _ _).den_pos

theorem clearDen_dvd (L : ι → D → ℚ) (i : ι) (k : D) : (L i k).den ∣ clearDen L :=
  dvd_trans (Finset.dvd_prod_of_mem (fun k => (L i k).den) (mem_univ k))
    (Finset.dvd_prod_of_mem (fun i => ∏ k : D, (L i k).den) (mem_univ i))

private theorem int_of_dvd_den (q : ℚ) (n : ℕ) (h : q.den ∣ n) : ∃ z : ℤ, (n : ℚ) * q = z := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨(m : ℤ) * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ) (m : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- The cleared supplied entries, as integers. -/
def zRow (L : ι → D → ℚ) (i : ι) (k : D) : ℤ := ((clearDen L : ℚ) * L i k).num

theorem zRow_cast (L : ι → D → ℚ) (i : ι) (k : D) :
    ((zRow L i k : ℚ)) = (clearDen L : ℚ) * L i k := by
  obtain ⟨z, hz⟩ := int_of_dvd_den (L i k) (clearDen L) (clearDen_dvd L i k)
  rw [zRow, hz, Rat.num_intCast]

theorem zRow_abs_le {L : ι → D → ℚ} {b : ℕ} (hL : ∀ i k, Fits (L i k) b) (i : ι) (k : D) :
    (zRow L i k).natAbs ≤ clearDen L * 2 ^ b := by
  have h1 : |((zRow L i k : ℤ) : ℚ)| ≤ (clearDen L : ℚ) * 2 ^ b := by
    rw [zRow_cast, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ (clearDen L : ℚ))]
    exact mul_le_mul_of_nonneg_left (hL i k).abs_le (by positivity)
  have e : (((zRow L i k).natAbs : ℕ) : ℚ) = |((zRow L i k : ℤ) : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h2 : (((zRow L i k).natAbs : ℕ) : ℚ) ≤ ((clearDen L : ℕ) : ℚ) * 2 ^ b := by
    rw [e]; exact h1
  exact_mod_cast h2

end Clear

/-! ### The inverse Gram entries as ratios of integer determinants -/

section Gram
open ThresholdCounting.Guard7
variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι]
    (L : ι → D → ℚ) (R : Finset ι)

/-- The cleared Gram matrix: an integer matrix. -/
def zGram : Matrix ↥R ↥R ℤ := fun i j => ∑ k : D, zRow L i.val k * zRow L j.val k

omit [DecidableEq ι] in
theorem zGram_cast (i j : ↥R) :
    ((zGram L R i j : ℤ) : ℚ) = (clearDen L : ℚ) ^ 2 * (L i.val ⬝ᵥ L j.val) := by
  rw [zGram]
  push_cast
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [zRow_cast, zRow_cast]; ring

/-- The cleared Gram matrix with one column replaced by a cleared unit
vector: the numerator of one inverse Gram entry. -/
def zGramCol (p j : ↥R) : Matrix ↥R ↥R ℤ :=
  (zGram L R).updateCol j (fun q => if q = p then ((clearDen L : ℤ)) ^ 2 else 0)

variable {L R}

theorem zGram_det_cast :
    ((zGram L R).det : ℚ) = ((clearDen L : ℚ) ^ 2) ^ R.card * (gramM L R).det := by
  have h : ∀ i j, ((clearDen L : ℚ) ^ 2 • gramM L R) i j = ((zGram L R i j : ℤ) : ℚ) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, zGram_cast]
    rfl
  rw [← det_of_int _ (zGram L R) h, Matrix.det_smul, Fintype.card_coe]

theorem zGramCol_det_cast (p j : ↥R) :
    ((zGramCol L R p j).det : ℚ) =
      ((clearDen L : ℚ) ^ 2) ^ R.card * (gramM L R).cramer (Pi.single p 1) j := by
  have h : ∀ i j', ((clearDen L : ℚ) ^ 2 • (gramM L R).updateCol j (Pi.single p 1)) i j'
      = ((zGramCol L R p j i j' : ℤ) : ℚ) := by
    intro i j'
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.updateCol_apply, zGramCol,
      Matrix.updateCol_apply]
    by_cases hj : j' = j
    · subst hj
      simp only [↓reduceIte]
      by_cases hp : i = p
      · subst hp
        simp only [↓reduceIte, Pi.single_eq_same]
        push_cast
        ring
      · simp only [hp, ↓reduceIte, Pi.single_eq_of_ne hp]
        push_cast
        ring
    · simp only [hj, ↓reduceIte]
      rw [zGram_cast]
      rfl
  rw [← det_of_int _ (zGramCol L R p j) h, Matrix.det_smul, Fintype.card_coe,
    Matrix.cramer_apply]

theorem zGram_det_ne_zero (ind : LinearIndependent ℚ (fun i : R => L i)) :
    (zGram L R).det ≠ 0 := by
  intro hz
  have h := zGram_det_cast (L := L) (R := R)
  rw [hz] at h
  push_cast at h
  have hp : (0:ℚ) < (clearDen L : ℚ) := by exact_mod_cast clearDen_pos L
  have hc : ((clearDen L : ℚ) ^ 2) ^ R.card ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.ne')
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact hc h1
  · exact gramM_det_ne_zero ind h1

/-- The solution of the Gram system on a unit vector is the ratio of two
integer determinants. -/
theorem solve_single_ratio (p j : ↥R) :
    solve L R (Pi.single p 1) j = ((zGramCol L R p j).det : ℚ) / ((zGram L R).det : ℚ) := by
  rw [solve, zGram_det_cast, zGramCol_det_cast]
  have hp : (0:ℚ) < (clearDen L : ℚ) := by exact_mod_cast clearDen_pos L
  have hc : ((clearDen L : ℚ) ^ 2) ^ R.card ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.ne')
  rw [mul_div_mul_left _ _ hc]

end Gram

/-! ### The resulting size bound -/

section Bound
open ThresholdCounting.Guard7
variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι]

/-- The length of the inverse Gram entries: `m^2` for the permutation count
and `m` times the length of one cleared Gram entry. -/
def solveBits (b m dc : ℕ) : ℕ := m * m + (dc + 1 + 2 * b * (m * dc + 1)) * m

theorem solveBits_mono {b m dc b' m' dc' : ℕ} (hb : b ≤ b') (hm : m ≤ m') (hd : dc ≤ dc') :
    solveBits b m dc ≤ solveBits b' m' dc' := by
  unfold solveBits
  gcongr

omit [DecidableEq ι] in
theorem clearDen_le {L : ι → D → ℚ} {b : ℕ} (hL : ∀ i k, Fits (L i k) b) :
    clearDen L ≤ 2 ^ (b * Fintype.card ι * Fintype.card D) := by
  unfold clearDen
  calc ∏ i : ι, ∏ k : D, (L i k).den ≤ ∏ _i : ι, ∏ _k : D, 2 ^ b :=
        Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun k _ => (hL i k).reduced.2
    _ = 2 ^ (b * Fintype.card ι * Fintype.card D) := by
        rw [prod_const, prod_const, card_univ, card_univ, ← pow_mul, ← pow_mul]
        congr 1
        ring

omit [DecidableEq ι] in
private theorem zGram_entry_le {L : ι → D → ℚ} {R : Finset ι} {b : ℕ}
    (hL : ∀ i k, Fits (L i k) b) (i j : ↥R) :
    (zGram L R i j).natAbs ≤ (Fintype.card D + 1) * (clearDen L * 2 ^ b) ^ 2 := by
  refine le_trans ?_ (Nat.mul_le_mul_right ((clearDen L * 2 ^ b) ^ 2) (Nat.le_succ _))
  rw [zGram]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ k : D, (zRow L i.val k * zRow L j.val k).natAbs
      ≤ ∑ _k : D, (clearDen L * 2 ^ b) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (zRow_abs_le hL _ _) (zRow_abs_le hL _ _)
    _ = Fintype.card D * (clearDen L * 2 ^ b) ^ 2 := by
        rw [sum_const, card_univ, smul_eq_mul]

private theorem zGramCol_entry_le {L : ι → D → ℚ} {R : Finset ι} {b : ℕ}
    (hL : ∀ i k, Fits (L i k) b) (p j i j' : ↥R) :
    (zGramCol L R p j i j').natAbs ≤ (Fintype.card D + 1) * (clearDen L * 2 ^ b) ^ 2 := by
  rw [zGramCol, Matrix.updateCol_apply]
  by_cases hj : j' = j
  · simp only [hj, ↓reduceIte]
    have hcl : clearDen L ≤ clearDen L * 2 ^ b :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)
    have h2 : (clearDen L) ^ 2 ≤ (clearDen L * 2 ^ b) ^ 2 := Nat.pow_le_pow_left hcl 2
    have h3 : (clearDen L * 2 ^ b) ^ 2 ≤ (Fintype.card D + 1) * (clearDen L * 2 ^ b) ^ 2 :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    by_cases hp : i = p
    · simp only [hp, ↓reduceIte]
      have h4 : (((clearDen L : ℤ)) ^ 2).natAbs = (clearDen L) ^ 2 := by simp
      omega
    · simp only [hp, ↓reduceIte]
      simp
  · simp only [hj, ↓reduceIte]
    exact zGram_entry_le hL i j'

/-- Every inverse Gram entry of an independent set of rows fits in
`solveBits` bits: the clocked elimination never needs long numbers. -/
theorem solve_single_fits {L : ι → D → ℚ} {R : Finset ι} {b : ℕ}
    (hL : ∀ i k, Fits (L i k) b) (ind : LinearIndependent ℚ (fun i : R => L i)) (p j : ↥R) :
    Fits (solve L R (Pi.single p 1) j) (solveBits b (Fintype.card ι) (Fintype.card D)) := by
  set m := Fintype.card ι with hm
  set dc := Fintype.card D with hdc
  have hcard : R.card ≤ m := by
    rw [hm, ← Fintype.card_coe R]
    exact Fintype.card_le_of_injective (fun i => i.val) Subtype.val_injective
  have hc : (dc + 1) * (clearDen L * 2 ^ b) ^ 2 ≤ 2 ^ (dc + 1 + 2 * b * (m * dc + 1)) := by
    have h1 : dc + 1 ≤ 2 ^ (dc + 1) := Nat.lt_two_pow_self.le
    have h2 : clearDen L * 2 ^ b ≤ 2 ^ (b * m * dc + b) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (clearDen_le hL)
    have h3 : (clearDen L * 2 ^ b) ^ 2 ≤ 2 ^ (2 * (b * m * dc + b)) := by
      calc (clearDen L * 2 ^ b) ^ 2 ≤ (2 ^ (b * m * dc + b)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 2 ^ (2 * (b * m * dc + b)) := by rw [← pow_mul]; congr 1; ring
    calc (dc + 1) * (clearDen L * 2 ^ b) ^ 2
        ≤ 2 ^ (dc + 1) * 2 ^ (2 * (b * m * dc + b)) := Nat.mul_le_mul h1 h3
      _ = 2 ^ (dc + 1 + 2 * (b * m * dc + b)) := by rw [← pow_add]
      _ = 2 ^ (dc + 1 + 2 * b * (m * dc + 1)) := by congr 1; ring
  have key : ∀ Z : Matrix ↥R ↥R ℤ,
      (∀ i j, (Z i j).natAbs ≤ (dc + 1) * (clearDen L * 2 ^ b) ^ 2) →
      Z.det.natAbs ≤ 2 ^ solveBits b m dc := by
    intro Z hZ
    refine (intDet_natAbs_le Z _ hZ).trans ?_
    set n := Fintype.card ↥R with hn
    have hnm : n ≤ m := by rw [hn, Fintype.card_coe]; exact hcard
    have hfac : n.factorial ≤ 2 ^ (m * m) := by
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ (m * m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hnm hnm)
    have hpow : ((dc + 1) * (clearDen L * 2 ^ b) ^ 2) ^ n ≤
        2 ^ ((dc + 1 + 2 * b * (m * dc + 1)) * m) := by
      calc ((dc + 1) * (clearDen L * 2 ^ b) ^ 2) ^ n
          ≤ (2 ^ (dc + 1 + 2 * b * (m * dc + 1))) ^ n := Nat.pow_le_pow_left hc n
        _ = 2 ^ ((dc + 1 + 2 * b * (m * dc + 1)) * n) := by rw [← pow_mul]
        _ ≤ 2 ^ ((dc + 1 + 2 * b * (m * dc + 1)) * m) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hnm)
    calc n.factorial * ((dc + 1) * (clearDen L * 2 ^ b) ^ 2) ^ n
        ≤ 2 ^ (m * m) * 2 ^ ((dc + 1 + 2 * b * (m * dc + 1)) * m) := Nat.mul_le_mul hfac hpow
      _ = 2 ^ solveBits b m dc := by rw [← pow_add, solveBits]
  exact ⟨(zGramCol L R p j).det, (zGram L R).det, zGram_det_ne_zero ind,
    solve_single_ratio p j, key _ (zGramCol_entry_le hL p j), key _ (zGram_entry_le hL)⟩

end Bound

end ThresholdCounting.Gcost
