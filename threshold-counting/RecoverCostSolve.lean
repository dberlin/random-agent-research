module

public import RecoverOption
public import FitWalk

@[expose] public section

/-!
# The instrumented exact solve and full check (`walkCandidate`)

`cwalkCandidate` forms the normal equations of the sampled rows (stored `t × t` table),
computes the right side, checks independence and solves by charged elimination.
It checks the residual on every observation only after a successful solve.
Entry reads from a stored table are charged its size.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

/-- Construct one list cell, increment its counter and visit the cell. -/
abbrev indexStep (n : ℕ) := 2 + (4 * (n + 1) + 5)^2

lemma list_sum_finRange {n : ℕ} (g : Fin n → ℚ) : ((List.finRange n).map g).sum = ∑ i, g i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

variable {m t : ℕ}

/-! ### The residual check -/

/-- The residual vector `M *ᵥ x - f`, stored. -/
def cresidual (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (x : Fin t → ℚ) :
    Counted (Fin m → ℚ) :=
  cvec fun i => do
    let r ← csum (fun k => do tick (m * t + t + indexStep t); cmul (M i k) (x k)) (List.finRange t)
    tick m
    csub r (f i)

lemma cresidual_val (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (x : Fin t → ℚ) :
    (cresidual M f x).val = M *ᵥ x - f := by
  funext i
  simp [cresidual, csum_val, list_sum_finRange, mulVec, dotProduct]

/-- Sizes in the residual check. -/
abbrev resBits (t e D : ℕ) : ℕ := (e + D + 1) * t + e + 1

lemma cresidual_fits {M : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ} {x : Fin t → ℚ} {e D : ℕ}
    (hM : ∀ i k, Fits (M i k) e) (hf : ∀ i, Fits (f i) e) (hx : ∀ k, Fits (x k) D) (i : Fin m) :
    Fits ((cresidual M f x).val i) (resBits t e D) := by
  rw [cresidual_val]
  have := (Fits.sum univ (fun k => M i k * x k) (n := e + D) fun k => (hM i k).mul (hx k)).sub (hf i)
  simpa [mulVec, dotProduct, resBits] using this

lemma cresidual_cost {M : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ} {x : Fin t → ℚ} {e D G : ℕ}
    (hM : ∀ i k, Fits (M i k) e) (hf : ∀ i, Fits (f i) e) (hx : ∀ k, Fits (x k) D)
    (hG : resBits t e D + D ≤ G) :
    (cresidual M f x).cost ≤
      m * (sumB t (m * t + t + indexStep t + (4 * G + 5) ^ 2) (e + D) + m + (4 * G + 5) ^ 2 + 1) := by
  have heG : e ≤ G := by simp only [resBits] at hG; omega
  have hDG : D ≤ G := by omega
  apply cvec_cost
  intro i
  have hsum := csum_fits (fun k => do tick (m * t + t + indexStep t); cmul (M i k) (x k)) (List.finRange t)
    (s := e + D) (fun k _ => by simpa using (hM i k).mul (hx k))
  simp only [List.length_finRange] at hsum
  have h1 := csum_cost (fun k => do tick (m * t + t + indexStep t); cmul (M i k) (x k)) (List.finRange t)
    (c := m * t + t + indexStep t + (4 * G + 5) ^ 2) (s := e + D)
    (fun k _ => by
      simp only [bind_cost, tick_cost, cmul_cost]
      have := opCost_le' (hM i k) (hx k) heG hDG
      omega)
    (fun k _ => by simpa using (hM i k).mul (hx k))
  simp only [List.length_finRange] at h1
  have h2 := opCost_le' hsum (hf i) (G := G) (by simp only [resBits] at hG; omega) heG
  simp only [bind_cost, tick_cost, csub_cost]
  omega

/-- The counted residual check `hammingNorm (M *ᵥ x - f) ≤ u`. -/
def cpass (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (x : Fin t → ℚ) :
    Counted Bool := do
  let res ← cresidual M f x
  let h ← chamming m res
  cle (h : ℚ) (u : ℚ)

theorem cpass_val (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (x : Fin t → ℚ) :
    (cpass M f u x).val = decide (hammingNorm (M *ᵥ x - f) ≤ u) := by
  simp only [cpass, bind_val, cle_val, chamming_val, cresidual_val]
  simp

/-- Explicit bound for the residual check, all operands of size at most `G`. -/
abbrev passB (m t e D G : ℕ) : ℕ :=
  m * (sumB t (m * t + t + indexStep t + (4 * G + 5) ^ 2) (e + D) + m + (4 * G + 5) ^ 2 + 1) +
    m * (m + 2 + 2 * (4 * G + 5) ^ 2) + (4 * G + 5) ^ 2

theorem cpass_cost (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (x : Fin t → ℚ)
    {e D G : ℕ} (hM : ∀ i k, Fits (M i k) e) (hf : ∀ i, Fits (f i) e) (hx : ∀ k, Fits (x k) D)
    (hG : resBits t e D + D + m + scalarBits u ≤ G) :
    (cpass M f u x).cost ≤ passB m t e D G := by
  have h1 := cresidual_cost (G := G) hM hf hx (by omega)
  have hm2 : m ≤ 2 ^ G := (show m ≤ G by omega).trans Nat.lt_two_pow_self.le
  have h2 := chamming_cost m _ (cresidual_fits hM hf hx) (G := G) (by omega) hm2
  have hc : (chamming m (cresidual M f x).val).val ≤ m := by
    rw [chamming]; exact (ccount_le _ _).trans (by simp)
  have h3 : opCost ((chamming m (cresidual M f x).val).val : ℚ) (u : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_le' (Fits.natLe hc) (Fits.of_bits (u : ℚ)) (by omega) (by omega)
  simp only [cpass, bind_cost, cle_cost, passB]
  omega

/-! ### The solve -/

/-- The stored normal-equation table `Aᵀ A` of the sampled rows. -/
def cgram (M : Matrix (Fin m) (Fin t) ℚ) (idx : Fin (Fintype.card (Fin t)) → Fin m) :
    Counted (Fin t → Fin t → ℚ) :=
  cmat fun k l => csum (fun i => do
    tick (2 * (m * t + t) + indexStep t)
    cmul (M (idx i) k) (M (idx i) l)) (List.finRange (Fintype.card (Fin t)))

lemma cgram_val (M : Matrix (Fin m) (Fin t) ℚ) (idx : Fin (Fintype.card (Fin t)) → Fin m) :
    ((cgram M idx).val : Matrix (Fin t) (Fin t) ℚ) = (M.submatrix idx id)ᵀ * M.submatrix idx id := by
  funext k l
  simp only [cgram, cmat_val, csum_val, bind_val, cmul_val, list_sum_finRange]
  rw [Matrix.mul_apply]
  rfl

/-- The stored right side `Aᵀ (f ∘ idx)`. -/
def crhs (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (idx : Fin (Fintype.card (Fin t)) → Fin m) :
    Counted (Fin t → ℚ) :=
  cvec fun k => csum (fun i => do
    tick (m * t + t + m + indexStep t)
    cmul (M (idx i) k) (f (idx i))) (List.finRange (Fintype.card (Fin t)))

lemma crhs_val (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) :
    (crhs M f idx).val = (M.submatrix idx id)ᵀ *ᵥ (f ∘ idx) := by
  funext k
  simp only [crhs, cvec_val, csum_val, bind_val, cmul_val, list_sum_finRange]
  rfl

/-- The counted `walkCandidate`. -/
noncomputable def cwalkCandidate (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) : Counted (Option (Fin t → ℚ)) := do
  let B ← cgram M idx
  let b ← crhs M f idx
  let result ← csolveOption B b
  match result with
  | none => pure none
  | some x => do
    let ok ← cpass M f u x
    pure (if ok then some x else none)

theorem cwalkCandidate_val (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) :
    (cwalkCandidate M f u idx).val = walkCandidate M f u idx := by
  have hB := cgram_val M idx
  rw [cwalkCandidate, walkCandidate]
  simp only [bind_val, csolveOption_val, hB, crhs_val]
  by_cases hd : ((M.submatrix idx id)ᵀ * M.submatrix idx id).det = 0
  · simp only [hd, ite_true, pure_val]
  · simp only [hd, ite_false, bind_val, pure_val, cpass_val, decide_eq_true_eq]

/-- Sizes of the solve: normal-equation entries and solution entries. -/
abbrev gramBits (t e : ℕ) : ℕ := (2 * e + 1) * t
abbrev solBits (t e : ℕ) : ℕ := 2 * detBits t (gramBits t e)

lemma gram_fits {M : Matrix (Fin m) (Fin t) ℚ} {idx : Fin (Fintype.card (Fin t)) → Fin m} {e : ℕ}
    (hM : ∀ i k, Fits (M i k) e) (k l : Fin t) :
    Fits (((M.submatrix idx id)ᵀ * M.submatrix idx id) k l) (gramBits t e) := by
  rw [Matrix.mul_apply]
  have := Fits.sum univ (fun i => (M.submatrix idx id)ᵀ k i * M.submatrix idx id i l)
    (n := 2 * e) (fun i => by simpa [two_mul] using (hM _ _).mul (hM _ _))
  simpa [gramBits] using this

lemma rhs_fits {M : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ}
    {idx : Fin (Fintype.card (Fin t)) → Fin m} {e : ℕ}
    (hM : ∀ i k, Fits (M i k) e) (hf : ∀ i, Fits (f i) e) (k : Fin t) :
    Fits (((M.submatrix idx id)ᵀ *ᵥ (f ∘ idx)) k) (gramBits t e) := by
  simp only [mulVec, dotProduct]
  have := Fits.sum univ (fun i => (M.submatrix idx id)ᵀ k i * (f ∘ idx) i)
    (n := 2 * e) (fun i => by simpa [two_mul] using (hM _ _).mul (hf _))
  simpa [gramBits] using this

lemma upd_fits {B : Matrix (Fin t) (Fin t) ℚ} {b : Fin t → ℚ} {g : ℕ} (hB : ∀ i j, Fits (B i j) g)
    (hb : ∀ i, Fits (b i) g) (k : Fin t) : ∀ i j, Fits (B.updateCol k b i j) g := by
  intro i j
  rw [updateCol_apply]
  split
  · exact hb i
  · exact hB i j

/-- A size certificate for the unique solution. Determinants are used only
in the proof of this height bound, not by the search. -/
lemma normalized_fits {B : Matrix (Fin t) (Fin t) ℚ} {b : Fin t → ℚ} {e : ℕ}
    (hB : ∀ i j, Fits (B i j) (gramBits t e)) (hb : ∀ i, Fits (b i) (gramBits t e))
    (k : Fin t) : Fits ((B.det⁻¹ • B.cramer b) k) (solBits t e) := by
  rw [Pi.smul_apply, cramer_apply, smul_eq_mul]
  have h1 := cdet_fits 0 t _ hB
  have h2 := cdet_fits 0 t _ (upd_fits hB hb k)
  rw [cdet_val] at h1 h2
  simpa [solBits, two_mul] using h1.inv.mul h2

/-- Every returned candidate has entries of size `solBits t e`. -/
theorem walkCandidate_fits {M : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ} {u : ℕ}
    {idx : Fin (Fintype.card (Fin t)) → Fin m} {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (hf : ∀ i, Fits (f i) e) {x : Fin t → ℚ} (h : walkCandidate M f u idx = some x) :
    ∀ k, Fits (x k) (solBits t e) := by
  unfold walkCandidate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
      exact normalized_fits (gram_fits (idx := idx) hM) (rhs_fits (idx := idx) hM hf)
    · cases h

/-- Explicit bound for one candidate (entries of size `e`, all operands of size `≤ G`). -/
abbrev candidateBound (m t e D G : ℕ) : ℕ :=
  t * (t * (sumB t (2 * (m * t + t) + indexStep t + (4 * G + 5) ^ 2) (2 * e) + 1) + 1) +
  t * (sumB t (m * t + t + m + indexStep t + (4 * G + 5) ^ 2) (2 * e) + 1) +
  optionSolveCost t (gramBits t e) + passB m t e D G

/-- Envelope used by the aggregate search bound. -/
abbrev candB (m t e G : ℕ) := candidateBound m t e (solBits t e) G

/-- The operand bound used for one candidate. -/
abbrev candG (m t e U : ℕ) : ℕ := resBits t e (solBits t e) + solBits t e + m + U

private theorem charge_candidate (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) {e D G : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (hf : ∀ i, Fits (f i) e) (hG : resBits t e D + D + m + scalarBits u ≤ G)
    (solution : ∀ B : Matrix (Fin t) (Fin t) ℚ, ∀ b x : Fin t → ℚ,
      (∀ i j, Fits (B i j) (gramBits t e)) → (∀ i, Fits (b i) (gramBits t e)) →
      (csolveOption B b).val = some x → ∀ k, Fits (x k) D) :
    (cwalkCandidate M f u idx).cost ≤ candidateBound m t e D G := by
  have hc : Fintype.card (Fin t) = t := Fintype.card_fin t
  have heG : e ≤ G := by simp only [resBits] at hG; omega
  -- the stored normal-equation table
  have hgram : (cgram M idx).cost ≤ t * (t * (sumB t (2 * (m * t + t) + indexStep t + (4 * G + 5) ^ 2) (2 * e) + 1) + 1) := by
    apply cmat_cost
    intro k l
    have := csum_cost (fun i => do
        tick (2 * (m * t + t) + indexStep t)
        cmul (M (idx i) k) (M (idx i) l)) (List.finRange (Fintype.card (Fin t)))
      (c := 2 * (m * t + t) + indexStep t + (4 * G + 5) ^ 2) (s := 2 * e)
      (fun i _ => by
        simp only [bind_cost, tick_cost, cmul_cost]
        have := opCost_le' (hM (idx i) k) (hM (idx i) l) heG heG
        omega)
      (fun i _ => by simpa [two_mul] using (hM (idx i) k).mul (hM (idx i) l))
    simpa [hc] using this
  have hBe : ∀ k l, Fits ((cgram M idx).val k l) (gramBits t e) := by
    intro k l; rw [cgram_val]; exact gram_fits hM k l
  have hrhs : (crhs M f idx).cost ≤ t * (sumB t (m * t + t + m + indexStep t + (4 * G + 5) ^ 2) (2 * e) + 1) := by
    apply cvec_cost
    intro k
    have := csum_cost (fun i => do
        tick (m * t + t + m + indexStep t)
        cmul (M (idx i) k) (f (idx i))) (List.finRange (Fintype.card (Fin t)))
      (c := m * t + t + m + indexStep t + (4 * G + 5) ^ 2) (s := 2 * e)
      (fun i _ => by
        simp only [bind_cost, tick_cost, cmul_cost]
        have := opCost_le' (hM (idx i) k) (hf (idx i)) heG heG
        omega)
      (fun i _ => by simpa [two_mul] using (hM (idx i) k).mul (hf (idx i)))
    simpa [hc] using this
  have hbe : ∀ k, Fits ((crhs M f idx).val k) (gramBits t e) := by
    intro k; rw [crhs_val]; exact rhs_fits hM hf k
  have hs := csolveOption_cost (A := (cgram M idx).val) (f := (crhs M f idx).val) hBe hbe
  simp only [cwalkCandidate, bind_cost, candidateBound]
  split
  · simp only [pure_cost]; omega
  · next x hx =>
    have hxfits := solution _ _ x hBe hbe hx
    have hpass := cpass_cost M f u x hM hf hxfits (G := G) hG
    simp only [bind_cost, pure_cost]
    omega

theorem cwalkCandidate_cost (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) {e G : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (hf : ∀ i, Fits (f i) e) (hG : candG m t e (scalarBits u) ≤ G) :
    (cwalkCandidate M f u idx).cost ≤ candB m t e G := by
  apply charge_candidate M f u idx hM hf (D := solBits t e) hG
  intro B b x hB hb hx
  rw [csolveOption_val] at hx
  split at hx
  · cases hx
  · cases hx
    exact normalized_fits hB hb

set_option synthInstance.maxSize 16000 in
/-- For a given sampled tuple, both solving and the entire residual check have
absolute polynomial cost. No assumption that a solution passes either test;
construction and enumeration of the sample space are separate operations. -/
theorem cwalkCandidate_polynomial (M : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card (Fin t)) → Fin m) {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (hf : ∀ i, Fits (f i) e) :
    (cwalkCandidate M f u idx).cost ≤ (gramBits t e + t + t + 2 + m + e + scalarBits u) ^ 200 := by
  set T := gramBits t e + t + t + 2 + m + e + scalarBits u
  have ht : 2 ≤ T := by omega
  have he : e ≤ T := by omega
  have hm : m ≤ T := by omega
  have hn : t ≤ T := by omega
  have hu : scalarBits u ≤ T := by omega
  have hg : gramBits t e + t + t + 2 ≤ T := by omega
  let D := T ^ 16
  let G := resBits t e D + D + m + scalarBits u
  refine (charge_candidate M f u idx hM hf (D := D) (G := G) le_rfl ?_).trans ?_
  · intro B b x hB hb hx k
    exact (csolveOption_fits hB hb hx k).mono (candidate_poly ht hn (show gramBits t e ≤ T by omega)).2
  · have : Fact (2 ≤ T) := ⟨ht⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw T 1 m 1 0 := ⟨by simpa using hm⟩
    have : Pw T 1 e 1 0 := ⟨by simpa using he⟩
    have : Pw T 1 t 1 0 := ⟨by simpa using hn⟩
    have : Pw T 1 (scalarBits u) 1 0 := ⟨by simpa using hu⟩
    have : Pw T 1 D 16 0 := ⟨by simp [D]⟩
    have : Pw T 1 G 30 0 := ⟨by
      rw [one_pow, mul_one]
      unfold G resBits
      exact Pw.bound1 T _ ht (by decide)⟩
    have : Pw T 1 (optionSolveCost t (gramBits t e)) 155 0 :=
      ⟨by simpa using optionSolveCost_poly hg⟩
    unfold candidateBound passB
    exact Pw.bound1 T _ ht (by decide)

#check cwalkCandidate_polynomial
#print axioms cwalkCandidate_polynomial

#print axioms cwalkCandidate_val
#print axioms cwalkCandidate_cost
#print axioms walkCandidate_fits

end ThresholdCounting.Recover
