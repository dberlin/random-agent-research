module

public import RecoverCostMain

@[expose] public section

/-!
# Theorem 8: bit cost of the recovery algorithm

`recover_cost`: under the hypotheses of Theorem 8 the instrumented algorithm `crecover`
returns exactly `(L, E)` and its cost is at most `((r+2)^(r+1))^4000 · N^10000`, where `N`
is the binary input length: the two dimensions, the binary sizes of all entries of `W`, and
the binary sizes of `d` and `γ`.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {s v : ℕ}

/-- The binary input length of `(W, d, γ)`. -/
def inputSize (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) : ℕ :=
  s + v + ∑ i, ∑ j, scalarBits (W i j) + scalarBits (d : ℚ) + scalarBits (γ : ℚ)

lemma two_le_scalarBits (q : ℚ) : 2 ≤ scalarBits q := by
  unfold scalarBits; omega

lemma budget_bits {γ t N : ℕ} (hN : 1 ≤ N) (hγ : scalarBits (γ : ℚ) ≤ N) (ht : t ≤ N) :
    scalarBits ((γ * (t + 1) : ℕ) : ℚ) ≤ 16 * N := by
  have e : ((γ * (t + 1) : ℕ) : ℚ) = (γ : ℚ) * ((t + 1 : ℕ) : ℚ) := by push_cast; ring
  have h := ((Fits.of_bits (γ : ℚ)).mul (Fits.natSelf (t + 1))).bits
  rw [← e] at h
  omega

private lemma check_total {N K s v t e D G : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    [Pw N K s 1 0] [Pw N K v 1 0] [Pw N K t 1 0] [Pw N K e 10 2]
    [Pw N K D 20 4] [Pw N K G 40 8] :
    checkB s v t e D G ≤ N^500*K^200 := by
  have : Fact (2 ≤ N) := ⟨hN⟩
  have : Fact (1 ≤ K) := ⟨hK⟩
  obtain ⟨op,hop⟩ : ∃ x, x = (4 * G + 5)^2 := ⟨_,rfl⟩
  have : Pw N K op 90 16 := ⟨by rw [hop]; exact Pw.bound N K _ hN hK (by decide) (by decide)⟩
  obtain ⟨dot,hdot⟩ : ∃ x, x = sumB t (v*t+t+indexStep t+op) (e+D) := ⟨_,rfl⟩
  have : Pw N K dot 120 30 := ⟨by
    rw [hdot]; exact Pw.bound N K _ hN hK (by decide) (by decide)⟩
  obtain ⟨cells,hcells⟩ : ∃ x, x = s*(v*(s*v+1)+t*(s*t+1))+3*(s*v)*(s*v) := ⟨_,rfl⟩
  have : Pw N K cells 30 0 := ⟨by
    rw [hcells]; exact Pw.bound N K _ hN hK (by decide) (by decide)⟩
  obtain ⟨res,hres⟩ : ∃ x, x = cells+s*(v*(dot+v+op+1)+1)+2*(s*(v*(op+1)+1)) := ⟨_,rfl⟩
  have : Pw N K res 150 40 := ⟨by
    rw [hres]; exact Pw.bound N K _ hN hK (by decide) (by decide)⟩
  obtain ⟨unit,hunit⟩ : ∃ x, x = s*v+2+2*op := ⟨_,rfl⟩
  have : Pw N K unit 100 20 := ⟨by
    rw [hunit]; exact Pw.bound N K _ hN hK (by decide) (by decide)⟩
  rw [checkB,← hop,← hdot,← hcells,← hres,← hunit]
  exact Pw.bound N K _ hN hK (by decide) (by decide)
/-- The arithmetic behind `cattempt_cost`. -/
lemma attempt_total_pw {N K s v t e₁ e₂ F₁ F₂ : ℕ} (hN : 2 ≤ N) (hK1 : 1 ≤ K) (hs : s ≤ N)
    (hv : v ≤ N) (ht : t ≤ N) (he₁ : e₁ = 2 * (K * ((2 * N + 1) * N + 1)))
    (he₂ : e₂ = 2 * (K * ((2 * e₁ + 1) * N + 1))) (hF₁ : F₁ ≤ N ^ 2000 * K ^ 400)
    (hF₂ : F₂ ≤ N ^ 4000 * K ^ 1200) :
    v * (colPrep N + F₁ + 3 * (4 * (16 * N) + 5) ^ 2 + 3 + 2 * (16 * N)) +
      (2 * (4 * (16 * N) + 5) ^ 2 + v * (colPrep N + F₁ + 1) + 16 * N + (v * v + v)) +
      (s * (v * (s * v + 1)) + (s * (F₂ + 1) + (s * s + s))) +
      checkB s v t e₁ e₂ ((e₁ + e₂ + 1) * N + e₁ + e₂ + 4 * N + 1) ≤ N ^ 9000 * K ^ 3000 := by
  have : Fact (2 ≤ N) := ⟨hN⟩
  have : Fact (1 ≤ K) := ⟨hK1⟩
  have : Pw N K N 1 0 := ⟨by simp⟩
  have : Pw N K K 0 1 := ⟨by simp⟩
  have : Pw N K s 1 0 := ⟨by simpa using hs⟩
  have : Pw N K v 1 0 := ⟨by simpa using hv⟩
  have : Pw N K t 1 0 := ⟨by simpa using ht⟩
  have : Pw N K F₁ 2000 400 := ⟨hF₁⟩
  have : Pw N K F₂ 4000 1200 := ⟨hF₂⟩
  have : Pw N K e₁ 10 2 := ⟨by rw [he₁]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  have : Pw N K e₂ 20 4 := ⟨by rw [he₂]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (e₁ + e₂ + 1) * N + e₁ + e₂ + 4 * N + 1 := ⟨_, rfl⟩
  have : Pw N K G 40 8 := ⟨by rw [hG]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  have hc := check_total (s := s) (v := v) (t := t) (e := e₁) (D := e₂) (G := G) hN hK1
  obtain ⟨cols,hcols⟩ : ∃ x, x = colPrep N + F₁ := ⟨_,rfl⟩
  have : Pw N K cols 2010 400 := ⟨by
    rw [hcols]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  obtain ⟨op,hop⟩ : ∃ x, x = (4 * (16 * N) + 5)^2 := ⟨_,rfl⟩
  have : Pw N K op 24 0 := ⟨by rw [hop]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  obtain ⟨col,hcol⟩ : ∃ x, x = v * (cols + 3*op + 3 + 2*(16*N)) +
      (2*op+v*(cols+1)+16*N+(v*v+v)) := ⟨_,rfl⟩
  have : Pw N K col 2040 400 := ⟨by
    rw [hcol]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)⟩
  obtain ⟨check,hcheck⟩ : ∃ x, x = checkB s v t e₁ e₂ G := ⟨_,rfl⟩
  have : Pw N K check 500 200 := ⟨hcheck.le.trans hc⟩
  rw [← hG,← hcols,← hop,← hcol,← hcheck]
  exact Pw.bound N K _ hN hK1 (by decide) (by decide)

/-- `(16 N)^400 ≤ N^2000` for `N ≥ 2`. -/
lemma pow400_le {N K : ℕ} (hN : 2 ≤ N) : (16 * N) ^ 400 * K ^ 400 ≤ N ^ 2000 * K ^ 400 := by
  have h16 : 16 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 4)
  have : 16 * N ≤ N ^ 5 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ h16
  have gen : ∀ k : ℕ, (16 * N) ^ k * K ^ k ≤ N ^ (5 * k) * K ^ k := fun k => by
    rw [pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left this _)
  have := gen 400
  rwa [show 5 * 400 = 2000 from rfl] at this

lemma pow400_le' {N K e₁ : ℕ} (hN : 2 ≤ N) (hK1 : 1 ≤ K)
    (he₁ : e₁ = 2 * (K * ((2 * N + 1) * N + 1))) :
    (e₁ + N) ^ 400 * K ^ 400 ≤ N ^ 4000 * K ^ 1200 := by
  have : e₁ + N ≤ N ^ 10 * K ^ 2 := by
    have : Fact (2 ≤ N) := ⟨hN⟩
    have : Fact (1 ≤ K) := ⟨hK1⟩
    have : Pw N K N 1 0 := ⟨by simp⟩
    have : Pw N K K 0 1 := ⟨by simp⟩
    rw [he₁]; exact Pw.bound N K _ hN hK1 (by decide) (by decide)
  have gen : ∀ k : ℕ, (e₁ + N) ^ k * K ^ k ≤ N ^ (10 * k) * K ^ (2 * k + k) := fun k => by
    have h := Nat.mul_le_mul_right (K ^ k) (Nat.pow_le_pow_left this k)
    calc (e₁ + N) ^ k * K ^ k ≤ (N ^ 10 * K ^ 2) ^ k * K ^ k := h
      _ = N ^ (10 * k) * K ^ (2 * k + k) := by rw [mul_pow, pow_add, pow_mul, pow_mul, mul_assoc]
  have := gen 400
  rwa [show 10 * 400 = 4000 from rfl, show 2 * 400 + 400 = 1200 from rfl] at this

/-- One attempt at a cap `≤ N` costs at most `N^9000 K^3000` when `K ≥ (cap+2)^(cap+1)`. -/
theorem cattempt_cost (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) {N K : ℕ} (hN : 2 ≤ N)
    (hs : s ≤ N) (hv : v ≤ N) (hW : ∀ i j, scalarBits (W i j) ≤ N)
    (hd : scalarBits (d : ℚ) ≤ N) (hγ : scalarBits (γ : ℚ) ≤ N) (hcap : cap ≤ N)
    (hK : (cap + 2) ^ (cap + 1) ≤ K) :
    (cattempt W d γ cap).cost ≤ N ^ 9000 * K ^ 3000 := by
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hK
  have WF : ∀ i j, Fits (W i j) N := fun i j => Fits.ofBits (hW i j)
  have hKt : ∀ t ≤ cap, (t + 2) ^ (t + 1) ≤ K := fun t ht =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega)
      (by omega))) hK
  have hKt1 : ∀ t ≤ cap, (t + 1) ^ (t + 1) ≤ K := fun t ht =>
    le_trans (Nat.pow_le_pow_left (by omega) _) (hKt t ht)
  -- the column fits
  have hF₁ : ∀ (J : List (Fin v)) (j : Fin v), J.length ≤ cap →
      (ccolFit W J j (γ * (J.length + 1))).cost ≤
        colPrep N + (16 * N) ^ 400 * K ^ 400 := by
    intro J j hJ
    apply ccolFit_cost W J j _ hs hv (hJ.trans hcap)
    exact cfitSearch_cost _ _ _ (e := N) (by omega) (hKt _ hJ) (by omega) (by omega) (by omega)
      (budget_bits (by omega) hγ (by omega)) (fun i k => WF i (J.get k)) (fun i => WF i j)
  have hscan := ccolScan_cost W γ cap (Z := 16 * N) (by omega) (by omega) hF₁ (List.finRange v)
  rw [List.length_finRange] at hscan
  -- sizes of the coordinates and of the row fits
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = 2 * (K * ((2 * N + 1) * N + 1)) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = 2 * (K * ((2 * e₁ + 1) * N + 1)) := ⟨_, rfl⟩
  have hNe₁ : N ≤ e₁ := by
    rw [he₁]
    have : N ≤ (2 * N + 1) * N + 1 := by nlinarith
    have : (2 * N + 1) * N + 1 ≤ K * ((2 * N + 1) * N + 1) := Nat.le_mul_of_pos_left _ hK1
    omega
  have hsol₁ : ∀ t ≤ cap, solBits t N ≤ e₁ := by
    intro t ht
    rw [he₁]
    simp only [solBits, detBits, gramBits]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hKt1 t ht)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1))
  have hsol₂ : ∀ t ≤ cap, solBits t e₁ ≤ e₂ := by
    intro t ht
    rw [he₂]
    simp only [solBits, detBits, gramBits]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hKt1 t ht)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1))
  have hF₁b := pow400_le (K := K) hN
  have hF₂b := pow400_le' hN hK1 he₁
  have htot := fun t (ht : t ≤ N) => attempt_total_pw (s := s) (v := v) (t := t) hN hK1 hs hv ht
    he₁ he₂ hF₁b hF₂b
  have htot0 := htot 0 (by omega)
  simp only [cattempt, bind_cost]
  split
  · simp only [pure_cost, add_zero]
    omega
  · next J hJv =>
    have hJ : J.length ≤ cap := colScan_length (by rw [← ccolScan_val]; exact hJv)
    have hco := ccoords_cost W γ J (Z := 16 * N) (F := colPrep N + (16 * N) ^ 400 * K ^ 400) (by omega)
      (by omega) (fun j => hF₁ J j hJ)
    simp only [bind_cost]
    split
    · simp only [pure_cost, add_zero]
      omega
    · next B hBv =>
      have hB : ∀ k j, Fits (B k j) e₁ := fun k j =>
        (coords_fits WF (by rw [← ccoords_val]; exact hBv) k j).mono (hsol₁ _ hJ)
      have hF₂ : ∀ i, (cfitSearch Bᵀ (W i) d).cost ≤ (e₁ + N) ^ 400 * K ^ 400 := fun i =>
        cfitSearch_cost _ _ _ (e := e₁) (by omega) (hKt _ hJ) (by omega) (by omega) (by omega)
          (by omega) (fun j k => hB k j) (fun j => (WF i j).mono hNe₁)
      have hrow := crowFits_cost W d B hF₂
      simp only [bind_cost]
      split
      · simp only [pure_cost, add_zero]
        omega
      · next X hXv =>
        have hX : ∀ i k, Fits (X i k) e₂ := fun i k =>
          (rowFits_fits (fun i j => (WF i j).mono hNe₁) hB
            (by rw [← crowFits_val]; exact hXv) i k).mono (hsol₂ _ hJ)
        have hres : resBits J.length e₁ e₂ + e₂ + s + v + scalarBits (d : ℚ) +
            scalarBits (γ : ℚ) ≤ (e₁ + e₂ + 1) * N + e₁ + e₂ + 4 * N + 1 := by
          have : (e₁ + e₂ + 1) * J.length ≤ (e₁ + e₂ + 1) * N :=
            Nat.mul_le_mul_left _ (by omega)
          simp only [resBits]
          omega
        have hchk := ccheck_cost W d γ B X (fun i j => (WF i j).mono hNe₁) hB hX hres
        have := htot J.length (hJ.trans hcap)
        omega

/-- Under the hypotheses of Theorem 8, both orientations at the true rank cannot both fail. -/
theorem attemptBoth_isSome {W L E : Matrix (Fin s) (Fin v) ℚ} {d γ r : ℕ}
    (hW : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1)))) :
    (attemptBoth W d γ r).isSome := by
  unfold attemptBoth
  rcases hd with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
  · rw [attempt_complete hW her hec hrow (hr ▸ hcol) hr.le]
    rfl
  · cases h : attempt W d γ r with
    | some LE => rfl
    | none =>
      have hWt : Wᵀ = Lᵀ + Eᵀ := by rw [hW, transpose_add]
      have hrt : Lᵀ.rank = r := (rank_transpose L).trans hr
      have := attempt_complete (d := γ) (γ := d) hWt
        (fun i => by rw [row_transpose]; exact hec i)
        (fun j => by rw [col_transpose]; exact her j)
        (by rw [row_transpose]; exact hcol)
        (by rw [col_transpose, hrt]; exact hrow) hrt.le
      simp only [this, Option.map_some, transpose_transpose]
      rfl

/-- **Theorem 8 (implicit recovery), with its bit cost.** Under the hypotheses of the
theorem, the instrumented algorithm returns exactly `(L, E)` (its output is that of
`recover`, which sees only `W`, `d`, `γ`), at cost at most
`((r+2)^(r+1))^4000 · N^10000` where `N = inputSize W d γ` is the binary input length. -/
theorem recover_cost {W L E : Matrix (Fin s) (Fin v) ℚ} {d γ r : ℕ}
    (hW : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1)))) :
    (crecover W d γ).val = (L, E) ∧
      (crecover W d γ).cost ≤ ((r + 2) ^ (r + 1)) ^ 4000 * inputSize W d γ ^ 10000 := by
  refine ⟨(crecover_val W d γ).trans (recover_correct hW hr her hec hd), ?_⟩
  set N := inputSize W d γ with hNdef
  set K := (r + 2) ^ (r + 1) with hKdef
  have hdN : scalarBits (d : ℚ) ≤ N := by rw [hNdef, inputSize]; omega
  have hγN : scalarBits (γ : ℚ) ≤ N := by rw [hNdef, inputSize]; omega
  have hsN : s ≤ N := by rw [hNdef, inputSize]; omega
  have hvN : v ≤ N := by rw [hNdef, inputSize]; omega
  have hN : 2 ≤ N := (two_le_scalarBits _).trans hdN
  have hWN : ∀ i j, scalarBits (W i j) ≤ N := by
    intro i j
    have h1 : scalarBits (W i j) ≤ ∑ j, scalarBits (W i j) :=
      Finset.single_le_sum (f := fun j => scalarBits (W i j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, scalarBits (W i j) ≤ ∑ i, ∑ j, scalarBits (W i j) :=
      Finset.single_le_sum (f := fun i => ∑ j, scalarBits (W i j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hNdef, inputSize]; omega
  have hrs : r ≤ s := hr ▸ rank_le_height L
  have hrv : r ≤ v := hr ▸ rank_le_width L
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hrK : r + 1 ≤ K := by
    have : r + 2 ≤ (r + 2) ^ (r + 1) := Nat.le_self_pow (by omega) _
    omega
  -- one attempt in both orientations, at any cap `≤ r`
  have hC : ∀ c ≤ r, (cattemptBoth W d γ c).cost ≤ 2 * (N ^ 9000 * K ^ 3000) := by
    intro c hc
    have hKc : (c + 2) ^ (c + 1) ≤ K :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
    exact cattemptBoth_cost W d γ c
      (cattempt_cost W d γ c hN hsN hvN hWN hdN hγN (by omega) hKc)
      (cattempt_cost Wᵀ γ d c hN hvN hsN (fun i j => hWN j i) hγN hdN (by omega) hKc)
  have hz1 : opCost (d : ℚ) 0 ≤ (4 * N + 5) ^ 2 :=
    opCost_le' (Fits.ofBits hdN) Fits.zero le_rfl (Nat.zero_le _)
  have hz2 : opCost (γ : ℚ) 0 ≤ (4 * N + 5) ^ 2 :=
    opCost_le' (Fits.ofBits hγN) Fits.zero le_rfl (Nat.zero_le _)
  obtain ⟨M, hM⟩ : ∃ M, M = N ^ 9000 * K ^ 3000 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hfinal : ∀ x, x ≤ 2 * (4 * N + 5) ^ 2 + 2 * (4 * N + 5) ^ 2 +
      (r + 1) * (2 * M + 1) + (N + 1) → x ≤ K ^ 4000 * N ^ 10000 := by
    have : Fact (2 ≤ N) := ⟨hN⟩
    have : Fact (1 ≤ K) := ⟨hK1⟩
    have : Pw N K N 1 0 := ⟨by simp⟩
    have : Pw N K K 0 1 := ⟨by simp⟩
    have : Pw N K (r + 1) 0 1 := ⟨by simpa using hrK⟩
    have : Pw N K M 9000 3000 := ⟨hM.le⟩
    intro x hx
    refine hx.trans ?_
    rw [mul_comm (K ^ 4000)]
    exact Pw.bound N K _ hN hK1 (by decide) (by decide)
  apply hfinal
  simp only [crecover, bind_cost, cisZero_cost]
  split_ifs with hz
  · simp only [pure_cost]; omega
  · 
    have hs1 : opCost (s : ℚ) (v : ℚ) ≤ (4 * N + 5) ^ 2 :=
      opCost_le' (Fits.natLe hsN) (Fits.natLe hvN) le_rfl le_rfl
    have hs2 : opCost ((min s v : ℕ) : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * N + 5) ^ 2 :=
      opCost_le' (Fits.natLe (show min s v ≤ N by omega)) (Fits.natLe (show 1 ≤ N by omega))
        le_rfl le_rfl
    have hscan := cfindSome_range_cost (fun cap => cattemptBoth W d γ cap)
      (n := min s v + 1) (r := r) (C := 2 * M) (by omega)
      ⟨r, le_rfl, by rw [cattemptBoth_val]; exact attemptBoth_isSome hW hr her hec hd⟩ hC
    simp only [bind_cost, cnat_cost, cnat_val, tick_cost, pure_cost]
    omega

end ThresholdCounting.Recover
