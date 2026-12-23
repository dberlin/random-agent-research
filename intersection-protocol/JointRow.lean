import AllSizes

/-!
# One row for all states

The probabilistic input is a finite law on candidate rows with a per-state
second-moment bound. The array is obtained by a deterministic potential
argument. The mask step uses only the two weight means, not a sampled bound
on negative positions. The prefix protocol and public count accuracy are
inputs to the strict-cut reduction.
-/

namespace IntersectionProtocol.JointRow

open Finset AllSizes Window
noncomputable section

section Rows

variable {ρ τ σ : Type*}

/-- A mark tests every state of the same private table. -/
def good (states : Finset σ) (err : τ → ρ → σ → ℝ) (ε : ℝ) (t : τ) (r : ρ) : Prop :=
  ∀ j ∈ states, |err t r j| ≤ ε

open Classical in
/-- Second moments can be summed before testing the worst state. -/
theorem row_failure (R : Finset ρ) (p : ρ → ℝ) (states : Finset σ)
    (err : τ → ρ → σ → ℝ) (t : τ) (ε v : ℝ) (he : 0 < ε)
    (nn : ∀ r ∈ R, 0 ≤ p r) (budget : 256 * states.card * v ≤ ε ^ 2)
    (moment : ∀ j ∈ states, ∑ r ∈ R, p r * err t r j ^ 2 ≤ v) :
    (∑ r ∈ R, if good states err ε t r then 0 else p r) ≤ 1 / 256 := by
  have point (r) (hr : r ∈ R) :
      (if good states err ε t r then 0 else p r) * ε ^ 2 ≤
        ∑ j ∈ states, p r * err t r j ^ 2 := by
    have hn (j) (_ : j ∈ states) := mul_nonneg (nn r hr) (sq_nonneg (err t r j))
    split
    · rw [zero_mul]; exact sum_nonneg hn
    next h =>
      unfold good at h
      push Not at h
      obtain ⟨j, hj, bad⟩ := h
      refine le_trans ?_ (single_le_sum hn hj)
      apply mul_le_mul_of_nonneg_left _ (nn r hr)
      nlinarith [sq_abs (err t r j)]
  have total := sum_le_sum point
  rw [← sum_mul, sum_comm] at total
  have h := total.trans (sum_le_sum moment)
  rw [sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (pow_pos he 2)
  linarith

open Classical in
def failures (ok : τ → ρ → Prop) (row : ℕ → ρ) (n : ℕ) (t : τ) : ℕ :=
  ((range n).filter fun i => ¬ ok t (row i)).card

open Classical in
/-- Take all possible tables of both parties together. Each failed test
multiplies its potential by 256; one more row at most doubles the sum. -/
theorem public_array (R : Finset ρ) (p : ρ → ℝ) (T : Finset τ) (ok : τ → ρ → Prop)
    (pos : ∀ r ∈ R, 0 < p r) (unit : ∑ r ∈ R, p r = 1)
    (rare : ∀ t ∈ T, (∑ r ∈ R, if ok t r then 0 else p r) ≤ 1 / 256)
    (J : ℕ) (many : T.card < 2 ^ J) :
    ∃ row : ℕ → ρ, (∀ i, row i ∈ R) ∧ ∀ t ∈ T, 4 * failures ok row J t < J := by
  have ne : R.Nonempty := by
    by_contra! h
    simp [h] at unit
  let cost (row : ℕ → ρ) (n : ℕ) (t : τ) := (256 : ℝ) ^ failures ok row n t
  have build (n : ℕ) : ∃ row : ℕ → ρ, (∀ i, row i ∈ R) ∧
      ∑ t ∈ T, cost row n t ≤ 2 ^ n * T.card := by
    induction n with
    | zero =>
      obtain ⟨r, hr⟩ := ne
      exact ⟨fun _ => r, fun _ => hr, by simp [cost, failures]⟩
    | succ n ih =>
      obtain ⟨row, mem, cap⟩ := ih
      let extend (r : ρ) := Function.update row n r
      have step (t) (ht : t ∈ T) :
          ∑ r ∈ R, p r * cost (extend r) (n+1) t ≤ 2 * cost row n t := by
        have eq (r) (_ : r ∈ R) : p r * cost (extend r) (n+1) t =
            (p r + 255 * (if ok t r then 0 else p r)) * cost row n t := by
          have old : ((range n).filter fun i => ¬ ok t (extend r i)) =
              ((range n).filter fun i => ¬ ok t (row i)) := by
            apply filter_congr
            intro i hi
            simp [extend, (mem_range.mp hi).ne]
          have fresh : n ∉ ((range n).filter fun i => ¬ ok t (row i)) := by simp
          unfold cost failures
          rw [range_add_one, filter_insert, old, show extend r n = r by simp [extend]]
          by_cases h : ok t r <;> simp [h, fresh, pow_succ]
          ring
        rw [sum_congr rfl eq, ← sum_mul, sum_add_distrib, ← mul_sum, unit]
        exact mul_le_mul_of_nonneg_right (by linarith [rare t ht]) (by unfold cost; positivity)
      have avg := sum_le_sum step
      rw [sum_comm, ← mul_sum] at avg
      have choose : ∃ r ∈ R, ∑ t ∈ T, cost (extend r) (n+1) t ≤ 2 * ∑ t ∈ T, cost row n t := by
        by_contra! h
        have high := sum_lt_sum_of_nonempty ne fun r hr => mul_lt_mul_of_pos_left (h r hr) (pos r hr)
        simp only [← mul_sum] at avg
        rw [← sum_mul, unit, one_mul] at high
        exact high.not_ge avg
      obtain ⟨r, hr, small⟩ := choose
      refine ⟨extend r, fun i => ?_, small.trans ?_⟩
      · by_cases h : i = n <;> simp [extend, h, hr, mem]
      rw [pow_succ]; linarith
  obtain ⟨row, mem, cap⟩ := build J
  refine ⟨row, mem, fun t ht => ?_⟩
  have lower : cost row J t ≤ ∑ u ∈ T, cost row J u :=
    single_le_sum (fun u _ => by unfold cost; positivity) ht
  have small := (lower.trans cap).trans_lt (mul_lt_mul_of_pos_left
    (show (T.card : ℝ) < 2 ^ J by exact_mod_cast many) (by positivity))
  unfold cost at small
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add] at small
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp small
  omega

open Classical in
/-- One index works even when the state is chosen after the index. -/
theorem common_row (states : Finset σ) (err : τ → ρ → σ → ℝ) (ε : ℝ)
    (row : ℕ → ρ) (J : ℕ) (a b : τ)
    (alice : 4 * failures (good states err ε) row J a < J)
    (bob : 4 * failures (good states err ε) row J b < J) :
    ∃ i < J, ∀ j ∈ states, |err a (row i) j| ≤ ε ∧ |err b (row i) j| ≤ ε := by
  let bad (t : τ) := (range J).filter fun i => ¬ good states err ε t (row i)
  have outside : ¬ range J ⊆ bad a ∪ bad b := by
    intro h
    have le := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at le
    change 4 * (bad a).card < J at alice
    change 4 * (bad b).card < J at bob
    omega
  obtain ⟨i, hi, miss⟩ := not_subset.mp outside
  simp [bad, hi] at miss
  exact ⟨i, mem_range.mp hi, fun j hj => ⟨miss.1 j hj, miss.2 j hj⟩⟩

end Rows

section Masks

variable {α ι β : Type*} [DecidableEq α]

/-- Column indices allow repeats. The only unsigned negative bound is on
 the original law. The two private empirical errors may have opposite signs. -/
theorem signed_cap (R : Finset β) (p : β → ℝ) (A B : β → Finset α)
    (S : Finset ι) (col : ι → β) (K : ℝ) (nn : ∀ r ∈ R, 0 ≤ p r)
    (neg : ∑ r ∈ R, p r * (B r \ A r).card ≤ K)
    (alice : |(∑ i ∈ S, ((A (col i)).card : ℝ)) - S.card * (∑ r ∈ R, p r * (A r).card)| ≤ S.card)
    (bob : |(∑ i ∈ S, ((B (col i)).card : ℝ)) - S.card * (∑ r ∈ R, p r * (B r).card)| ≤ S.card) :
    (∑ i ∈ S, (B (col i)).card) ≤ ∑ i ∈ S, ((A (col i)).card + ⌈K⌉₊ + 2) := by
  have point (r) (hr : r ∈ R) : p r * (B r).card ≤
      p r * (A r).card + p r * (B r \ A r).card := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nn r hr)
    have := card_sdiff_add_card_inter (B r) (A r)
    have := card_le_card (inter_subset_right (s₁ := B r) (s₂ := A r))
    exact_mod_cast (show (B r).card ≤ (A r).card + (B r \ A r).card by omega)
  have h := sum_le_sum point
  rw [sum_add_distrib] at h
  have law := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right (neg.trans (Nat.le_ceil K)) _))
    (show (0 : ℝ) ≤ S.card by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [sum_add_distrib, sum_const, smul_eq_mul]
  push_cast
  linarith [(abs_le.mp alice).1, (abs_le.mp bob).2]

/-- Shifting by one beyond the signed cap gives strict separation and a
column at the stated distance in the original alphabet. -/
theorem mask_column (S : Finset ι) (A B : ι → Finset α) (P K : ℝ) (ne : S.Nonempty)
    (pos : ∀ i ∈ S, ((A i \ B i).card : ℝ) ≤ P)
    (cap : (∑ i ∈ S, (B i).card) ≤ ∑ i ∈ S, ((A i).card + ⌈K⌉₊ + 2)) :
    (∑ i ∈ S, (B i).card) < ∑ i ∈ S, ((A i).card + ⌈K⌉₊ + 3) ∧
    ∃ i ∈ S, (Threshold.distance (A i) (B i) : ℝ) ≤ 2 * P + ⌈K⌉₊ + 2 := by
  refine ⟨cap.trans_lt (sum_lt_sum_of_nonempty ne fun i _ => by omega), ?_⟩
  have witness : ∃ i ∈ S, (B i).card ≤ (A i).card + ⌈K⌉₊ + 2 := by
    by_contra! h
    exact (sum_lt_sum_of_nonempty ne h).not_ge cap
  obtain ⟨i, hi, le⟩ := witness
  have a := card_sdiff_add_card_inter (A i) (B i)
  have b := card_sdiff_add_card_inter (B i) (A i)
  rw [inter_comm] at b
  have bound : Threshold.distance (A i) (B i) ≤ 2 * (A i \ B i).card + ⌈K⌉₊ + 2 := by
    rw [Threshold.distance_eq]; omega
  refine ⟨i, hi, (Nat.cast_le.mpr bound).trans ?_⟩
  push_cast
  linarith [pos i hi]

end Masks

/-- In units of G, the rounded difference lies in a window shorter than
16. Bob can therefore recover it from the residue of Alice's ceiling. -/
theorem reset_residue (x y total : ℝ) (lo : -1 ≤ total - x - y) (hi : total - x - y ≤ 8) :
    let z := total - (⌈x⌉ : ℤ) - y;
    -2 < z ∧ z ≤ 8 ∧ total - x - y - 1 < z ∧ z ≤ total - x - y ∧
    ∀ k : ℤ, k % 16 = ⌈x⌉ % 16 → -2 < total - k - y → total - k - y ≤ 8 → k = ⌈x⌉ := by
  intro z
  have l : total - x - y - 1 < z := by unfold z; linarith [Int.ceil_lt_add_one x]
  have u : z ≤ total - x - y := by unfold z; linarith [Int.le_ceil x]
  refine ⟨by linarith, by linarith, l, u, ?_⟩
  intro k residue hk hk'
  unfold z at l u
  have h₁ : k < ⌈x⌉ + 16 := by exact_mod_cast (show (k : ℝ) < (⌈x⌉ : ℤ) + 16 by linarith)
  have h₂ : ⌈x⌉ < k + 16 := by exact_mod_cast (show ((⌈x⌉ : ℤ) : ℝ) < k + 16 by linarith)
  omega

/-- The normalized test resets to four times the current scale, not G+3. -/
theorem reset_bit (B N L M g G z : ℝ) (scale : 1 ≤ G) (hl : 0 < L) (slack : g ≤ L)
    (nn : 0 ≤ B) (cap : B ≤ G) (load : N * L ≤ g + M)
    (roundLo : (N - B) / G - 1 < z) (roundHi : z ≤ (N - B) / G) :
    (2 < z → L < M) ∧ (z ≤ 2 → N < 4 * G) := by
  have hp : 0 < G := by linarith
  constructor
  · intro yes
    have big := (lt_div_iff₀ hp).mp (yes.trans_le roundHi)
    linarith [mul_lt_mul_of_pos_right (show 2 < N by linarith) hl]
  intro no
  have small := (div_lt_iff₀ hp).mp (show (N - B) / G < 3 by linarith)
  linarith

/-- With a real no at the top, bisection needs no upper sentinel or
monotonicity of the answers. Every retained missing bound is reset. -/
theorem reset_suffix (bit : ℕ → Bool) (r lo last : ℕ) (L N : ℕ → ℝ) (M G : ℝ)
    (lt : lo < last) (gap : last - lo ≤ 2 ^ r)
    (left : bit lo = true) (right : bit last = false)
    (sorted : MonotoneOn L (Set.Ioc lo last)) (decr : AntitoneOn N (Set.Ioc lo last))
    (test : ∀ i, lo < i → i ≤ last → (bit i = true → L i < M) ∧ (bit i = false → N i < 4 * G)) :
    let t := (narrow bit r lo last).2
    lo < t ∧ t ≤ last ∧ (∀ i, lo < i → i < t → L i < M) ∧ ∀ i, t ≤ i → i ≤ last → N i < 4 * G := by
  obtain ⟨lower, upper, adj, yes, no⟩ := narrow_adjacent bit r lo last lt gap left right
  let p := narrow bit r lo last
  change lo ≤ p.1 at lower
  change p.2 ≤ last at upper
  change p.2 = p.1 + 1 at adj
  refine ⟨show lo < p.2 by omega, upper, ?_, ?_⟩
  · intro i hi hit
    change i < p.2 at hit
    exact (sorted (show i ∈ Set.Ioc lo last from ⟨hi, by omega⟩)
      (show p.1 ∈ Set.Ioc lo last from ⟨by omega, by omega⟩) (by omega)).trans_lt
      ((test p.1 (by omega) (by omega)).1 yes)
  intro i hi hit
  change p.2 ≤ i at hi
  exact (decr (show p.2 ∈ Set.Ioc lo last from ⟨by omega, upper⟩)
    (show i ∈ Set.Ioc lo last from ⟨by omega, hit⟩) hi).trans_lt ((test p.2 (by omega) upper).2 no)

/-- Both strict inequalities are needed, including at the two extreme cuts. -/
theorem strict_cut (c : ℕ → ℝ) (m j r : ℕ) (a G B : ℝ) (ha : 0 < a) (hg : 0 < G)
    (mono : Monotone c) (length : r ≤ m) (low : c j < 7 * a / 16)
    (high : j = m ∨ 5 * a / 16 < c (j+1)) (err : |G / a * c r - B| ≤ G / 16) :
    (j < r → G / 4 < B) ∧ (r ≤ j → B < G / 2) := by
  have hp := div_pos hg ha
  have eq : G / a * a = G := div_mul_cancel₀ _ ha.ne'
  obtain ⟨el, eu⟩ := abs_le.mp err
  constructor
  · intro h
    have big := (high.resolve_left (by omega)).trans_le (mono h)
    linarith [mul_lt_mul_of_pos_left big hp]
  intro h
  linarith [mul_lt_mul_of_pos_left ((mono h).trans_lt low) hp]

/-- Retention depends only on public prefix lengths and the returned cut. -/
theorem cut_halve (S : Finset ℝ) (r : ℝ → ℕ) (j : ℕ) (B N : ℝ → ℝ) (M G : ℝ)
    (large : 4 ≤ G) (top : ∃ L ∈ S, M ≤ L) (decr : AntitoneOn r S)
    (bounds : ∀ L ∈ S, 0 < L ∧ B L * L ≤ M ∧ N L ≤ 4 * G ∧
      (j < r L → G / 4 < B L) ∧ (r L ≤ j → B L < G / 2)) :
    let T := S.filter fun L => r L ≤ j
    T.Nonempty ∧ (∀ L ∈ S, L ∉ T → L < M) ∧ (∀ L ∈ T, ∀ D ∈ S, L ≤ D → D ∈ T) ∧
      ∀ L ∈ T, B L < G / 2 ∧ N L ≤ 8 * (G / 2) := by
  intro T
  have skip (L) (hl : L ∈ S) (out : L ∉ T) : L < M := by
    obtain ⟨pos, cap, _, high, _⟩ := bounds L hl
    have big := high (lt_of_not_ge fun h => out (mem_filter.mpr ⟨hl, h⟩))
    exact (lt_mul_of_one_lt_left pos (by linarith : 1 < B L)).trans_le cap
  obtain ⟨L, hl, le⟩ := top
  refine ⟨⟨L, by_contra fun h => (skip L hl h).not_ge le⟩, skip, ?_, ?_⟩
  · intro D hd E he le'
    obtain ⟨mem, low⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨he, (decr mem he le').trans low⟩
  intro D hd
  obtain ⟨mem, low⟩ := mem_filter.mp hd
  obtain ⟨_, _, load, _, small⟩ := bounds D mem
  exact ⟨small low, by linarith⟩

/-- At scale two, strict lows exclude the actual positive size. The output
uses only the public high set, even when that set is empty. -/
theorem cut_terminal (S : Finset ℝ) (r : ℝ → ℕ) (j : ℕ) (B : ℝ → ℝ) (M g : ℝ)
    (hg : 0 ≤ g) (hm : 0 ≤ M) (eligible : 0 < M → g ≤ M → M ∈ S ∧ 1 ≤ B M)
    (bounds : ∀ L ∈ S, 0 < L ∧ g ≤ L ∧ B L * L ≤ M ∧
      (j < r L → 1 / 2 < B L) ∧ (r L ≤ j → B L < 1)) :
    let Q := S.filter fun L => j < r L
    let a := if h : Q.Nonempty then Q.max' h / 2 else g
    (a = 0 ∧ g + M = 0) ∨ (0 < a ∧ a ≤ g + M ∧ g + M ≤ 4 * a) := by
  let est (L : ℝ) := if j < r L then B L + 1 / 4 else B L - 1 / 4
  have eq : (S.filter fun L => 3 / 4 ≤ est L) = S.filter fun L => j < r L := by
    apply filter_congr
    intro L hl
    obtain ⟨_, _, _, high, low⟩ := bounds L hl
    unfold est
    split
    · next h => exact iff_of_true (by linarith [high h]) h
    · next h => exact iff_of_false (by linarith [low (not_lt.mp h)]) h
  have result := terminal_bracket S B est M g hg hm eligible (fun L hl => by
    obtain ⟨pos, le, cap, _, _⟩ := bounds L hl
    refine ⟨pos, le, cap, abs_le.mpr ?_⟩
    unfold est
    split <;> constructor <;> linarith)
  unfold endpoint at result
  rw [eq] at result
  exact result

/-- The naming cost and the window each occur once. Set F to b² for full
reports, or to the cost of the assumed prefix protocol. -/
theorem shared_cost (q' q H b e C F : ℝ) (sub : q' ≤ q) (full : q ≤ C * H) :
    (b ^ 2 + e + b * F) + (4 * q' * b ^ 2 + e) ≤ (4 * C * H + 1) * b ^ 2 + 2 * e + b * F := by
  linarith [mul_le_mul_of_nonneg_right (sub.trans full) (sq_nonneg b)]

end
end IntersectionProtocol.JointRow
