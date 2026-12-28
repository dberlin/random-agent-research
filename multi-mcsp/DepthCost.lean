module

public import DepthBias
public import UnorderedGraphTest

/-! The small-table test on even strings and the budget-only transfer to odd
strings. The budget decoder can be arbitrary, including constant at width zero. -/

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Classical Finset Multi.ParityEdges Multi.TwistedLadder Multi.LadderConsequences
open Multi.UnorderedGraphTest (fits_mono)

variable {u v w d s : ℕ} {P : Params} {δ : ℝ}

abbrev Answer (u v : ℕ) := Table (Fin (u-1)) × (Fin v → Bool)

def word (hu : 1 ≤ u) (v : ℕ) (a : Answer u v) : Fin (2^u + v) → Bool :=
  let e := Fintype.equivFinOfCardEq (α := (Bool × Finset (Fin (u-1))) ⊕ Fin v)
    (n := 2^u + v) (by rw [Fintype.card_sum, card_row_eq u hu, Fintype.card_fin])
  fun i => Sum.elim (fun z => decide (a.1 z.1 z.2)) a.2 (e.symm i)

theorem word_injective (hu : 1 ≤ u) (v : ℕ) : Function.Injective (word hu v) := by
  let e := Fintype.equivFinOfCardEq (α := (Bool × Finset (Fin (u-1))) ⊕ Fin v)
    (n := 2^u + v) (by rw [Fintype.card_sum, card_row_eq u hu, Fintype.card_fin])
  intro a b h
  apply Prod.ext
  · funext g R
    have t := congrFun h (e (.inl (g,R)))
    apply propext
    simpa only [word, e, Equiv.symm_apply_apply, Sum.elim_inl, decide_eq_decide] using t
  · funext i
    have t := congrFun h (e (.inr i))
    simpa only [word, e, Equiv.symm_apply_apply, Sum.elim_inr] using t

private theorem budget_bits (hu : 1 ≤ u) (out : Cube P.b → Answer u v)
    (bits : ∀ i, Gate (edges P) w d (fun x => word hu v (out x) i = true)) :
    ∀ i, Gate (edges P) w d (fun x => (out x).2 i = true) := by
  let e := Fintype.equivFinOfCardEq (α := (Bool × Finset (Fin (u-1))) ⊕ Fin v)
    (n := 2^u + v) (by rw [Fintype.card_sum, card_row_eq u hu, Fintype.card_fin])
  intro i
  simpa only [word, e, Equiv.symm_apply_apply, Sum.elim_inr] using bits (e (.inr i))

def smallCount (u v s : ℕ) := 2^v * (s+1) * (u+s) * (3 * (u+s)^2)^s

private theorem side_mono {b : ℕ} (c : Bool) {A B : Finset (Cube b)}
    (h : ∀ x, parity x = c → x ∈ A → x ∈ B) : prob c A ≤ prob c B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hc, ha⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hc, h x (mem_filter.mp hc).2 ha⟩

private theorem mem_event_iff {b : ℕ} {α : Type} {out : Cube b → α} {S : Finset α}
    {x : Cube b} : x ∈ event out S ↔ out x ∈ S := by
  simp only [event, mem_filter, mem_univ, true_and]

/-- A single exception event: both complexity and budget are above `s`
outside it. For even inputs only accepting cheap outputs are counted. -/
theorem both_tails (hp : ParityEstimate P.b w (d+1) δ) (hδ : 0 ≤ δ)
    (hu : 1 ≤ u) (cap : 2^u + v ≤ w) (out : Cube P.b → Answer u v)
    (bits : ∀ i, Gate (edges P) w d (fun x => word hu v (out x) i = true))
    (decode : (Fin v → Bool) → ℕ)
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false) (s : ℕ) :
    let bad := univ.filter fun x => Fits {(out x).1} s ∨ decode (out x).2 ≤ s
    prob false bad ≤ (smallCount u v s : ℝ) * δ ∧
      prob true bad ≤ ((smallCount u v s : ℝ) + 2^v) * δ := by
  intro bad
  let S := (univ : Finset (Answer u v)).filter fun a => Fits {a.1} s ∧ Fits {a.1} (decode a.2)
  let B := (univ : Finset (Fin v → Bool)).filter fun y => decode y ≤ s
  let budget := fun x => (out x).2
  have small : S.card ≤ smallCount u v s :=
    small_table_count u v s hu S (fun _ ha => (mem_filter.mp ha).2.1)
  have odd : prob true (event out S) = 0 := by
    have empty : side P.b true ∩ event out S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h, e⟩ := mem_inter.mp hx
      have ht := (mem_filter.mp h).2
      have he : out x ∈ S := mem_event_iff.mp e
      have hf := (correct x).mp (mem_filter.mp he).2.2
      exact Bool.noConfusion (ht.symm.trans hf)
    rw [prob, empty, card_empty, Nat.cast_zero, zero_div]
  have even : prob false bad ≤ (smallCount u v s : ℝ) * δ := by
    have h := (le_abs_self _).trans (event_bias hp out (word hu v) (word_injective hu v) cap bits S)
    rw [odd, sub_zero] at h
    refine le_trans (side_mono false (B := event out S) ?_) (h.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) hδ))
    intro x hx e
    have yes := (correct x).mpr hx
    apply mem_event_iff.mpr
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp e).2.elim id (fits_mono yes), yes⟩
  refine ⟨even, ?_⟩
  have width : v ≤ w := (Nat.le_add_left v (2^u)).trans cap
  have hb := event_bias hp budget id Function.injective_id width
    (budget_bits hu out bits) B
  have cnt : (B.card : ℝ) ≤ 2^v := by
    have h := card_le_univ B
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h
  have ev : prob false (event budget B) ≤ prob false bad := by
    apply side_mono
    intro x _ e
    have he : budget x ∈ B := mem_event_iff.mp e
    exact mem_filter.mpr ⟨mem_univ _, .inr (mem_filter.mp he).2⟩
  refine le_trans (side_mono true (B := event budget B) ?_) ?_
  · intro x hx h
    apply mem_event_iff.mpr
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_filter.mp h).2 with cheap | low
    · by_contra! high
      have hf := (correct x).mp (fits_mono cheap high.le)
      exact Bool.noConfusion (hx.symm.trans hf)
    · exact low
  · linarith only [ev, even, (abs_le.mp hb).1, mul_le_mul_of_nonneg_right cnt hδ]

/-- Count the cheap accepting words and the budget-only test together.
The extra factor two pays for the latter, including at `v = 0`. -/
theorem count_envelope {t : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ u) (ut : u ≤ t)
    (vt : v ≤ t) (hs : s < 2^t) :
    smallCount u v s + 2^v ≤ 2^(4*t*(s+1)) := by
  have hsum : u+s ≤ 2^(t+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := t)
    omega
  have gate : 3*(u+s)^2 ≤ 2^(2+(t+1)*2) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hsum _)
  have base : 2^v ≤ smallCount u v s := by
    unfold smallCount
    exact ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < u+s by omega))).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
  have hs' : s+1 ≤ 2^t := hs
  calc
    _ ≤ 2 * smallCount u v s := by omega
    _ ≤ 2 * (2^t * 2^t * 2^(t+1) * (2^(2+(t+1)*2))^s) := by
      unfold smallCount
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) vt) hs') hsum)
        (Nat.pow_le_pow_left gate _))
    _ = 2^(1+(t+t+(t+1)+(2+(t+1)*2)*s)) := by
      conv_rhs =>
        rw [pow_add 2 1, pow_one, pow_add 2 (t+t+(t+1)), pow_add 2 (t+t) (t+1),
          pow_add 2 t t, pow_mul 2 (2+(t+1)*2) s]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right s ht])

private theorem small_bias {t : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ u) (ut : u ≤ t)
    (vt : v ≤ t) (hs : s < 2^t) :
    ((smallCount u v s : ℝ) + 2^v) * (20 / (2 : ℝ)^(12*t*(s+1))) ≤
      1 / (2 : ℝ)^(4*t*(s+1)) := by
  have h : (smallCount u v s : ℝ) + 2^v ≤ 2^(4*t*(s+1)) := by
    exact_mod_cast count_envelope ht hu ut vt hs
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ)^(4*t*(s+1)) * 2^5 * 2^(4*t*(s+1)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul h (by norm_num) (by norm_num)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem cheap_bias {t : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ u) (ut : u ≤ t)
    (vt : v ≤ t) (hs : s < 2^t) :
    (smallCount u v s : ℝ) * (20 / (2 : ℝ)^(12*t*(s+1))) ≤
      1 / (2 : ℝ)^(4*t*(s+1)) := by
  refine le_trans ?_ (small_bias ht hu ut vt hs)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- The same exception event bounds both table cost and budget on each side.
The threshold is `s+1`; the size band is uniform over the entire output. -/
theorem depth_tails {R t : ℕ} (external : DepthDecay d R) (ht : 2 ≤ t)
    (hu : 1 ≤ u) (ut : u ≤ t) (vt : v ≤ t) (cap : 2^u + v ≤ w) (width : w ≤ 2^t)
    (hs : s < 2^t) (scale : R * t^d * (12*t*(s+1)) ≤ P.b)
    (out : Cube P.b → Answer u v)
    (bits : ∀ i, Gate (edges P) w d (fun x => word hu v (out x) i = true))
    (decode : (Fin v → Bool) → ℕ)
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false) (c : Bool) :
    prob c (univ.filter fun x => Fits {(out x).1} s ∨ decode (out x).2 ≤ s) ≤
      1 / (2 : ℝ)^(4*t*(s+1)) := by
  have hw : 2 ≤ w := by have := Nat.lt_two_pow_self (n := u); omega
  have hp := external.2.2 _ _ _ _ P.b_ge_four hw (by omega : 1 ≤ t) width scale
  have h := both_tails hp (by positivity) hu cap out bits decode correct s
  cases c
  · exact h.1.trans (cheap_bias ht hu ut vt hs)
  · exact h.2.trans (small_bias ht hu ut vt hs)

/-- A per-seed bound on all emitted budgets suffices; there is no per-seed
correctness assumption. The test in the success probability is actual acceptance. -/
theorem depth_randomized {R t : ℕ} (external : DepthDecay d R) (ht : 2 ≤ t)
    (hu : 1 ≤ u) (ut : u ≤ t) (vt : v ≤ t) (cap : 2^u + v ≤ w) (width : w ≤ 2^t)
    (hs : s < 2^t) (scale : R * t^d * (12*t*(s+1)) ≤ P.b)
    {Ω : Type*} (seeds : Finset Ω) (weight : Ω → ℝ)
    (hn : ∀ z ∈ seeds, 0 ≤ weight z) (hwgt : ∑ z ∈ seeds, weight z = 1)
    (out : Ω → Cube P.b → Answer u v)
    (bits : ∀ z ∈ seeds, ∀ i, Gate (edges P) w d (fun x => word hu v (out z x) i = true))
    (decode : (Fin v → Bool) → ℕ)
    (low : ∀ z ∈ seeds, ∀ x, decode (out z x).2 ≤ s) :
    (∑ z ∈ seeds, weight z * switchSuccessProb (univ.filter fun x =>
      Fits {(out z x).1} (decode (out z x).2))) ≤ 1/2 + (1 / (2 : ℝ)^(4*t*(s+1))) / 2 := by
  have hw : 2 ≤ w := by have := Nat.lt_two_pow_self (n := u); omega
  have hp := external.2.2 _ _ _ _ P.b_ge_four hw (by omega : 1 ≤ t) width scale
  let S := (univ : Finset (Answer u v)).filter fun a =>
    decode a.2 ≤ s ∧ Fits {a.1} (decode a.2)
  have card : S.card ≤ smallCount u v s := by
    apply small_table_count u v s hu
    intro a ha
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp ha).2
    exact fits_mono h₂ h₁
  have bound := randomized_advantage hp (by positivity) seeds weight hn hwgt out
    (word hu v) (word_injective hu v) cap bits (fun _ => S) (fun _ _ => card)
  have same (z) (hz : z ∈ seeds) : (univ.filter fun x =>
      Fits {(out z x).1} (decode (out z x).2)) = event (out z) S := by
    ext x
    simp [event, S, low z hz x]
  refine le_trans (sum_congr rfl (fun z hz => congrArg (fun A =>
    weight z * switchSuccessProb A) (same z hz))).le (bound.trans ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (cheap_bias ht hu ut vt hs) (by norm_num))

#check depth_tails
#print axioms depth_tails
#check depth_randomized
#print axioms depth_randomized
#print axioms word_injective
#check both_tails
#print axioms both_tails
end Multi.DepthLadder
