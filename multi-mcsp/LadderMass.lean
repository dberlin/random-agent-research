module

public import LadderRounding

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Classical Finset Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences Multi.DepthLadder
open Multi.UnorderedGraphTest (fits_mono)

variable {b u v p s t : ℕ}

/-- This is the actual accepting part of the cost sublevel set. No cutoff on
    the budgets, common or otherwise, is part of its definition. -/
def cheapYes (out : Cube b → Answer u v) (decode : (Fin v → Bool) → ℕ) (s : ℕ) :=
  univ.filter fun x => Fits {(out x).1} s ∧ Fits {(out x).1} (decode (out x).2)

def expensive (out : Cube b → Answer u v) (decode : (Fin v → Bool) → ℕ) (s : ℕ) :=
  univ.filter fun x => ¬ Fits {(out x).1} s ∧ s < decode (out x).2

/-- On even inputs the scalar cost and budget are both large precisely off
    the cheap accepting event. This includes equality at the cutoff. -/
theorem mass_split (hb : 0 < b) (out : Cube b → Answer u v) (decode : (Fin v → Bool) → ℕ)
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false) (s : ℕ) :
    prob false (expensive out decode s) + prob false (cheapYes out decode s) = 1 := by
  have h : side b false ∩ expensive out decode s = side b false \ cheapYes out decode s := by
    ext x
    rw [mem_inter, mem_sdiff]
    by_cases hx : x ∈ side b false
    · have yes := (correct x).mpr (mem_filter.mp hx).2
      simp only [expensive, cheapYes, mem_filter, mem_univ, true_and, hx, yes, and_true]
      exact and_iff_left_of_imp fun low => lt_of_not_ge fun le => low (fits_mono yes le)
    · simp only [hx, false_and]
  unfold prob
  rw [h, ← add_div, ← Nat.cast_add, card_sdiff_add_card_inter, side_card hb]
  exact div_self (by positivity)

/-- Count distinct encoded outputs, not switches. Correctness forces the
    entire odd side out of exactly the image that was counted. -/
theorem cheap_mass (hp : 1 ≤ p) (pb : p ≤ b) (hu : 1 ≤ u) (out : Cube b → Answer u v)
    (decode : (Fin v → Bool) → ℕ) (ts : List (QueryTree b p))
    (trees : ∀ x, ts.map (fun q => evalTree q x) = encodeScalarOutput hu v (out x))
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false)
    {K M : ℕ} (hK : 1 ≤ K) (count : smallCount u v s ≤ K) (rows : 2^u + v ≤ M) :
    prob false (cheapYes out decode s) / 2 ≤
      (16*p*Real.logb 2 (2*K*b/p) + 9*p + 8*Real.logb 2 M) / (2*b) := by
  let A := cheapYes out decode s
  let S := A.image fun x => encodeScalarOutput hu v (out x)
  have size : S.card ≤ K := by
    refine (small_encoded_output_count u v s hu S ?_).trans count
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨out x,(mem_filter.mp hx).2.1,rfl⟩
  have same : accepted (ts.map compileTree) S = A := by
    ext x
    simp only [accepted, mem_filter, mem_univ, true_and, output_compileTree, trees]
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp hx
      have he := encodeScalarOutput_injective hu v eq
      exact mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp hy).2⟩
    · exact fun hx => mem_image_of_mem _ hx
  have odd : side b true ∩ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ht,hy⟩ := mem_inter.mp hx
    have he := (correct x).mp (mem_filter.mp hy).2.2
    exact Bool.noConfusion ((mem_filter.mp ht).2.symm.trans he)
  have zero : prob true A = 0 := by rw [prob,odd,card_empty,Nat.cast_zero,zero_div]
  have len : ts.length = 2^u+v := by
    have h := congrArg List.length (trees (fun _ => false))
    rwa [List.length_map, encodeScalarOutput_length] at h
  have pos : 1 ≤ 2^u+v := (Nat.one_le_pow u 2 (by decide)).trans (Nat.le_add_right _ _)
  have bound := adaptive_deterministic_advantage (hp.trans pb) p hp pb K M hK (pos.trans rows)
    ts (List.length_pos_iff.mp (by rw [len]; exact pos)) (len.le.trans rows) S size
  rw [same,switchSuccessProb_eq (hp.trans pb),zero,sub_zero] at bound
  exact le_of_add_le_add_left bound

private lemma log_dyadic {a : ℝ} {j : ℕ} (ha : 0 < a) (h : a ≤ 2^j) : Real.logb 2 a ≤ j := by
  have q := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) ha h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at q

/-- Both cost and budget exceed s on at least half of the even switches in
    this band. There is no parity-decay premise in the adaptive model. -/
theorem positive_band (hp : 1 ≤ p) (pb : p ≤ b) (hu : 1 ≤ u) (out : Cube b → Answer u v)
    (decode : (Fin v → Bool) → ℕ) (ts : List (QueryTree b p))
    (trees : ∀ x, ts.map (fun q => evalTree q x) = encodeScalarOutput hu v (out x))
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false)
    (ht : 2 ≤ t) (ut : u ≤ t) (vt : v ≤ t) (bt : b ≤ 2^t) (st : s < 2^t)
    (scale : 256*p*t*(s+1) ≤ b) : 1/2 ≤ prob false (expensive out decode s) := by
  let k := 4*t*(s+1)
  have count : smallCount u v s ≤ 2^k := (Nat.le_add_right _ _).trans (count_envelope ht hu ut vt st)
  have rows : 2^u + v ≤ 2^(t+1) := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) ut
    have := Nat.lt_two_pow_self (n := t)
    rw [pow_succ]; omega
  have bound := cheap_mass hp pb hu out decode ts trees correct (Nat.one_le_pow k 2 (by decide)) count rows
  have hp' : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (hp.trans pb)
  have arg : (2:ℝ)*↑(2^k : ℕ)*b/p ≤ 2^(1+k+t) := by
    refine (div_le_self (by positivity) hp').trans ?_
    rw [pow_add, pow_add, pow_one, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bt) (by positivity)
  have la := log_dyadic (by positivity) arg
  have lm := log_dyadic (a := (↑(2^(t+1) : ℕ) : ℝ)) (j := t+1) (by positivity) (by simp)
  have hs : (256:ℝ)*p*t*(s+1) ≤ b := by exact_mod_cast scale
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have pt : (p:ℝ) ≤ p*t := le_mul_of_one_le_right (by positivity) (by linarith)
  have tp : (t:ℝ) ≤ p*t := le_mul_of_one_le_left (by positivity) hp'
  have steps : (p:ℝ)*t ≤ p*t*(s+1) := le_mul_of_one_le_right (by positivity) (by simp)
  have low : prob false (cheapYes out decode s) / 2 ≤ 1/4 := by
    refine bound.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    unfold k at la
    push_cast at la lm ⊢
    linarith only [hs, steps, pt, tp, ht', lm, mul_le_mul_of_nonneg_left la (by positivity : 0 ≤ (16:ℝ)*p)]
  linarith only [low, mass_split (hp.trans pb) out decode correct s]

end Multi.LadderRounding
