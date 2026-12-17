import ListEntropy
import Mathlib.Order.Prod.Lex.Basic

/-! Transfer a first-hit entropy bound to the original label of a path
    segment when a width cutoff changes the answer on a small event. -/
noncomputable section
namespace RestrictionEnvelope
open Finset Real
variable {Ω J ι : Type} [Fintype Ω] [Fintype J]
  [Fintype ι] [DecidableEq ι]

private theorem total_mass (p : Ω → ℝ) (Y : Ω → J) : ∑ j, fibreMass p Y j = ∑ ω, p ω := by
  classical
  unfold fibreMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single_of_mem (Y ω) (mem_univ _)]
  · simp
  · intro j _ h
    simp [Ne.symm h]

omit [Fintype J] in
private theorem entropy_mass (p : Ω → ℝ) (Y : Ω → J) (hs : ∑ ω, p ω = 1) :
    entropy p Y = (∑ ω, p ω * (-log (fibreMass p Y (Y ω)))) / log 2 := by
  classical
  have unit (ω : Ω) : fibreMass p (fun _ => ()) () = 1 := by simp [fibreMass, hs]
  have joint (ω : Ω) : fibreMass p (fun z => ((), Y z)) ((), Y ω) = fibreMass p Y (Y ω) := by
    unfold fibreMass
    apply sum_congr rfl
    intro z _
    by_cases e : Y z = Y ω <;> simp [e]
  unfold entropy conditionalEntropy
  apply congrArg (fun r => r / log 2)
  apply sum_congr rfl
  intro ω _
  rw [unit ω, joint ω, log_one, zero_sub]

variable [LinearOrder J]

/-- Assign half the code weight to the approximate output law and half to
    the uniform image of the actual label map. This pays m only on errors. -/
theorem label_entropy_error (p : Ω → ℝ) (X : Ω → Word ι) (hp : ∀ ω, 0 ≤ p ω)
    (hs : ∑ ω, p ω = 1) (actual approx : Word ι → J) :
    entropy p (actual ∘ X) ≤ entropy p (approx ∘ X) + 1 +
      (∑ ω, if actual (X ω) = approx (X ω) then 0 else p ω) * Fintype.card ι := by
  let n : ℝ := Fintype.card (Word ι)
  let m : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  have size : log n = m * log 2 := by
    have h : Fintype.card (Word ι) = 2^(Fintype.card ι) := by simp [Word]
    unfold n m
    rw [h,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  let u := fun _ : Word ι => n⁻¹
  have us : ∑ x, u x = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  let a := fibreMass p (approx ∘ X)
  let b := fibreMass u actual
  let q := fun j => (a j + b j) / 2
  have un (x) : 0 ≤ u x := inv_nonneg.mpr hn.le
  have ha (j) : 0 ≤ a j := mass_nonneg hp _ j
  have hb (j) : 0 ≤ b j := mass_nonneg un _ j
  have lower (x) : n⁻¹ ≤ b (actual x) := atom_le_mass un actual x
  have total : ∑ j, a j = 1 := (total_mass p _).trans hs
  have qsum : ∑ j, q j ≤ 1 := by
    have bs : ∑ j, b j = 1 := (total_mass u _).trans us
    simp only [q,div_eq_mul_inv,← sum_mul,sum_add_distrib,total,bs]
    norm_num
  have hq (j) : 0 ≤ q j := div_nonneg (add_nonneg (ha j) (hb j)) (by norm_num)
  have qpos (x) : 0 < q (actual x) := by
    unfold q
    linarith [ha (actual x),lower x,inv_pos.mpr hn]
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have point (ω) : p ω * (-log (q (actual (X ω)))) ≤
      p ω * (-log (a (approx (X ω)))) + p ω * log 2 +
      (if actual (X ω) = approx (X ω) then 0 else p ω) * (m * log 2) := by
    let x := X ω
    let j := approx x
    have ap : p ω ≤ a j := atom_le_mass hp (approx ∘ X) ω
    rcases (hp ω).eq_or_lt with e | pos
    · simp [← e]
    have aj := pos.trans_le ap
    by_cases h : actual (X ω) = approx (X ω)
    · rw [ite_eq_left h, h, zero_mul, add_zero]
      have hl := log_le_log (half_pos aj) (show a j / 2 ≤ q j by unfold q; linarith [hb j])
      rw [log_div aj.ne' (by norm_num)] at hl
      exact (by change p ω * (-log (q j)) ≤ p ω * (-log (a j)) + _;
                linarith only [mul_le_mul_of_nonneg_left hl pos.le])
    · rw [ite_eq_right h]
      have hl := log_le_log (half_pos (inv_pos.mpr hn))
        (show n⁻¹ / 2 ≤ q (actual (X ω)) by unfold q; linarith [lower (X ω),ha (actual (X ω))])
      rw [log_div (inv_pos.mpr hn).ne' (by norm_num), log_inv, size] at hl
      have le : a j ≤ 1 := (single_le_sum (fun k _ => ha k) (mem_univ j)).trans_eq total
      have nz := log_le_log aj le
      rw [log_one] at nz
      change _ ≤ p ω * (-log (a j)) + _ + _
      linarith only [mul_le_mul_of_nonneg_left hl pos.le, mul_le_mul_of_nonneg_left nz pos.le]
  refine (entropy_le_code p (actual ∘ X) hp q hq qsum (fun ω => qpos (X ω))).trans ?_
  rw [entropy_mass p _ hs, div_le_iff₀ lp, add_mul, add_mul, div_mul_cancel₀ _ lp.ne', one_mul]
  have h := sum_le_sum (s := univ) (fun ω _ => point ω)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs, one_mul, ← sum_mul] at h
  rw [mul_assoc]
  exact h

/-- Entropy of the actual segment label. Only agreement with a bounded-width
    list off the exceptional inputs is required. -/
theorem path_entropy (name actual : Word ι → J) (S : J → Finset ι) (b : J → Word ι) {w : ℕ}
    (width : ∀ j, (S j).card ≤ w)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j)
    (p : Ω → ℝ) (X : Ω → Word ι) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    entropy p (actual ∘ X) ≤ (Fintype.card ι : ℝ) - entropy p X +
      2*w*(log 3 / log 2) + 1 +
      (∑ ω, if actual (X ω) = name (X ω) then 0 else p ω) * Fintype.card ι :=
  (label_entropy_error p X hp hs actual name).trans
    (add_le_add (add_le_add (first_hit_entropy name S b width hit first p X hp hs) le_rfl) le_rfl)

/-- No global bound on the list width. Only the probability that the
    selected term is wide enters the estimate. -/
theorem selected_width (name : Word ι → J) (S : J → Finset ι) (b : J → Word ι) (w : ℕ)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j)
    (p : Ω → ℝ) (X : Ω → Word ι) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    entropy p (name ∘ X) ≤ (Fintype.card ι : ℝ) - entropy p X +
      2*w*(log 3 / log 2) + 1 +
      (∑ ω, if (S (name (X ω))).card ≤ w then 0 else p ω) * Fintype.card ι := by
  -- Move wide terms behind all short ones, replacing their supports by ∅.
  let S' (j : J) := if (S j).card ≤ w then S j else ∅
  let key (j : J) := toLex ((if (S j).card ≤ w then 0 else 1 : ℕ), j)
  let fits (x : Word ι) (j : J) := ∀ i ∈ S' j, x i = b j i
  have ok (x : Word ι) : fits x (name x) := by
    unfold fits S'
    split
    · exact hit x
    · simp
  have ex (x) : ∃ j, fits x j ∧ ∀ k, fits x k → key j ≤ key k := by
    classical
    obtain ⟨j,hj,hmin⟩ := exists_min_image (univ.filter (fits x)) key
      ⟨name x,mem_filter.mpr ⟨mem_univ _,ok x⟩⟩
    exact ⟨j,(mem_filter.mp hj).2,fun k hk => hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  choose cut spec using ex
  have agree (x) (short : (S (name x)).card ≤ w) : name x = cut x := by
    have h := (spec x).2 _ (ok x)
    have sc : (S (cut x)).card ≤ w := by
      by_contra hn
      simp [key, Prod.Lex.toLex_le_toLex, short, hn] at h
    apply le_antisymm
    · exact first x _ (by simpa [fits, S', sc] using (spec x).1)
    · simpa [key, Prod.Lex.toLex_le_toLex, sc, short] using h
  have width (j) : (S' j).card ≤ w := by
    unfold S'
    split
    · assumption
    · simp
  let ord : LinearOrder J := LinearOrder.lift' key (by
    intro i j h
    exact congrArg (fun z => (ofLex z).2) h)
  have h := path_entropy cut name S' b width
    (fun x => (spec x).1) (fun x => (spec x).2) p X hp hs
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_le_sum ?_) (by positivity)))
  intro ω _
  split
  · split <;> first | exact le_rfl | exact hp ω
  · rename_i ne
    rw [ite_eq_right (mt (agree (X ω)) ne)]

#print axioms selected_width
#print axioms label_entropy_error
#print axioms path_entropy
end RestrictionEnvelope
