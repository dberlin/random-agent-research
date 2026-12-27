module

public import FormulaComposition.SelectorFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {ι : Type} {k m u d n l L : ℕ} {R : Tables k (Bits u)} {e r : ℝ}

abbrev Ticket (ι : Type) (k u d : ℕ) := (Fin k → ι) × Plan k u d

def decode (A : Family ι k u) (w : Ticket ι k u d) : Tables k (Bits u) :=
  fun i => recover (A (w.1 i)) w.2 i

variable [Nonempty ι]

theorem ticket {J : Finset (Fin k)} {A : Family ι k u} (h : Except d R A J) :
    ∃ w : Ticket ι k u d, ∀ i ∉ J, decode A w i = R i := by
  have hi (i : Fin k) : ∃ a : ι, ∃ w : ↥(messages k u (2 * (2 ^ u / d))),
      i ∉ J → paint (readLine (A a) i) w.val = R i := by
    by_cases ht : i ∈ J
    · exact ⟨Classical.arbitrary ι,⟨[],messages_mem _ _ (Nat.zero_le _)⟩,fun hh => (hh ht).elim⟩
    obtain ⟨a,ha⟩ := h i ht
    obtain ⟨w,hw,he⟩ := mem_image.mp ha
    exact ⟨a,⟨w,hw⟩,fun _ => he⟩
  choose a w hw using hi
  exact ⟨(a,w),hw⟩

theorem ticket_key {J : Finset (Fin k)} {A : Family ι k u} (h : Except d R A J) :
    ∃ w : Ticket ι k u d, eraseKey J (decode A w) = eraseKey J R := by
  obtain ⟨w,hw⟩ := ticket h
  refine ⟨w,funext fun i => ?_⟩
  by_cases hi : i ∈ J
  · simp [eraseKey,hi]
  · simp [eraseKey,hi,hw i hi]

def Witness (F : Routing ι k m u) (d n l : ℕ) (J K : Finset (Fin k)) (R : Tables k (Bits u)) :=
  ∃ (A B : Piece m u) (f : Option Rule), Can n A ∧ Can l B ∧
    Except d R (route F A) J ∧ Except d R (route F B) J ∧ Except d R (joined f (route F A) (route F B)) K

variable [Fintype ι]

/-- One encoding per formula piece, and three decoding tickets. In particular
there is no multiplication of the description length by the number of edges. -/
theorem witness_sq (F : Routing ι k m u) (d n l : ℕ) (J K : Finset (Fin k)) :
    ((univ.filter (Witness F d n l J K)).card : ℝ)^2 ≤
      ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ J.card * ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ K.card *
      (alpha m u) ^ (n + 1) * (alpha m u) ^ (l + 1) * (Fintype.card (Ticket ι k u d) : ℝ)^3 *
      Fintype.card (Option Rule) := by
  let U := univ.filter (Witness F d n l J K)
  let S := pieces m u n ×ˢ (univ : Finset (Ticket ι k u d × Ticket ι k u d × (K → Bits u → Bool) × Option Rule))
  let T := pieces m u l ×ˢ (univ : Finset (Ticket ι k u d))
  let out (a : Piece m u × Ticket ι k u d × Ticket ι k u d × (K → Bits u → Bool) × Option Rule)
      (b : Piece m u × Ticket ι k u d) (i : Fin k) : Bits u → Bool :=
    if hi : i ∈ K then a.2.2.2.1 ⟨i, hi⟩ else
      decode (joined a.2.2.2.2 (route F a.1) (route F b.1)) a.2.2.1 i
  have hc := pair_card U S T (eraseKey J) (fun a => eraseKey J (decode (route F a.1) a.2.1))
    (fun b => eraseKey J (decode (route F b.1) b.2)) out _ (by positivity : 0 ≤ ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ J.card)
    (erase_fiber U J) (by
      intro R hR
      obtain ⟨A,B,f,ha,hb,pa,pb,pc⟩ := (mem_filter.mp hR).2
      obtain ⟨wa,ea⟩ := ticket_key pa
      obtain ⟨wb,eb⟩ := ticket_key pb
      obtain ⟨wc,ec⟩ := ticket pc
      refine ⟨(A,wa,wc,(fun i : K => R i),f),mem_product.mpr ⟨ha.mem,mem_univ _⟩,
        (B,wb),mem_product.mpr ⟨hb.mem,mem_univ _⟩,ea,eb,funext fun i => ?_⟩
      by_cases hi : i ∈ K
      · simp [out,hi]
      · simp [out,hi,ec i hi])
  refine hc.trans ?_
  simp only [S,T,card_product,card_univ,Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pieces_card m u n)
    (by positivity)) (by positivity)) (mul_le_mul_of_nonneg_right (pieces_card m u l)
    (by positivity)) (by positivity) (by unfold alpha; positivity)).trans ?_
  have hk : Fintype.card (K → Bits u → Bool) = (2 ^ (2 ^ u : ℕ)) ^ K.card := by simp [Bits]
  rw [hk]; push_cast; exact le_of_eq (by ring)

def extra (ι : Type) [Fintype ι] (k m u d : ℕ) := 2 * log (alpha m u) +
    3 * (log (Fintype.card (Fin k → ι)) +
      (k : ℝ) * ((2 * (2 ^ u / d) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1)) +
    log (Fintype.card (Option Rule))

theorem witness_tail (F : Routing ι k m u) (J K : Finset (Fin k))
    (hsmall : n * price m u + l * price m u < 2 * (k : ℝ) - J.card - K.card - 2 * e) :
    prob (Witness F d n l J K) ≤ exp (-e * info u + extra ι k m u d / 2) := by
  have hq : 0 < (Fintype.card (Option Rule) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := witness_sq F d n l J K
  rw [table_count, table_count, alpha_count, alpha_count] at hh
  have ht : (Fintype.card (Ticket ι k u d) : ℝ) ≤ exp (log (Fintype.card (Fin k → ι)) +
      (k : ℝ) * ((2 * (2 ^ u / d) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1)) := by
    rw [exp_add,exp_log (Nat.cast_pos.mpr Fintype.card_pos),Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (plan_count k u d) (by positivity)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3)
    (show 0 ≤ exp (J.card * info u) * exp (K.card * info u) *
      exp ((n * price m u) * info u + log (alpha m u)) *
      exp ((l * price m u) * info u + log (alpha m u)) by positivity)) hq.le
  have hs := hh.trans hb
  rw [prob_card, show (Fintype.card (Tables k (Bits u)) : ℝ) = exp (k * info u) by
    simpa [Tables, Bits] using table_count k u, div_le_iff₀ (exp_pos _)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  rw [← exp_log hq, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    ← exp_add, ← exp_nat_mul, exp_le_exp]
  unfold extra
  push_cast
  linarith [mul_lt_mul_of_pos_right hsmall (info_pos u)]

theorem sound_tail (F : Routing ι k m u)
    (h : log (buckets k L) + extra ι k m u d / 2 ≤ (e - r) * info u) :
    prob (fun R : Tables k (Bits u) => ¬ Sound F d L (price m u) e R) ≤ exp (-r * info u) := by
  let I := (range (L+1) ×ˢ range (L+1)) ×ˢ (univ : Finset (Finset (Fin k) × Finset (Fin k)))
  let bad (p : (ℕ × ℕ) × Finset (Fin k) × Finset (Fin k)) (R : Tables k (Bits u)) :=
    p.1.1 * price m u + p.1.2 * price m u < 2 * (k : ℝ) - p.2.1.card - p.2.2.card - 2 * e ∧
    Witness F d p.1.1 p.1.2 p.2.1 p.2.2 R
  have hb (p) (_ : p ∈ I) : prob (bad p) ≤ exp (-e * info u + extra ι k m u d / 2) := by
    by_cases hs : p.1.1 * price m u + p.1.2 * price m u <
        2 * (k : ℝ) - p.2.1.card - p.2.2.card - 2 * e
    · exact (prob_mono fun _ h' => h'.2).trans (witness_tail F p.2.1 p.2.2 hs)
    · have he : bad p = fun _ => False := funext fun _ => propext (by simp [bad,hs])
      rw [he]; simp [prob,expUnif,(exp_pos _).le]
  refine le_trans (prob_mono ?_) ((prob_union I bad _ hb).trans ?_)
  · intro R hR
    unfold Sound at hR; push Not at hR
    obtain ⟨n,hn,l,hl,J,K,A,B,f,ha,hb,pa,pb,pc,hs⟩ := hR
    exact ⟨((n,l),J,K),by simp [I]; omega,hs,A,B,f,ha,hb,pa,pb,by cases f <;> exact pc⟩
  · have hi : (I.card : ℝ) = buckets k L := by simp [I,buckets,sq]
    rw [hi,← exp_log (show 0 < buckets k L by unfold buckets; positivity),← exp_add,exp_le_exp]
    linarith

theorem sound_eventually (ι : Type) [Fintype ι] [Nonempty ι] (k m : ℕ) (he : r < e) :
    ∀ᶠ u : ℕ in atTop, ∀ F : Routing ι k m u,
    prob (fun R : Tables k (Bits u) => ¬Sound F (u^2) (cap k u) (price m u) e R) ≤ exp (-r * info u) := by
  have hp : 0 < (e-r)/6 := by linarith
  filter_upwards [log_alpha_small m hp,log_cap_small k hp,transcript_small k hp,
    info_large (log (Fintype.card (Option Rule))) hp,
    info_large (log (Fintype.card (Fin k → ι))) hp] with u ha hb hc hd hi
  intro F; apply sound_tail; unfold extra
  linarith [mul_pos (sub_pos.mpr he) (info_pos u)]

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.sound_eventually
