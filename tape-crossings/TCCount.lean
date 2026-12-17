import TCOutput
import TapeCrossings

noncomputable section
namespace TapeCrossings
open Finset Real
open scoped Classical
variable {m : ℕ} {δ : ℝ}

def signBit (a b : Bool) : ℝ := if a = b then 1 else -1

def score (l : List (Guess m)) (w : Word m) : ℝ :=
  (l.map fun g => signBit g.2 (w g.1)).sum

theorem score_eq (l : List (Guess m)) (w : Word m) :
    score l w = 2 * (l.countP fun g => g.2 == w g.1 : ℕ) - l.length := by
  induction l with
  | nil => simp [score]
  | cons g l ih =>
    simp only [score,List.map_cons,List.sum_cons,List.length_cons,List.countP_cons] at *
    by_cases h : g.2 = w g.1 <;> simp [signBit,h,beq_iff_eq] at * <;> linarith

private theorem score_le (l : List (Guess m)) (w : Word m) : score l w ≤ l.length := by
  rw [score_eq]
  have h : ((l.countP fun g => g.2 == w g.1 : ℕ):ℝ) ≤ l.length := by
    exact_mod_cast List.countP_le_length
  linarith

theorem side_excess {f : Format m} {l : List (Guess m)} {Q : Type} (e : List (Event Q))
    (w : Word m) (b : Bool) (h : f.Valid (printed e) l)
    (hs : (1/2 + δ) * m ≤ (l.countP fun g => g.2 == w g.1 : ℕ))
    (hc : (crosses e:ℝ) ≤ δ*m) :
    ∃ d : Bool, let a := f.predict (view f.last d e)
                (a.map Prod.fst).Nodup ∧ δ*m/2 ≤ score a w := by
  obtain ⟨lost,hp,hl⟩ := Format.capture e h b
  let a := f.predict (view f.last b e)
  let a' := f.predict (view f.last (!b) e)
  have hlen : l.length = m := by simpa using h.2.length_eq
  have hd := (hp.map Prod.fst).nodup_iff.mp (h.2.nodup_iff.mpr (List.nodup_finRange m))
  rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append] at hd
  have ee : score l w = score a w + score a' w + score lost w := by
    simpa only [score,List.map_append,List.sum_append] using
      (hp.map fun g => signBit g.2 (w g.1)).sum_eq
  rw [score_eq l,hlen] at ee
  have hll : score lost w ≤ δ*m := (score_le lost w).trans
    ((show (lost.length:ℝ) ≤ crosses e by exact_mod_cast hl).trans hc)
  by_cases ha : δ*m/2 ≤ score a w
  · exact ⟨b,hd.1.1,ha⟩
  · exact ⟨!b,hd.1.2.1,show δ*m/2 ≤ score a' w by linarith⟩

private def localScore : Option Bool → Bool → ℝ
  | none, _ => 0
  | some a, b => signBit a b

private theorem score_sum (l : List (Guess m)) (h : (l.map Prod.fst).Nodup) :
    ∃ F : Fin m → Option Bool, (∀ i ∉ l.map Prod.fst, F i = none) ∧
      ∀ w : Word m, score l w = ∑ i, localScore (F i) (w i) := by
  induction l with
  | nil => exact ⟨fun _ => none, fun _ _ => rfl, fun w => by simp [score,localScore]⟩
  | cons g l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    obtain ⟨F,hf,he⟩ := ih h.2
    refine ⟨Function.update F g.1 (some g.2),?_,?_⟩
    · intro i hi
      simp at hi
      rw [Function.update_of_ne hi.1]; apply hf; simpa using hi.2
    intro w
    change signBit g.2 (w g.1) + score l w = _
    rw [he]
    have hsum : (∑ i : Fin m, if i = g.1 then signBit g.2 (w i) else 0) =
        signBit g.2 (w g.1) := by simp
    rw [← hsum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = g.1
    · simp [hi,hf _ h.1,localScore]
    · simp [hi]

private theorem sign_moment (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) :
    exp a + exp (-a) ≤ 2 * exp (2*a^2) := by
  have h₁ := exp_bound_div_one_sub_of_interval ha.le (by linarith)
  have h₂ : exp (-a) ≤ 1 / (1+a) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp a])
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ = 2/(1-a^2) := by
      have h₃ : 0 < 1-a := by linarith
      have h₄ : 0 < 1-a^2 := by nlinarith
      field_simp; ring
    _ ≤ 2 * (2*a^2+1) := by
      rw [div_le_iff₀ (by nlinarith : 0 < 1-a^2)]
      nlinarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-2*a^2 by nlinarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)

private theorem word_moment (l : List (Guess m)) (h : (l.map Prod.fst).Nodup)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∑ w : Word m, exp (a * score l w) ≤ 2^m * exp (m * (2*a^2)) := by
  obtain ⟨F,_,hf⟩ := score_sum l h
  let g (i : Fin m) (b : Bool) := exp (a * localScore (F i) b)
  have hg (i : Fin m) : ∑ b, g i b ≤ 2 * exp (2*a^2) := by
    have hs := sign_moment a ha ha'
    rw [Fintype.sum_bool]
    rcases he : F i with _|(_|_)
    · have hh := add_one_le_exp (2*a^2)
      simp [g,he,localScore]; nlinarith
    · simpa [g,he,localScore,signBit,add_comm] using hs
    · simpa [g,he,localScore,signBit] using hs
  calc
    _ = ∑ w : Word m, ∏ i, g i (w i) := by
      refine sum_congr rfl fun w _ => ?_
      rw [hf,mul_sum,exp_sum]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ ≤ ∏ _i : Fin m, 2 * exp (2*a^2) := by
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => hg i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,mul_pow,exp_nat_mul]

theorem word_inj : Set.InjOn (word m) ↑(range (2^m)) := by
  intro p hp q hq he
  have ep := Nat.mod_eq_of_lt (mem_range.mp hp)
  have eq := Nat.mod_eq_of_lt (mem_range.mp hq)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun he ⟨i,hi⟩
  · rw [← ep,← eq,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]; simp [hi]

def candidates (r : ℕ) (δ : ℝ) (l : List (Guess m)) :=
  (range (2^m)).filter fun p => factor m p ∧ Nat.Coprime p (2^r) ∧
    (l.map Prod.fst).Nodup ∧ δ*m/2 ≤ score l (word m p)

theorem candidates_bound (r : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (l : List (Guess m)) :
    ((candidates r δ l).card:ℝ) ≤ 2^m * exp (-(δ^2/32)*m) := by
  let s := candidates r δ l
  by_cases h : (l.map Prod.fst).Nodup
  · let a := δ/8
    have ha : 0 < a := by unfold a; positivity
    have sub : s ⊆ range (2^m) := filter_subset _ _
    have hm := word_moment l h a ha (by unfold a; linarith)
    have bound : (s.card:ℝ) * exp (a * (δ*m/2)) ≤ 2^m * exp (m*(2*a^2)) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ hm
      apply sum_le_sum_of_injOn (word m) (word_inj.mono sub) (subset_univ _)
      · exact fun p hp => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hp).2.2.2.2 ha.le)
      · exact fun _ _ _ => (exp_pos _).le
    apply le_of_mul_le_mul_right _ (exp_pos (a * (δ*m/2)))
    rw [mul_assoc (2^m : ℝ), ← exp_add, show -(δ^2/32)*m + a*(δ*m/2) = m*(2*a^2) by unfold a; ring]
    exact bound
  · simp [candidates,h]; positivity

variable {Q : Type} [Fintype Q]

/-- Padding with ticks is injective on scripts with exactly m ticks:
count the state symbols first to recover the unpadded length. -/
def padded (Q : Type) [Fintype Q] (m k : ℕ) :=
  univ.filter fun x : Fin (2*m) → Option Q => (List.ofFn x).countP Option.isSome ≤ k

def scripts (Q : Type) [Fintype Q] (m k : ℕ) : Finset (List (Option Q)) :=
  (padded Q m k).image fun x => (List.ofFn x).take (m + (List.ofFn x).countP Option.isSome)

theorem mem_scripts {z : List (Option Q)} {k : ℕ} (hl : z.length = m + z.countP Option.isSome)
    (hc : z.countP Option.isSome ≤ k) (hk : k ≤ m) : z ∈ scripts Q m k := by
  let l := z ++ List.replicate (2*m-z.length) none
  have h : l.length = 2*m := by simp [l]; omega
  obtain ⟨x,hx⟩ : ∃ x : Fin (2*m) → Option Q, List.ofFn x = l := by
    rw [← h]
    exact ⟨l.get,List.ofFn_get _⟩
  have he : (List.ofFn x).countP Option.isSome = z.countP Option.isSome := by
    simp [hx,l,List.countP_replicate]
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,he.trans_le hc⟩,?_⟩
  rw [he,← hl,hx]
  simp [l]

private def tickWeight (a : ℝ) (q : Option Q) := if q.isSome then exp (-a) else 1

omit [Fintype Q] in
private theorem tick_prod (a : ℝ) (l : List (Option Q)) :
    (l.map (tickWeight a)).prod = exp (-a * (l.countP Option.isSome:ℝ)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x <;> simp [tickWeight,ih]
    rw [← exp_add]; congr 1; ring

theorem scripts_bound {k : ℕ} {a : ℝ} (ha : 0 < a) :
    ((scripts Q m k).card:ℝ) ≤ exp (a*k + (2*m)*(Fintype.card Q * exp (-a))) := by
  let w (x : Fin (2*m) → Option Q) := ∏ i, tickWeight a (x i)
  have sumw : ∑ x, w x ≤ exp ((2*m)*(Fintype.card Q * exp (-a))) := by
    let g (_ : Fin (2*m)) (q : Option Q) := tickWeight a q
    calc
      _ = ∏ i, ∑ q, g i q := (Fintype.prod_sum g).symm
      _ = (1 + Fintype.card Q * exp (-a))^(2*m) := by
        simp [g,Fintype.sum_option,tickWeight]
      _ ≤ exp (Fintype.card Q * exp (-a))^(2*m) := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]; exact add_one_le_exp _
      _ = _ := by rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hmass : ((padded Q m k).card:ℝ) * exp (-a*k) ≤ ∑ x, w x := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (padded Q m k))
      (f := w) (fun x _ _ => prod_nonneg fun _ _ => by unfold tickWeight; split <;> positivity))
    apply sum_le_sum
    intro x hx
    have e := tick_prod a (List.ofFn x)
    rw [List.map_ofFn,List.prod_ofFn] at e
    change _ ≤ ∏ i, tickWeight a (x i)
    simp only [Function.comp_def] at e
    rw [e,exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast (mem_filter.mp hx).2) (by linarith)
  have hc : ((scripts Q m k).card:ℝ) ≤ (padded Q m k).card := by
    exact_mod_cast (card_image_le : (scripts Q m k).card ≤ (padded Q m k).card)
  refine hc.trans (le_of_mul_le_mul_right ?_ (exp_pos (-a*k)))
  rw [← exp_add,show a*k + 2*m*(Fintype.card Q * exp (-a)) + -a*k =
    2*m*(Fintype.card Q * exp (-a)) by ring]
  exact hmass.trans sumw

#print axioms side_excess
#print axioms candidates_bound
#print axioms scripts_bound
end TapeCrossings
