module

public import Refresh
public import Mathlib.Data.Finset.Sigma

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {D : Word I → Finset I}
  {A t : ℝ}

lemma fair_add (f g : Word I → ℝ) : fair (fun x => f x + g x) = fair f + fair g := by
  unfold fair; rw [sum_add_distrib,mul_add]

lemma toss_fair (s : Finset I) (p : ℝ) (f : Finset I → Word I → ℝ) :
    toss s p (fun R => fair (f R)) = fair (fun x => toss s p fun R => f R x) := by
  unfold fair; rw [toss_mul, sum_toss _ _ _ (fun x R => f R x)]

/-- All ways to change an aligned corner's nonfree chunk signs are distinct:
the exterior recovers the common box and the variable signs recover the corner. -/
lemma Refresh.packing (h : Refresh L D A) (R : Finset I) :
    fair (fun x => bit (x ∈ L ∧ h.good R x) * (2:ℝ)^(R ∩ D x).card) ≤ 1 := by
  let G := univ.filter fun x => x ∈ L ∧ h.good R x
  let S := G.sigma fun x => (R ∩ D x).powerset
  let enc := fun p : (Σ _ : Word I, Finset I) => fun i => if i ∈ p.2 then !p.1 i else p.1 i
  have inj : Set.InjOn enc ↑S := by
    rintro ⟨x,X⟩ hx ⟨y,Y⟩ hy eq
    obtain ⟨gx,sx⟩ := mem_sigma.mp hx
    obtain ⟨gy,sy⟩ := mem_sigma.mp hy
    have ax := (mem_filter.mp gx).2.2
    have ay := (mem_filter.mp gy).2.2
    have a : X ⊆ R ∩ D x := mem_powerset.mp sx
    have b : Y ⊆ R ∩ D y := mem_powerset.mp sy
    have outside (i : I) (u : i ∉ X) (v : i ∉ Y) : y i = x i := by
      simpa [enc,u,v] using (congrFun eq i).symm
    have off : SameOff R y x := fun i hi => outside i (fun g => hi (mem_inter.mp (a g)).1)
      (fun g => hi (mem_inter.mp (b g)).1)
    have back := h.common R x y ax ay off
    have same := (h.closed _ _ _ back).1
    have e : y = x := by
      funext i
      by_cases hi : i ∈ h.move R x
      · have hyi : i ∈ h.move R y := same.symm ▸ hi
        rw [h.aligned R _ ax] at hi
        rw [h.aligned R _ ay] at hyi
        exact outside i (fun g => (mem_sdiff.mp hi).2 (mem_inter.mp (a g)).2)
          (fun g => (mem_sdiff.mp hyi).2 (mem_inter.mp (b g)).2)
      · exact back i hi
    subst y
    have e : X = Y := by
      ext i
      have hi := congrFun eq i
      by_cases u : i ∈ X <;> by_cases v : i ∈ Y <;> simp [enc,u,v] at hi ⊢
    rw [e]
  have size : S.card ≤ (univ : Finset (Word I)).card := card_le_card_of_injOn enc
    (fun _ _ => mem_univ _) inj
  simp only [S,card_sigma,card_powerset] at size
  have avg := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size : (↑(∑ x ∈ G, (2:ℕ)^(R ∩ D x).card):ℝ) ≤
    (↑(univ : Finset (Word I)).card:ℝ)) (by positivity : 0 ≤ (1/2:ℝ)^(Fintype.card I))
  rw [← fair_const (I := I) 1]
  unfold fair
  push_cast at avg
  simpa [G,sum_filter,bit,ite_mul] using avg

omit [Fintype I] in
lemma reciprocal_moment (s W : Finset I) (t : ℝ) :
    toss s t (fun R => (1/2:ℝ)^(R ∩ W).card) = (1-t/2)^(s ∩ W).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [toss_insert hi,ih]
    by_cases g : i ∈ W
    · have step : toss s t (fun R => (1/2:ℝ)^(insert i R ∩ W).card) =
          (1/2)*toss s t (fun R => (1/2:ℝ)^(R ∩ W).card) := by
        rw [← toss_mul]
        apply toss_congr; intro R hr
        have ne : i ∉ R ∩ W := fun e => hi (hr (mem_inter.mp e).1)
        rw [insert_inter_of_mem g,card_insert_of_notMem ne,pow_succ']
      rw [step,ih,insert_inter_of_mem g,card_insert_of_notMem (by simp [hi]),pow_succ]; ring
    · simp only [insert_inter_of_notMem g,ih]; ring

/-- A high-degree input either fails alignment, has an unusually small sample,
or consumes a large part of the disjoint packing budget. -/
theorem Refresh.high_degree (h : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) 1) (m N : ℕ) :
    density {x ∈ L | N < (D x).card} ≤ A*t*density L + (1/2:ℝ)^m +
      (2:ℝ)^m * (1-t/2)^N * density L := by
  let miss := fun R x => bit (x ∈ L ∧ ¬h.good R x)
  let charge := fun R x => bit (x ∈ L ∧ h.good R x)*(2:ℝ)^(R ∩ D x).card
  let small := fun R x => bit (x ∈ L ∧ N < (D x).card)*(1/2:ℝ)^(R ∩ D x).card
  have hp : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have point (R : Finset I) (x : Word I) : bit (x ∈ L ∧ N < (D x).card) ≤
      miss R x + (1/2:ℝ)^m*charge R x + (2:ℝ)^m*small R x := by
    have nonneg : 0 ≤ (2:ℝ)^m*small R x := mul_nonneg (by positivity) (mul_nonneg (bit_nonneg _) (by positivity))
    by_cases g : x ∈ L ∧ N < (D x).card
    · by_cases a : h.good R x
      · simp only [miss,charge,small,bit_true g,bit_true (And.intro g.1 a),one_mul]
        have z : 0 ≤ miss R x := bit_nonneg _
        by_cases big : m ≤ (R ∩ D x).card
        · have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big
          have q := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (1/2:ℝ)^m)
          rw [← mul_pow,show (1:ℝ)/2*2=1 by norm_num,one_pow] at q
          unfold miss at z; linarith [show 0 ≤ (2:ℝ)^m*(1/2:ℝ)^(R ∩ D x).card by positivity]
        · have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge big)
          have q := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (1/2:ℝ)^(R ∩ D x).card)
          rw [← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow] at q
          unfold miss at z; linarith [show 0 ≤ (1/2:ℝ)^m*2^(R ∩ D x).card by positivity]
      · simp [miss,charge,small,g.1,g.2,a,bit]
    · rw [bit_false g]
      exact add_nonneg (add_nonneg (bit_nonneg _) (mul_nonneg (by positivity)
        (mul_nonneg (bit_nonneg _) (by positivity)))) nonneg
  have localBound (R : Finset I) : density {x ∈ L | N < (D x).card} ≤
      fair (miss R) + (1/2:ℝ)^m + (2:ℝ)^m * fair (small R) := by
    have q := fair_mono (point R)
    rw [fair_add,fair_add,fair_mul,fair_mul] at q
    exact q.trans (add_le_add_left (add_le_add_right (mul_le_of_le_one_right (by positivity) (h.packing R)) _) _)
  have avg := toss_mono (s := univ) hp (fun R _ => localBound R)
  rw [toss_const,toss_add,toss_add,toss_const,toss_mul,toss_fair _ _ small] at avg
  refine avg.trans (add_le_add (add_le_add_left (h.price t ht) _) ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold density
  rw [← fair_mul]
  apply fair_mono; intro x
  unfold small
  rw [toss_mul,reciprocal_moment,univ_inter]
  by_cases g : x ∈ L ∧ N < (D x).card
  · rw [bit_true g,bit_true g.1,one_mul,mul_one]
    exact pow_le_pow_of_le_one (by linarith [ht.2]) (by linarith [ht.1]) g.2.le
  · rw [bit_false g,zero_mul]
    exact mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (bit_nonneg _)

end
end GeodesicConsensus
