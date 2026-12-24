module

public import Probe

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {D : Word I → Finset I}
  {A t b : ℝ} {N j m : ℕ}

/-- A fixed source degree l, allowing j lost and j newly nonfree sites. -/
def hit (L : Set (Word I)) (D : Word I → Finset I) (j l : ℕ) (R : Finset I) (x z : Word I) :=
  bit (pin (R \ D x) z x ∈ shared L D l (l+j) (l-j) x)

lemma return_sum (L : Set (Word I)) (D : Word I → Finset I) (t : ℝ) (j N : ℕ) :
    ∑ l ∈ range (N+1), returns L D l (l+j) (l-j) t =
      toss univ t (fun R => fair fun x => fair fun z => ∑ l ∈ range (N+1), hit L D j l R x z) := by
  unfold returns
  simp_rw [frozen_fair]
  change (∑ l ∈ range (N+1), fair fun x => toss univ t fun R => fair (hit L D j l R x)) = _
  rw [fair_sum _ (fun l x => toss univ t fun R => fair (hit L D j l R x)),toss_fair]
  congr 1; funext x
  rw [sum_toss _ _ _ (fun l R => fair (hit L D j l R x))]
  apply toss_congr; intro R _
  rw [fair_sum _ (fun l => hit L D j l R x)]

lemma Refresh.cover (h : Refresh L D A) (R : Finset I) (x z : Word I) (N j : ℕ) :
    bit (x ∈ L) ≤ bit (x ∈ L ∧ N < (D x).card) + bit (x ∈ L ∧ ¬h.good R x) +
      bit (x ∈ L)*bit (¬Stable D j x (h.apply R x z)) + ∑ l ∈ range (N+1), hit L D j l R x z := by
  have nn (l) (_ : l ∈ range (N+1)) : 0 ≤ hit L D j l R x z := bit_nonneg _
  have pos := sum_nonneg nn
  have a := bit_nonneg (x ∈ L ∧ N < (D x).card)
  have b := bit_nonneg (x ∈ L ∧ ¬h.good R x)
  have c := bit_nonneg (¬Stable D j x (h.apply R x z))
  by_cases hx : x ∈ L
  · rw [bit_true hx,one_mul]
    by_cases big : N < (D x).card
    · rw [bit_true (And.intro hx big)]; linarith
    by_cases g : h.good R x
    · by_cases st : Stable D j x (h.apply R x z)
      · let y := h.apply R x z
        have e : pin (R \ D x) z x = y := by simp [y,apply,h.aligned R x g]
        have live : y ∈ L := (h.closed R x y (h.inside R x z)).2.mpr hx
        have diff := card_sdiff_add_card_inter (D x) (D y)
        have diff' := card_sdiff_add_card_inter (D y) (D x)
        rw [inter_comm] at diff'
        have lo : (D x \ D y).card ≤ j := st.1
        have hi : (D y \ D x).card ≤ j := st.2
        have one : hit L D j (D x).card R x z = 1 := by
          unfold hit; rw [e]
          exact bit_true ⟨hx,rfl,live,by omega,by omega⟩
        have enough := single_le_sum nn (mem_range.mpr (show (D x).card < N+1 by omega))
        rw [one] at enough; linarith
      · rw [bit_true st]; linarith
    · rw [bit_true (And.intro hx g)]; linarith
  · rw [bit_false hx,zero_mul]; linarith

/-- The failure allowance consists of the packing price, one alignment at
entry and two on the probed union, and the probability of missing a drift. -/
def allowance (A t p : ℝ) (m N j : ℕ) :=
  (A*t*p + (1/2:ℝ)^m + (2:ℝ)^m*(1-t/2)^N*p) + A*t*p +
    ((1-t)^j*p + 2*(A*(t+(1-t)*t)*p))

theorem Refresh.return_total (h : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) 1) (m N j : ℕ) :
    density L ≤ allowance A t (density L) m N j +
      ∑ l ∈ range (N+1), returns L D l (l+j) (l-j) t := by
  let high := density {x ∈ L | N < (D x).card}
  let fee := fun R => fair fun x => bit (x ∈ L ∧ ¬h.good R x)
  let driftR := fun R => fair fun x => fair fun z => bit (x ∈ L)*bit (¬Stable D j x (h.apply R x z))
  let pay := fun R => fair fun x => fair fun z => ∑ l ∈ range (N+1), hit L D j l R x z
  have step (R : Finset I) (_ : R ⊆ univ) : density L ≤ high+fee R+driftR R+pay R := by
    unfold high fee driftR pay density
    rw [← fair_add,← fair_add,← fair_add]
    apply fair_mono; intro x
    conv_lhs => rw [← fair_const (I := I) (bit (x ∈ L))]
    rw [← fair_const (I := I)
      (bit (x ∈ {x ∈ L | N < (D x).card}) + bit (x ∈ L ∧ ¬h.good R x)),← fair_add,← fair_add]
    exact fair_mono fun z => h.cover R x z N j
  have avg := toss_mono ⟨ht.1.le,ht.2⟩ step
  rw [toss_const,toss_add,toss_add,toss_add,toss_const] at avg
  rw [return_sum]
  exact avg.trans (add_le_add_left (add_le_add (add_le_add (h.high_degree ht m N) (h.price t ht))
    (h.drift_bound ht j)) _)

/-- A numerical criterion only: no frozen event probability, stationarity,
or choice of the successful degree is assumed. -/
theorem Refresh.reset (h : Refresh L D A) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (cheap : allowance A t (density L) m N j ≤ density L / 2)
    (gap : ∀ l : ℕ, l ≤ N → b^(t/2)*(((l+j).choose (l-j) : ℝ)*density L) <
      (1-t)^(l-(l-j))*(density L/(2*(N+1:ℝ)))) :
    ∃ S : Finset I, S.card ≤ N ∧ ∃ a, b < density (cylinder L S a) := by
  have total := h.return_total ⟨ht.1,ht.2.le⟩ m N j
  have pick : ∃ l ∈ range (N+1), density L/(2*(N+1:ℝ)) ≤ returns L D l (l+j) (l-j) t := by
    by_contra! bad
    have less := sum_lt_sum_of_nonempty (s := range (N+1)) (by simp) bad
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at less
    rw [show (N+1:ℝ)*(density L/(2*(N+1:ℝ))) = density L/2 by field_simp] at less
    linarith
  obtain ⟨l,hl,q⟩ := pick
  have size : l ≤ N := Nat.le_of_lt_succ (mem_range.mp hl)
  have pos := pow_nonneg (sub_nonneg.mpr ht.2.le) (l-(l-j))
  obtain ⟨S,card,a,yes⟩ := dense_restriction ⟨ht.1.le,ht.2⟩ hb (Nat.le_add_right l j)
    ((gap l size).trans_le (mul_le_mul_of_nonneg_left q pos))
  exact ⟨S,by omega,a,yes⟩

end
end GeodesicConsensus
