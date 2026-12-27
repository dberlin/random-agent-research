module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Finset Filter Real Blocks
open scoped Classical
noncomputable section

variable {k d L u n : ℕ} {R : Tables k (Bits u)} {C A B : Piece k u} {δ p q v e : ℝ}

/-- When a context costs less than `k-2`, a missing row may be chosen
outside *any* prescribed pair. -/
theorem Good.outside (h : Good d L v e R) (hn : n ≤ L) (hc : Can n C)
    (hs : n * v < (k : ℝ) - 2 - e) (i j : Fin k) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ ¬Pins d R C l := by
  by_contra! hh
  have hx : ExceptRows d R C {i,j} := fun l hl => by simp at hl; exact hh l hl.1 hl.2
  have hb : (({i,j} : Finset (Fin k)).card : ℝ) ≤ 2 := by
    exact_mod_cast (by simpa using card_insert_le i {j})
  linarith [h.single hn hc hx]

/-- In the shared-row argument there are at most two exceptional rows.
If the context misses a third one, both children must have the *same*
single exception, and their joint output pins every row. -/
theorem shared_single {f g : Rule} (s : Scale u d δ p q)
    (hab : Fits R δ (bind f C (bind g A B))) (hba : Fits R δ (bind f C (bind g B A)))
    (hc : ∀ i j, ∃ l, l ≠ i ∧ l ≠ j ∧ ¬Pins d R C l)
    (ha : ∃ i, ¬ Pins d R A i) (hb : ∃ i, ¬ Pins d R B i) :
    ∃ i, ExceptRows d R A {i} ∧ ExceptRows d R B {i} ∧ ExceptRows d R (bind g A B) ∅ := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have he : b = a := by
    by_contra hne
    obtain ⟨l,hl,hm,hc⟩ := hc a b
    exact hb (hab.two s hc ha hl.symm hm.symm hne)
  subst b
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨l,hl,hm,hc⟩ := hc a i
    exact hba.two s hc hb hl.symm hm.symm (by simpa using hi)
  · intro i hi
    obtain ⟨l,hl,hm,hc⟩ := hc a i
    exact hab.two s hc ha hl.symm hm.symm (by simpa using hi)
  · intro i _
    obtain ⟨l,_,hm,hc⟩ := hc a i
    exact hab.one s hc hm.symm

structure Barrier (R : Tables k (Bits u)) (δ p q : ℝ) : Prop where
  good : Good (u^2) (cap k u) (price k u) (1/40) R
  sc : Scale u (u^2) δ p q
  one : Resistant R (k-1) p (size (2*k-3-1/8) u)

theorem Barrier.side (s : Barrier R δ p q) (hu : 2 ≤ u) (hk : 4 ≤ k)
    (c : Hole k u) (g : Bool) (a b : Tree k u)
    (h : Near R δ univ (bind force (ctx c) (bind (test g) (sub a) (sub b))))
    (hl : c.leavesCtx + a.leaves + b.leaves ≤ cap k u) (ha : a.leaves * price k u < 2*k-3-1/8) :
    (k : ℝ) - 1/40 ≤ c.leavesCtx * price k u + b.leaves * price k u := by
  obtain ⟨w, hw, he⟩ := child_cut c g a b
  rw [bind_gate, bind_ctx, ← he, ← bind_ctx] at h
  by_contra! hsmall
  obtain ⟨i, hi⟩ := s.good.missing (by omega) (can_ctx w) (by rw [hw, Nat.cast_add, add_mul]; exact hsmall)
  have hn : Near R p (univ.erase i) (sub a) := h.pass (mem_univ i)
    (fun _ hj => ⟨mem_univ _, (mem_erase.mp hj).1⟩) s.sc.first hi force (fun _ => rfl)
  have hh := s.one _ (by simp) _ hn
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  exact (not_lt.mpr (ha.le.trans (size_price_ge (by omega) hu (by linarith))))
    (mul_lt_mul_of_pos_right hh (price_pos k u))

theorem Barrier.strict (s : Barrier R δ p q) (hu : 2 ≤ u) (hk : 4 ≤ k)
    (hv : price k u < 1) (t : Tree k u) (hl : t.leaves ≤ cap k u)
    (h : Near R δ univ (sub t)) : 2 * (k : ℝ) - 5/8 ≤ t.leaves * price k u := by
  by_contra! ht
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have lo := s.good.structure_bound s.sc (price_pos k u) (by linarith) t hl h.all
  obtain ⟨c,g,a,b,rfl,hmin,ha,hb⟩ := split_tree t (2*k-3-1/8) _ (price_pos k u)
    (by linarith) (by linarith)
  rw [Context.leaves_plug, Formula.leaves_gate, ← Nat.add_assoc] at hl ht
  push_cast at ht
  simp only [add_mul] at ht hmin
  rw [← bind_ctx, ← bind_gate] at h
  have hswap := h
  rw [bind_gate, gate_swap, ← bind_gate] at hswap
  have ha' := s.side hu hk c g a b h hl ha
  have hb' := s.side hu hk c g b a hswap (by omega) hb
  have aa := s.good.missing (by omega) (can_sub a) (by linarith)
  have bb := s.good.missing (by omega) (can_sub b) (by linarith)
  have hc : c.leavesCtx * price k u < (k : ℝ) - 1 - 1/40 := by linarith
  obtain ⟨J,hJ,hA,hB,hAB⟩ := shared s.sc h.all hswap.all
    (s.good.missingTwo (by omega) (can_ctx c) hc) aa bb
  have hcost := s.good _ (by omega) _ (by omega) J ∅ _ _ (some (test g)) (can_sub a) (can_sub b) hA hB hAB
  have hj : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  simp only [card_empty, Nat.cast_zero] at hcost
  have hc' := s.good.outside (by omega) (can_ctx c) (by linarith)
  obtain ⟨i,hi,hj',hab⟩ := shared_single s.sc h.all hswap.all hc' aa bb
  have hcost' := s.good _ (by omega) _ (by omega) {i} ∅ _ _ (some (test g)) (can_sub a) (can_sub b) hi hj' hab
  simp only [card_empty, Nat.cast_zero, card_singleton, Nat.cast_one] at hcost'
  linarith

def Guard (R : Tables k (Bits u)) :=
  Barrier R (noise (1/40) u) (grow u (noise (1/40) u)) (grow u (grow u (noise (1/40) u)))

theorem guard_eventually (hk : 4 ≤ k) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) => ¬Guard R) ≤ exp (-(1/100) * info u) := by
  let M := (Fintype.card (Blocks.Group (k-1) k) : ℝ)
  filter_upwards [scale_eventually (by norm_num : (0 : ℝ) ≤ 1/40) (by norm_num),
    good_eventually k (by norm_num : (1 : ℝ)/50 < 1/40),
    resistant_rate (k := k) (by omega : 2 ≤ k-1) (by norm_num : (0 : ℝ) < 1/8) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num),
    noise_dominate (by norm_num : (1/40 : ℝ) < 1/10) 2 4,
    info_large M (by norm_num : (0 : ℝ) < 1/50 - 1/100)] with u sc hg h1 hd hM
  let P (R : Tables k (Bits u)) := ¬ Good (u^2) (cap k u) (price k u) (1/40) R
  let Q (R : Tables k (Bits u)) := ¬ Resistant R (k-1) (noise (1/10) u) (size (2 * (k : ℝ) - 3 - 1/8) u)
  have ha : 2 * ((k-1 : ℕ) : ℝ) - 1 - 1/8 = 2 * (k : ℝ) - 3 - 1/8 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ha] at h1
  have hu : prob (fun R : Tables k (Bits u) => ¬Guard R) ≤ prob P + prob Q := by
    apply Smooth.prob_split
    intro R hr
    by_contra! hn
    simp only [P,Q,not_not] at hn
    exact hr ⟨hn.1, sc, fun I hi t ht => hn.2 I hi t (ht.relax hd)⟩
  refine hu.trans ((add_le_add hg h1).trans ?_)
  have hi : exp (-(1/8/4) * info u) ≤ exp (-(1/50) * info u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (info_pos u).le)
  have hn : 1 + M ≤ exp ((1/50 - 1/100) * info u) := by linarith [add_one_le_exp ((1/50 - 1/100) * info u)]
  have hc := mul_le_mul_of_nonneg_right hn (exp_pos (-(1/50) * info u)).le
  rw [← exp_add, show (1/50 - 1/100) * info u + -(1/50) * info u = -(1/100) * info u by ring] at hc
  change _ + M * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ M by unfold M; positivity)]

theorem theorem8_noisy (hk : 4 ≤ k) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => NoisyEasy R (size (2*k-3/4) u)
      (((2 : ℝ)^u)^(1/40 : ℝ) * ((2 : ℝ)^u)^(k-1))) ≤ (2 : ℝ)^(-(1/100 : ℝ) * 2 ^ u) := by
  filter_upwards [guard_eventually hk, price_small k zero_lt_one, eventually_ge_atTop 2,
    size_convert (by omega : 1 ≤ k) (2 * k - 3/4) (by norm_num : (0 : ℝ) < 1/40)] with u hs hv hu hc
  rw [← failure_pow]
  refine (prob_mono ?_).trans hs
  intro R hr h
  obtain ⟨t,hl,ht⟩ := near_of_count (k := k) (R := R) (L := size (2*k - 3/4) u)
    (by omega) (c := 1) (1/40) (by rw [one_mul]; exact hr)
  rw [one_mul] at ht
  have hn := under_cap hu (hl.trans (size_mono hu (by linarith : 2 * (k : ℝ) - 3/4 ≤ 2*k)))
  have hh := Barrier.strict h hu hk hv t hn ht
  linarith [mul_le_mul_of_nonneg_right hl (price_pos k u).le]

theorem theorem8_ge_four (hk : 4 ≤ k) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => Easy R (size (2 * k - 1 + 1/10^11) u)) ≤
      (2 : ℝ) ^ (-(1/10^12 : ℝ) * 2 ^ u) := by
  filter_upwards [theorem8_noisy hk, eventually_ge_atTop 2] with u h h2
  refine (prob_mono ?_).trans (h.trans ?_)
  · rintro R ⟨f,hf,he⟩
    apply Easy.noisy _ (by positivity)
    exact ⟨f, hf.trans (size_mono h2 (by linarith)), he⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem theorem8_poor (hk : 4 ≤ k) : FixedPoor k (2 - 3/4/k) := by
  apply FixedParity.poor
  obtain ⟨u₀,h⟩ := eventually_atTop.mp (theorem8_noisy hk)
  refine ⟨1/100, by norm_num, u₀, fun u hu => ?_⟩
  have hp : (k : ℝ) ≠ 0 := by positivity
  rw [linearBudget, sub_mul, div_mul_cancel₀ _ hp]
  exact (prob_mono (fun _ h' => Easy.noisy h' (by positivity))).trans (h u hu)

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.theorem8_noisy
#print axioms FormulaComposition.Count.theorem8_ge_four
#print axioms FormulaComposition.Count.theorem8_poor
