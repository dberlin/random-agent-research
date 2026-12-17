module
public import RepairBasis
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset

abbrev Table (I : Type) := Row I → ℝ
variable {I : Type} [DecidableEq I] [Fintype I]

def mean (p : Table I) (f : Row I → ℝ) := ∑ r, p r * f r
def mass (p : Table I) := ∑ r, p r
def debt (p : Table I) := ∑ r, max (-p r) 0

def cell (i j : Bit I) (a b : Bool) (r : Row I) : ℝ :=
  if lookup r i = a ∧ lookup r j = b then 1 else 0

def Raw (p q : Table I) (d : ℝ) := ∀ t, |mean q (fun r => e r t) - mean p (fun r => e r t)| ≤ d

def Cells (p q : Table I) (d : ℝ) := ∀ i j, i ≠ j → ∀ a b,
  |mean q (cell i j a b) - mean p (cell i j a b)| ≤ d

/-- Total variation in the event-supremum convention (equal masses). -/
def TV (p q : Table I) (d : ℝ) := ∀ i j : Bit I, i ≠ j → ∀ E : Finset (Bool × Bool),
  let f : Row I → ℝ := fun r => if (lookup r i, lookup r j) ∈ E then 1 else 0
  |mean q f - mean p f| ≤ d

def Improves (mode : Table I → Table I → ℝ → Prop) (c : ℝ) (p q : Table I) :=
  mass q = mass p ∧ debt q < debt p ∧ mode p q (c * (debt p - debt q))

def Exact (p q : Table I) := ∀ t, mean q (fun r => e r t) = mean p (fun r => e r t)

theorem Exact.mass_eq {p q : Table I} (h : Exact p q) : mass q = mass p := by
  simpa [mass,mean,e,x] using h (none,none)

theorem Exact.raw {p q : Table I} (h : Exact p q) {d : ℝ} (hd : 0 ≤ d) : Raw p q d := by
  intro t; rw [h,sub_self,abs_zero]; exact hd

theorem Exact.tv {p q : Table I} (h : Exact p q) {d : ℝ} (hd : 0 ≤ d) : TV p q d := by
  intro i j _ E
  let v (a b : Bool) : ℝ := if (a,b) ∈ E then 1 else 0
  let a := v false false
  let b := v true false - a
  let c := v false true - a
  let l := v true true - a - b - c
  have id (r : Row I) : (if (lookup r i,lookup r j) ∈ E then (1:ℝ) else 0) =
      e r (none,none) * a + e r (some i,none) * b + e r (some j,none) * c + e r (some i,some j) * l := by
    change v _ _ = _
    unfold l c b a
    cases hi : lookup r i <;> cases hj : lookup r j <;> simp [e,x,hi,hj]
  have expand (w : Table I) : mean w (fun r => if (lookup r i, lookup r j) ∈ E then 1 else 0) =
      mean w (fun r => e r (none,none)) * a + mean w (fun r => e r (some i,none)) * b +
      mean w (fun r => e r (some j,none)) * c + mean w (fun r => e r (some i,some j)) * l := by
    simp only [mean,id,mul_add,← mul_assoc,sum_add_distrib, sum_mul]
  dsimp only
  rw [expand,expand,h,h,h,h,sub_self,abs_zero]; exact hd

theorem TV.cells {p q : Table I} {d : ℝ} (h : TV p q d) : Cells p q d := by
  intro i j hij a b
  unfold cell; simpa using h i j hij {(a,b)}

namespace Game
variable (G : Game I) {p q : Table I} {d : ℝ}

def Delta (p q : Table I) (f : Row I → ℝ) := mean q f - mean p f

omit [DecidableEq I] in
theorem delta_add (f g : Row I → ℝ) : Delta p q (fun r => f r + g r) = Delta p q f + Delta p q g := by
  simp only [Delta,mean,mul_add,sum_add_distrib]; ring

omit [DecidableEq I] in
theorem delta_sub (f g : Row I → ℝ) : Delta p q (fun r => f r - g r) = Delta p q f - Delta p q g := by
  simp only [Delta,mean,mul_sub,sum_sub_distrib]; ring

omit [DecidableEq I] in
theorem delta_mul (f : Row I → ℝ) (a : ℝ) : Delta p q (fun r => f r * a) = Delta p q f * a := by
  simp only [Delta,mean,← mul_assoc,sum_mul,sub_mul]

omit [DecidableEq I] in
theorem delta_sum (f : I → Row I → ℝ) : Delta p q (fun r => ∑ i, f i r) = ∑ i, Delta p q (f i) := by
  simp only [Delta,mean,mul_sum,sum_sub_distrib]
  congr 1 <;> apply sum_comm

def pairW (i j : I) := if before i j then G.q i j else 0

def itemTest (i : I) (r : Row I) := e r (some (.inr i),none) -
  e r (some (.inr i),some (.inl false)) - e r (some (.inr i),some (.inl true))

theorem expansion (r : Row I) : G.score r =
    (∑ i, itemTest i r * G.w i) + e r (some (.inl false),some (.inl true)) * G.K +
    ∑ i, ∑ j, e r (some (.inr i),some (.inr j)) * G.pairW i j := by
  let l := 1 - x r (some (.inl false)) - x r (some (.inl true))
  have h1 : (∑ i, itemTest i r * G.w i) = l * G.W r.2.2 := by
    unfold W
    rw [Nat.cast_sum, mul_sum, ← sum_filter_of_ne (s := univ) (p := fun i => i ∈ r.2.2)
      (f := fun i => itemTest i r * G.w i) (by intro i _ hi; by_contra hn; simp [itemTest,e,x,lookup,hn] at hi)]
    simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro i hi; simp [itemTest,e,x,lookup,hi,l]
  have h2 : (∑ i, ∑ j, e r (some (.inr i),some (.inr j)) * G.pairW i j) = (G.Q r.2.2 : ℝ) := by
    have hid (i j : I) : e r (some (.inr i),some (.inr j)) * (G.pairW i j : ℝ) =
        if i ∈ r.2.2 then if j ∈ r.2.2 then (G.pairW i j : ℝ) else 0 else 0 := by
      by_cases hi : i ∈ r.2.2 <;> by_cases hj : j ∈ r.2.2 <;> simp [e,x,lookup,hi,hj]
    simp only [hid,sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter,Q,pairs,Nat.cast_sum]
    rfl
  rw [h1,h2]; unfold score e l; ring

theorem scoreDelta (h : Raw p q d ∨ Cells p q d ∨ TV p q d) (hd : 0 ≤ d) :
    Delta p q G.score ≤ d * G.B := by
  have joint (i j : Bit I) (hn : i ≠ j) : |Delta p q (fun r => e r (some i,some j))| ≤ d := by
    rcases h with h | h
    · exact h _
    have he : (fun r : Row I => e r (some i,some j)) = cell i j true true := by
      funext r; cases hi : lookup r i <;> cases hj : lookup r j <;> simp [cell,e,x,hi,hj]
    rw [he]; exact (h.elim id TV.cells) i j hn _ _
  have it (i : I) : Delta p q (itemTest i) ≤ d * 3 := by
    have hb := (abs_le.mp (joint (.inr i) (.inl true) (by simp))).1
    unfold itemTest
    rw [delta_sub]
    rcases h with h | h
    · rw [delta_sub]
      have ha := (abs_le.mp (joint (.inr i) (.inl false) (by simp))).1
      have hi : Delta p q (fun r => e r (some (.inr i),none)) ≤ d := (abs_le.mp (h _)).2
      linarith
    · have he : (fun r : Row I => e r (some (.inr i),none) - e r (some (.inr i),some (.inl false))) =
          cell (.inr i) (.inl false) true false := by
        funext r
        cases hi : lookup r (.inr i) <;> cases ha : lookup r (.inl false) <;> simp [cell,e,x,hi,ha]
      rw [he]
      have hc : Delta p q (cell (.inr i) (.inl false) true false) ≤ d :=
        (abs_le.mp ((h.elim id TV.cells) _ _ (by simp) _ _)).2
      linarith
  rw [show G.score = _ from funext G.expansion,delta_add,delta_add,delta_sum,delta_mul,delta_sum]
  have hw : (∑ i, Delta p q (fun r => itemTest i r * G.w i)) ≤ d*3*G.W univ := by
    rw [W,Nat.cast_sum,mul_sum]; apply sum_le_sum; intro i _
    rw [delta_mul]; exact mul_le_mul_of_nonneg_right (it i) (Nat.cast_nonneg _)
  have hc := mul_le_mul_of_nonneg_right (abs_le.mp (joint (.inl false) (.inl true) (by simp))).2
    (Nat.cast_nonneg (α := ℝ) G.K)
  have hp : (∑ i, Delta p q (fun r => ∑ j, e r (some (.inr i),some (.inr j)) * G.pairW i j)) ≤
      d * G.Q univ := by
    unfold Q pairs
    rw [Nat.cast_sum,mul_sum]; apply sum_le_sum; intro i _
    rw [delta_sum,Nat.cast_sum,mul_sum]; apply sum_le_sum; intro j _
    rw [delta_mul]
    by_cases hn : i = j
    · subst j; simp [pairW,G.diag]
    exact mul_le_mul_of_nonneg_right (abs_le.mp (joint (.inr i) (.inr j) (by simp [hn]))).2
      (Nat.cast_nonneg (G.pairW i j))
  unfold B; push_cast; linarith only [hw,hc,hp]

theorem upper (hk : G.K ≤ G.W univ) (r : Row I) : G.score r ≤ G.M := by
  rcases r with ⟨a,b,S⟩
  have hw : (G.W S : ℝ) ≤ G.W univ := Nat.cast_le.mpr (sum_le_sum_of_subset (subset_univ _))
  have hq : (G.Q S : ℝ) ≤ G.Q univ := Nat.cast_le.mpr (pairs_mono _ (subset_univ _))
  have ht : (G.K : ℝ) ≤ G.W univ := Nat.cast_le.mpr hk
  cases a <;> cases b <;> simp [score,x,lookup,M] <;>
    linarith [Nat.cast_nonneg (α := ℝ) (G.W S)]

theorem lowerReal (hk : G.K ≤ G.W univ) (h : ∀ r, 0 ≤ G.score r) (q : Table I) :
    -((G.M : ℝ) * debt q) ≤ mean q G.score := by
  unfold debt mean
  rw [mul_sum,← sum_neg_distrib]
  apply sum_le_sum
  intro r _
  rcases le_or_gt (q r) 0 with hn|hp
  · rw [max_eq_left (neg_nonneg.mpr hn)]
    linarith only [mul_le_mul_of_nonpos_left (G.upper hk r) hn]
  · rw [max_eq_right (neg_nonpos.mpr hp.le),mul_zero,neg_zero]
    exact mul_nonneg hp.le (h r)
end Game
end SignedRepair
