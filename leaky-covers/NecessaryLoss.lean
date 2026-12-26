module

public import CylinderSelection

@[expose] public section
noncomputable section
namespace LeakyCovers.NecessaryLoss
open Finset Filter Topology CylinderMixing CylinderSelection
open FacetErosion (avg ind)
open scoped Classical

/-! Proposition 9. A leaf contains a cut index and a table on exactly its
exterior. Neither the tree nor the leaf has access to the hidden certificates.
The tree may depend arbitrarily on the menu and on the supplied real bound. -/

inductive Strategy (X Y : Type) where
  | stop (output : Y)
  | ask (x : X) (next : Bool → Strategy X Y)

namespace Strategy
variable {X Y : Type}

def run (F : X → Bool) : Strategy X Y → List (X × Bool) × Y
  | .stop y => ([], y)
  | .ask x next =>
    let tail := run F (next (F x))
    ((x, F x) :: tail.1, tail.2)

def visited (t : List (X × Bool)) : Finset X := (t.map Prod.fst).toFinset

theorem visited_le (t : List (X × Bool)) : (visited t).card ≤ t.length :=
  (List.toFinset_card_le (t.map Prod.fst)).trans_eq (List.length_map ..)

/-- Preserve the entire ordered transcript, including repeated evaluations. -/
theorem replay (T : Strategy X Y) (F G : X → Bool)
    (agree : ∀ x ∈ visited (T.run F).1, G x = F x) : T.run G = T.run F := by
  induction T with
  | stop => rfl
  | ask x next ih =>
    simp only [run, visited, List.map_cons, List.toFinset_cons, forall_mem_insert] at agree
    rw [run, run, agree.1, ih (F x) agree.2]

end Strategy

private lemma mono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private lemma constAvg {X : Type} [Fintype X] [Nonempty X] (c : ℝ) :
    avg (fun _ : X => c) = c := by
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

private lemma swap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg fun y => avg fun x => f x y := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

private lemma reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by rw [avg, avg, e.sum_comp, Fintype.card_congr e]

private lemma prodAvg {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg fun x => avg fun y => f (x,y) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    ← sum_mul, mul_inv_rev, mul_assoc]

section Menu
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

abbrev Output (D : Ω → Finset I) := (j : Ω) × (Column (D j) → Bool)

def error {D : Ω → Finset I} (F : Word I → Bool) (y : Output D) : ℝ := loss F (D y.1) y.2

/-- Theorem 8's hidden-column promise, not a bound on empirical error. -/
def Promised (D : Ω → Finset I) (e : ℝ) (F : Word I → Bool) : Prop :=
  ∃ g : ∀ i, Column (D i) → Option Bool, (∀ i, Valid F (D i) (g i)) ∧
    avg (fun i => missing (D i) (g i)) ≤ e

private def certify (F : Word I → Bool) (D : Finset I) (y : Column D) : Option Bool :=
  if h : ∃ b, ∀ x, outside D x = y → F x = b then some h.choose else none

private lemma promise_of_safe {D : Ω → Finset I} {F : Word I → Bool} {e : ℝ}
    (U : Word I → Ω → Prop)
    (safe : ∀ x i, ¬ U x i → ∀ y, outside (D i) y = outside (D i) x → F y = F x)
    (budget : avg (fun x => avg fun i => ind (U x i)) ≤ e) : Promised D e F := by
  refine ⟨fun i => certify F (D i), ?_, ?_⟩
  · intro i x b hb
    simp only [certify] at hb
    split at hb
    · rename_i h
      exact (h.choose_spec x rfl).trans (Option.some.inj hb)
    · contradiction
  · unfold missing
    rw [swap]
    apply le_trans _ budget
    apply mono; intro x
    apply mono; intro i
    by_cases h : U x i
    · simp only [ind, ite_eq_left h]; split <;> norm_num
    · have hc : ∃ b, ∀ y, outside (D i) y = outside (D i) x → F y = b :=
        ⟨F x, safe x i h⟩
      simp [ind, h, certify, hc]

/-- In contrast, a uniformly chosen cut with a zero completion costs at most `e`
in expectation. This uses no information about the hidden marks. -/
theorem uniform_default {D : Ω → Finset I} {F : Word I → Bool} {e : ℝ}
    (h : Promised D e F) :
    avg (fun i => loss F (D i) (fun y => F (extend (D i)ᶜ y))) ≤ e := by
  obtain ⟨g, valid, budget⟩ := h
  apply le_trans _ budget
  apply mono; intro i
  apply mono; intro x
  cases hg : g i (outside (D i) x) with
  | none => simp only [ind, ite_true]; split <;> norm_num
  | some b =>
    have proj (y : Column (D i)) : outside (D i) (extend (D i)ᶜ y) = y := by
      funext k; simp [outside, readBits, extend, mem_compl.mp k.property]
    have he := valid i (extend (D i)ᶜ (outside (D i) x)) b (by rw [proj, hg])
    simp [ind, he, valid i x b hg]

end Menu

abbrev Index (m : ℕ) := ZMod (2^m)
abbrev Coord (b m q : ℕ) := Fin b ⊕ Fin m ⊕ (Index m × Fin q)
abbrev Point (b m q : ℕ) := Word (Coord b m q)

def menu (b m q : ℕ) (i : Index m) : Finset (Coord b m q) :=
  univ.image fun k => Sum.inr (Sum.inr (i,k))

variable {b m q : ℕ}

theorem dimensions (b m q : ℕ) : Fintype.card (Index m) = 2^m ∧
    Fintype.card (Coord b m q) = b + (m + 2^m*q) ∧
    (∀ i, (menu b m q i).card = q) ∧ Pairwise (Function.onFun Disjoint (menu b m q)) := by
  refine ⟨ZMod.card _, by simp [Coord, Index, ZMod.card], ?_, ?_⟩
  · intro i
    rw [menu, card_image_of_injective _ (by intro k l; simp), card_univ, Fintype.card_fin]
  · intro i j h
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, he⟩ := mem_image.mp hy
    exact h (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))).symm

def active (x : Point b m q) := (fun i => x (.inl i)) = (0 : Word (Fin b))

def decode (m : ℕ) : Word (Fin m) ≃ Index m :=
  Fintype.equivOfCardEq (by simp [Word, Index, ZMod.card])

def selector (x : Point b m q) : Index m := decode m (fun i => x (.inr (.inl i)))

def mass (b : ℕ) : ℝ := 1 / 2^b

def fraction (s : Finset (Index m)) : ℝ := s.card / (2:ℝ)^m

def bound (b : ℕ) (a : ℝ) := mass b * (1 - a + a^2)

/-- Inside the all-zero guard, the selector is exactly uniform. -/
private lemma guarded (f : Index m → ℝ) :
    avg (fun x : Point b m q => if active x then f (selector x) else 0) = mass b * avg f := by
  let e := Equiv.sumArrowEquivProdArrow (Fin b) (Fin m ⊕ (Index m × Fin q)) (ZMod 2)
  let d := Equiv.sumArrowEquivProdArrow (Fin m) (Index m × Fin q) (ZMod 2)
  let w := fun z : Word (Fin m ⊕ (Index m × Fin q)) => f (decode m (d z).1)
  have hw : avg w = avg f := by
    change avg (fun z => (fun p => f (decode m p.1)) (d z)) = _
    rw [reindex d (fun p => f (decode m p.1)), prodAvg]
    simp only [constAvg, reindex]
  let v := fun p : Word (Fin b) × Word (Fin m ⊕ (Index m × Fin q)) =>
    if p.1 = 0 then w p.2 else 0
  have rep (x : Point b m q) : (if active x then f (selector x) else 0) = v (e x) := by
    have h : (e x).1 = 0 ↔ active x := Iff.rfl
    by_cases a : active x <;> simp only [v, h, a, ite_true, ite_false]
    rfl
  simp only [rep]
  rw [reindex e v, prodAvg]
  have step (g : Word (Fin b)) : avg (fun z => v (g,z)) = if g = 0 then avg f else 0 := by
    by_cases hg : g = 0 <;> simp [v, hg, hw, constAvg]
  simp only [step]
  rw [avg, sum_ite_eq', ite_eq_left (mem_univ _)]
  simp [Word, ZMod.card, mass, div_eq_mul_inv, mul_comm]

private lemma branch (s : Finset (Index m)) (e : Index m ≃ Index m) (u v : ℝ) :
    avg (fun i => if e i ∈ s then u else v) = fraction s * u + (1 - fraction s) * v := by
  rw [reindex e (fun i => if i ∈ s then u else v)]
  have part := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ s)
  simp only [filter_mem_eq_inter, univ_inter, card_univ, Index, ZMod.card] at part
  rw [avg, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter,
    univ_inter, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have h : (s.card : ℝ) + ↑(univ.filter (fun i => i ∉ s)).card = 2^m := by exact_mod_cast part
  rw [show ((univ.filter (fun i => i ∉ s)).card : ℝ) = 2^m - s.card by linarith]
  unfold fraction
  field_simp

private lemma heads {x y : Point b m q} {i : Index m}
    (ho : outside (menu b m q i) y = outside (menu b m q i) x) :
    (active y ↔ active x) ∧ selector y = selector x := by
  have hg : (fun k => y (.inl k)) = (fun k => x (.inl k)) :=
    funext fun k => congrFun ho ⟨.inl k, by simp [menu]⟩
  have ht : (fun k => y (.inr (.inl k))) = (fun k => x (.inr (.inl k))) :=
    funext fun k => congrFun ho ⟨.inr (.inl k), by simp [menu]⟩
  simp [active, selector, hg, ht]

/-- For an initial segment `s`, `i - selector x ∈ s` tests cyclic interval membership. -/
def baseline (s : Finset (Index m)) (k : Fin q) (x : Point b m q) : Bool :=
  if active x then decide ((∑ i : Index m, if i - selector x ∈ s then
    x (.inr (.inr (i,k))) else 0) = 0) else false

private lemma constant_outside (s : Finset (Index m)) (k : Fin q) (x : Point b m q)
    (i : Index m) (hi : i - selector x ∉ s) (y : Point b m q)
    (ho : outside (menu b m q i) y = outside (menu b m q i) x) :
    baseline s k y = baseline s k x := by
  obtain ⟨hg, ht⟩ := heads ho
  unfold baseline
  simp only [hg, ht]
  congr 3
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h, hi]
  · have hbit : y (.inr (.inr (j,k))) = x (.inr (.inr (j,k))) :=
      congrFun ho ⟨.inr (.inr (j,k)), by simp [menu, Ne.symm h]⟩
    rw [hbit]

/-- A single certificate budget works for every function agreeing with the
baseline on the inactive region and all slices whose interval contains `j`. -/
private lemma protected_promise (s : Finset (Index m)) (k : Fin q) (j : Index m)
    (F : Point b m q → Bool)
    (keep : ∀ x, (¬ active x ∨ j - selector x ∈ s) → F x = baseline s k x) :
    Promised (menu b m q) (bound b (fraction s)) F := by
  let U := fun (x : Point b m q) i => active x ∧ (j - selector x ∉ s ∨ i - selector x ∈ s)
  apply promise_of_safe U
  · intro x i hx y ho
    obtain ⟨hg, ht⟩ := heads ho
    by_cases ha : active x
    · have hn := not_or.mp (fun h => hx ⟨ha,h⟩)
      have hj := not_not.mp hn.1
      rw [keep x (.inr hj), keep y (.inr (by rw [ht]; exact hj))]
      exact constant_outside s k x i hn.2 y ho
    · have hy := mt hg.mp ha
      rw [keep x (.inl ha), keep y (.inl hy)]
      simp [baseline, ha, hy]
  · let f := fun t => if j - t ∈ s then fraction s else (1:ℝ)
    have point (x : Point b m q) : avg (fun i => ind (U x i)) =
        if active x then f (selector x) else 0 := by
      by_cases ha : active x
      · by_cases hj : j - selector x ∈ s
        · have eq := branch s (Equiv.subRight (selector x)) 1 0
          simp only [mul_one, mul_zero, add_zero] at eq
          simp only [f, ite_eq_left ha, ite_eq_left hj, ← eq]
          congr 1
          funext i
          by_cases hi : i - selector x ∈ s <;> simp [U, ind, ha, hj, Equiv.subRight, hi]
        · simp [U, f, ha, hj, ind, constAvg]
      · simp [U, ha, ind, constAvg]
    simp only [point]
    rw [guarded f]
    have hf : avg f = fraction s * fraction s + (1 - fraction s) * 1 :=
      branch s (Equiv.subLeft j) _ _
    rw [hf, bound]
    exact le_of_eq (by ring)

def flip (j : Index m) (k : Fin q) : Equiv.Perm (Point b m q) :=
  Equiv.addRight (Pi.single (.inr (.inr (j,k))) 1)

private lemma same_column (j : Index m) (k : Fin q) (x : Point b m q) :
    outside (menu b m q j) (flip j k x) = outside (menu b m q j) x := by
  funext i
  have ne : i.val ≠ Sum.inr (Sum.inr (j,k)) := by
    intro h
    exact mem_compl.mp i.property (mem_image.mpr ⟨k, mem_univ _, h.symm⟩)
  change (x + (Pi.single (.inr (.inr (j,k))) 1 : Point b m q)) i.val = x i.val
  rw [Pi.add_apply, Pi.single_eq_of_ne ne, add_zero]

private lemma toggle (s : Finset (Index m)) (j : Index m) (k : Fin q) (x : Point b m q)
    (ha : active x) (hj : j - selector x ∈ s) :
    baseline s k (flip j k x) = !baseline s k x := by
  obtain ⟨hg, ht⟩ := heads (same_column j k x)
  let bit := fun (y : Point b m q) (i : Index m) =>
    if i - selector x ∈ s then y (.inr (.inr (i,k))) else 0
  have add (i) : bit (flip j k x) i = bit x i + (if i = j then 1 else 0) := by
    by_cases e : i = j
    · subst i; simp [bit, hj, flip, Equiv.addRight]
    · simp [bit, flip, Equiv.addRight, e]
  have parity : (∑ i, bit (flip j k x) i) = (∑ i, bit x i) + 1 := by
    simp only [add, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have binary : ∀ z : ZMod 2, decide (z+1 = 0) = !decide (z = 0) := by decide
  simp only [baseline, hg, ht, ite_eq_left ha]
  change decide ((∑ i, bit (flip j k x) i) = 0) = !decide ((∑ i, bit x i) = 0)
  rw [parity, binary]

def adversary (s : Finset (Index m)) (k : Fin q) (y : Output (menu b m q))
    (V : Finset (Point b m q)) (x : Point b m q) : Bool :=
  if (¬ active x ∨ y.1 - selector x ∈ s) ∨ x ∈ V then baseline s k x
  else !y.2 (outside (menu b m q y.1) x)

private lemma pair_avg {X : Type} [Fintype X] (p : Equiv.Perm X) (f g : X → ℝ)
    (h : ∀ x, 2 * f x ≤ g x + g (p x)) : avg f ≤ avg g := by
  have a := mono h
  have ee := reindex p g
  simp only [avg, sum_add_distrib, add_div, ← mul_sum, mul_div_assoc] at a ee ⊢
  linarith

private lemma charged_loss (s : Finset (Index m)) (k : Fin q) (y : Output (menu b m q))
    (V : Finset (Point b m q)) :
    mass b * (1 - fraction s / 2) ≤ error (adversary s k y V) y +
      V.card / (2:ℝ)^Fintype.card (Coord b m q) := by
  obtain ⟨j, f⟩ := y
  let F := adversary s k (b := b) ⟨j, f⟩ V
  let guess := fun x => f (outside (menu b m q j) x)
  let charge := fun x => ind (guess x ≠ F x) + ind (x ∈ V)
  let score := fun t => if j - t ∈ s then (1:ℝ)/2 else 1
  have goalAvg : avg score = 1 - fraction s / 2 := by
    have eq : avg score = fraction s * (1/2) + (1 - fraction s) * 1 :=
      branch s (Equiv.subLeft j) _ _
    rw [eq]; ring
  have cost : avg charge = error F (D := menu b m q) ⟨j, f⟩ +
      V.card / (2:ℝ)^Fintype.card (Coord b m q) := by
    have paid : avg (fun x => ind (x ∈ V)) = V.card / (2:ℝ)^Fintype.card (Coord b m q) := by
      have h (x) : ind (x ∈ V) = if x ∈ V then 1 else 0 := by by_cases hx : x ∈ V <;> simp [ind,hx]
      simp only [avg, h, sum_boole, filter_mem_eq_inter, univ_inter]
      simp [Point, Word, ZMod.card]
    rw [← paid]
    simp only [charge, avg, sum_add_distrib, add_div]
    rfl
  rw [← cost, ← goalAvg, ← guarded (q := q) score]
  apply pair_avg (flip j k)
  intro x
  have nn (P) : 0 ≤ ind P := by unfold ind; split <;> norm_num
  obtain ⟨hg, ht⟩ := heads (same_column j k x)
  by_cases ha : active x
  · rw [ite_eq_left ha]
    by_cases hj : j - selector x ∈ s
    · have h₁ : F x = baseline s k x := by simp [F, adversary, hj]
      have h₂ : F (flip j k x) = !baseline s k x := by
        simp [F, adversary, ht, hj, toggle s j k x ha hj]
      have pair : ind (guess x ≠ F x) + ind (guess (flip j k x) ≠ F (flip j k x)) = 1 := by
        have eg : guess (flip j k x) = guess x := congrArg f (same_column j k x)
        rw [eg, h₁, h₂]
        cases guess x <;> cases baseline s k x <;> norm_num [ind]
      simp only [score, ite_eq_left hj, charge]
      linarith [nn (x ∈ V), nn (flip j k x ∈ V)]
    · have one (z : Point b m q) (hz : active z) (hn : j - selector z ∉ s) : 1 ≤ charge z := by
        by_cases hv : z ∈ V
        · simpa [charge, show ind (z ∈ V) = 1 by simp [ind, hv]] using nn (guess z ≠ F z)
        · have eq : F z = !guess z := by simp [F, guess, adversary, hz, hn, hv]
          simp [charge, eq, ind, hv]
      simp only [score, ite_eq_right hj]
      linarith [one x ha hj, one (flip j k x) (hg.mpr ha) (by rw [ht]; exact hj)]
  · rw [ite_eq_right ha, mul_zero]
    exact add_nonneg (add_nonneg (nn _) (nn _)) (add_nonneg (nn _) (nn _))

/-- Finite lower bound with the actual number of evaluations (not a depth
bound). Both functions meet the very same supplied ambiguity promise. -/
theorem finite_loss (s : Finset (Index m)) (k : Fin q)
    (T : Strategy (Point b m q) (Output (menu b m q))) :
    Promised (menu b m q) (bound b (fraction s)) (baseline s k) ∧
    ∃ F, Promised (menu b m q) (bound b (fraction s)) F ∧
      T.run F = T.run (baseline s k) ∧
      mass b * (1 - fraction s / 2) - (T.run F).1.length / (2:ℝ)^Fintype.card (Coord b m q)
        ≤ error F (T.run F).2 := by
  let t := T.run (baseline s k)
  let V := Strategy.visited t.1
  let F := adversary s k t.2 V
  have replay : T.run F = t := T.replay (baseline s k) F fun x hx =>
    ite_eq_left (Or.inr (show x ∈ V from hx))
  refine ⟨protected_promise s k t.2.1 _ (fun _ _ => rfl), F,
    protected_promise s k t.2.1 F (fun _ h => ite_eq_left (.inl h)), replay, ?_⟩
  rw [replay, sub_le_iff_le_add]
  apply (charged_loss s k t.2 V).trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Strategy.visited_le t.1)

/-- Exact optimization of the limiting ratio. The quadratic remainder is
nonnegative, and vanishes at `2 - √3`. -/
theorem gap_identity (a : ℝ) :
    (1/2 + 1/Real.sqrt 3) * (1 - a + a^2) - (1 - a/2) =
      (1/2 + 1/Real.sqrt 3) * (a - (2 - Real.sqrt 3))^2 := by
  have sqr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have pos : 0 < Real.sqrt 3 := by positivity
  field_simp
  ring_nf
  rw [show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, sqr], sqr]
  ring

/-- Choose a dyadic density before choosing a block length or seeing any
algorithm. A strict gap absorbs the subsequent oracle-query charge. -/
theorem dyadic_gap {c : ℝ} (hc : c < 1/2 + 1/Real.sqrt 3) :
    ∃ m r : ℕ, 0 < r ∧ r < 2^m ∧
      let a := (r:ℝ) / 2^m
      c * (1 - a + a^2) < 1 - a/2 := by
  let x := 2 - Real.sqrt 3
  have sqr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ns := Real.sqrt_nonneg 3
  have hx : 0 < x := by unfold x; nlinarith
  have hx' : x < 1 := by unfold x; nlinarith
  have hgap : c * (1 - x + x^2) < 1 - x/2 := by
    apply (mul_lt_mul_of_pos_right hc (show 0 < 1 - x + x^2 by nlinarith)).trans_eq
    apply sub_eq_zero.mp
    rw [gap_identity]
    simp [x]
  have nh : ∀ᶠ y : ℝ in 𝓝 x, y ∈ Set.Ioo (0:ℝ) 1 ∧ c * (1 - y + y^2) < 1 - y/2 := by
    exact (show ∀ᶠ y in 𝓝 x, y ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhds hx hx').and
      ((isOpen_lt (f := fun y : ℝ => c * (1 - y + y^2)) (g := fun y => 1 - y/2)
        (by fun_prop) (by fun_prop)).mem_nhds hgap)
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp nh
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (show (1:ℝ)/2 < 1 by norm_num)
  rw [div_pow, one_pow] at hm
  let r := ⌊x * 2^m⌋₊
  have den : (0:ℝ) < 2^m := by positivity
  have hr : (r:ℝ) / 2^m ≤ x := (div_le_iff₀ den).mpr (Nat.floor_le (by positivity))
  have he : x < (r:ℝ) / 2^m + 1 / 2^m := by
    rw [← add_div, lt_div_iff₀ den]
    exact Nat.lt_floor_add_one _
  obtain ⟨⟨lo, hi⟩, gap⟩ := near (y := (r:ℝ) / 2^m) (by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith)
  rw [lt_div_iff₀ den, zero_mul] at lo
  rw [div_lt_iff₀ den, one_mul] at hi
  exact ⟨m,r,by exact_mod_cast lo,by exact_mod_cast hi,gap⟩

/-- Nonuniform deterministic algorithms, with the ambiguity bound as input.
The only access to the unknown target is by the binary branches of `Strategy`. -/
abbrev Algorithm := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω],
  (D : Ω → Finset I) → ℝ → Strategy (Word I) (Output D)

/-- The epsilon definition of `o(2^n)` on promised inputs. We even allow the
threshold to depend on the supplied bound, as well as the fixed menu size. -/
def Sublinear (A : Algorithm) : Prop :=
  ∀ M : ℕ, ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω],
    ∀ D : Ω → Finset I, Fintype.card Ω = M → N ≤ Fintype.card I →
    (∃ q : ℕ, 0 < q ∧ ∀ i, (D i).card = q) →
    ∀ F, Promised D e F → ((A D e).run F).1.length / (2:ℝ)^Fintype.card I < ε

/-- Proposition 9. For every smaller constant and every guard length there
are fixed `M = 2^m`, `r`, and `e`. Every sublinear algorithm fails at that
same `e` for all sufficiently large block lengths (not merely once). -/
theorem necessaryLoss {c : ℝ} (hc : c < 1/2 + 1/Real.sqrt 3) (b : ℕ) :
    ∃ m r : ℕ, 0 < r ∧ r < 2^m ∧
      let e := bound b ((r:ℝ) / 2^m)
      0 < e ∧ e ≤ mass b ∧
      ∀ A : Algorithm, Sublinear A → ∀ᶠ q : ℕ in atTop,
        0 < q ∧ ∃ F, Promised (menu b m q) e F ∧
          c * e < error F ((A (menu b m q) e).run F).2 := by
  obtain ⟨m, r, hr, hm, gap⟩ := dyadic_gap hc
  let a := (r:ℝ) / 2^m
  let e := bound b a
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by
    rw [show a = (r:ℝ) / 2^m from rfl, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast hm
  have hb : 0 < mass b := by unfold mass; positivity
  have he : 0 < e := mul_pos hb (show 0 < 1 - a + a^2 by nlinarith)
  have he' : e ≤ mass b := mul_le_of_le_one_right hb.le (by nlinarith)
  have h1 : mass b ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  let δ := mass b * (1 - a/2) - c * e
  have hd : 0 < δ := by
    apply sub_pos.mpr
    change c * (mass b * (1 - a + a^2)) < _
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left gap hb
  let s := (range r).image (fun i : ℕ => (i : Index m))
  have hs : s.card = r := by
    unfold s
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    have eq := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans hm),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans hm)] at eq
  have fa : fraction s = a := by rw [fraction, hs]
  refine ⟨m, r, hr, hm, he, he', ?_⟩
  intro A small
  obtain ⟨N, limit⟩ := small (2^m) e he (he'.trans h1) δ hd
  filter_upwards [eventually_ge_atTop (N+1)] with q hq
  have pos : 0 < q := by omega
  obtain ⟨size, dim, cuts, _⟩ := dimensions b m q
  have large : N ≤ Fintype.card (Coord b m q) := by
    rw [dim]
    have : q ≤ 2^m*q := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  let T := A (menu b m q) e
  obtain ⟨F, valid, _, bad⟩ := (finite_loss s ⟨0,pos⟩ T).2
  rw [fa] at valid bad
  have charge := limit (menu b m q) size large ⟨q, pos, cuts⟩ F valid
  refine ⟨pos, F, valid, lt_of_lt_of_le ?_ bad⟩
  exact lt_sub_comm.mp charge

end LeakyCovers.NecessaryLoss
