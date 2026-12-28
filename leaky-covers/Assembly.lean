module

public import Relevance
public import History
public import Rates

@[expose] public section

/-! Binary assembly of a bit decision tree. A certificate operation charges the
whole certificate before querying one free bit. No mismatch is needed for the
history invariant, so both answers may immediately start a fresh operation. -/

namespace LeakyCovers
open Finset
open scoped Classical
noncomputable section

variable {I G T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
variable {a : T → Term I G} {w v : T → ℝ} {f : Input I → G} {ρ A D : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Tree.leaves_pos (t : Tree I G) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | query _ _ _ hy hn => exact Nat.add_pos_left hy _

private def lost (a : T → Term I G) (v : T → ℝ) (i : I) (b : Bool) :=
  ∑ t with i ∈ (a t).bits ∧ (a t).value i ≠ b, v t

omit [Fintype I] in
private theorem delete_bounds (a : T → Term I G) {v : T → ℝ} (hv : ∀ t, 0 ≤ v t)
    (i : I) (b : Bool) :
    (∀ t, 0 ≤ delete a v i b t) ∧ (∑ t, delete a v i b t) ≤ ∑ t, v t := by
  constructor
  · intro t; unfold delete; split <;> simp [hv]
  · exact sum_le_sum fun t _ => by unfold delete; split <;> simp [hv]

omit [Fintype I] in
private theorem split_cost (a : T → Term I G) {v : T → ℝ} (hv : ∀ t, 0 ≤ v t)
    (hm : 1 ≤ ∑ t, v t) (i : I) (hd : 0 ≤ D)
    (pass : (∑ b, price D (lost a v i b / ∑ t, v t)) ≤ 1) :
    (∑ t, delete a v i true t)^D + (∑ t, delete a v i false t)^D ≤ (∑ t, v t)^D := by
  let V := ∑ t, v t
  have vp : 0 < V := zero_lt_one.trans_le hm
  have fit (b : Bool) : lost a v i b / V ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sum_nonneg fun t _ => hv t) vp.le, (div_le_one vp).mpr ?_⟩
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => hv t
  have cost (b : Bool) : (∑ t, delete a v i b t) = V * (1 - lost a v i b / V) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ vp.ne', eq_sub_iff_add_eq]
    unfold V lost delete
    rw [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by split <;> simp
  rw [cost, cost]
  apply poweredSplit vp.le hd (fit true) (fit false)
  rwa [Fintype.sum_bool] at pass

omit [Fintype I] in
private theorem double_bounds (a : T → Term I G) {v : T → ℝ} (hv : ∀ t, 0 ≤ v t)
    (hm : 1 ≤ ∑ t, v t) (z : Input I) (s : Finset I) (c : G)
    (cheap : (∑ i ∈ s, lost a v i (z i) / ∑ t, v t) ≤ 1/16) :
    (∀ t, 0 ≤ doubled a v z s c t) ∧ (∑ t, doubled a v z s c t) ≤ 17/16 * ∑ t, v t := by
  constructor
  · intro t
    exact add_nonneg (hv t) (by split <;> simp [hv])
  · unfold doubled
    rw [sum_add_distrib, ← sum_filter]
    apply testGrowth z s _ (fun _ ht => (mem_filter.mp ht).2.2) v hv _ _ cheap
    intro i _
    rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hm).ne']
    exact le_rfl

private theorem binaryTest {r B j m n : ℕ} {V U W : ℝ} (hr : 1 ≤ r) (mass : 1 ≤ V)
    (left : U ∈ Set.Icc (0 : ℝ) (17/16 * V)) (right : W ∈ Set.Icc (0 : ℝ) (17/16 * V))
    (yes : Operations D r B (j+1) U m) (no : Operations D r B (j+1) W n) :
    Operations D r B j V (m+n) := by
  let sums := fun i : Fin 2 => if i = 0 then U else W
  let counts := fun i : Fin 2 => if i = 0 then m else n
  have exits : ∑ i, counts i = m+n := by simp [counts, Fin.sum_univ_succ]
  rw [← exits]
  refine Operations.test sums counts (by omega) mass ?_ ?_
  · intro i; unfold sums; split <;> assumption
  · intro i; unfold sums counts; split <;> assumption

/-- Simultaneous construction and accounting for a fixed set of pinned bits. -/
private def Build (a : T → Term I G) (w : T → ℝ) (f : Input I → G) (A D : ℝ)
    (r : ℕ) (F : Finset I) : Prop :=
  ∀ (y : Input I) (v : T → ℝ) (j : ℕ), History a w f F y v j → (∀ t, 0 ≤ v t) →
    (∑ t, v t) ≤ A * (17/16 : ℝ)^j → j ≤ budgetB A →
    ∃ t : Tree I G, (∀ x, Agrees y x F → t.run x = f x) ∧
      Operations D r (budgetB A) j (∑ t, v t) t.leaves

omit [Fintype I] in
private theorem query {F : Finset I} {y : Input I} {r j k : ℕ} {V : ℝ}
    {i : I} (hi : i ∉ F) (next : Build a w f A D r (insert i F))
    (hist : History a w f F y v k) (hv : ∀ t, 0 ≤ v t)
    (growth : (∑ t, v t) ≤ A * (17/16 : ℝ)^k) (budget : k ≤ budgetB A)
    (combine : ∀ m n,
      Operations D r (budgetB A) k (∑ t, delete a v i true t) m →
      Operations D r (budgetB A) k (∑ t, delete a v i false t) n →
      Operations D r (budgetB A) j V (m+n)) :
    ∃ t : Tree I G, (∀ x, Agrees y x F → t.run x = f x) ∧
      Operations D r (budgetB A) j V t.leaves := by
  have branch (b : Bool) := next (Function.update y i b) _ k (hist.pin hi b)
    (delete_bounds a hv i b).1 ((delete_bounds a hv i b).2.trans growth) budget
  obtain ⟨yes, hy, oy⟩ := branch true
  obtain ⟨no, hn, on⟩ := branch false
  refine ⟨.query i yes no, ?_, combine _ _ oy on⟩
  intro x hx
  have agree : Agrees (Function.update y i (x i)) x (insert i F) := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hmem
    · simp
    · have e : k ≠ i := fun eq => hi (eq ▸ hmem)
      simpa [e] using hx k hmem
  cases e : x i <;> rw [e] at agree
  · simpa [Tree.run, e] using hn x agree
  · simpa [Tree.run, e] using hy x agree

private theorem buildStep (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) (hp : 0 < A)
    (hd : 0 < D) (scale : D * Real.log 2 = 16 * (draws A ρ : ℝ) * Real.log (4*A))
    (r : ℕ) (hr : ∀ x y, f x ≠ f y → 1 ≤ r) (F : Finset I)
    (ih : ∀ F', F ⊂ F' → Build a w f A D r F') : Build a w f A D r F := by
  intro y v j hist hv growth budget
  have mass := hist.mass h hv
  by_cases constant : ∀ x, Agrees y x F → f x = f y
  · exact ⟨.leaf (f y), fun x hx => (constant x hx).symm, .terminal budget mass⟩
  push Not at constant
  obtain ⟨x, hx, diff⟩ := constant
  let p := fun i b => if i ∈ F then (0 : ℝ) else lost a v i b / ∑ t, v t
  by_cases split : ∃ i, (∑ b, price D (p i b)) ≤ 1
  · obtain ⟨i, pass⟩ := split
    have hi : i ∉ F := by
      intro fixed
      norm_num [p, fixed, price, Fintype.sum_bool] at pass
    have power := split_cost a hv mass i hd.le (by simpa only [p, hi, ↓reduceIte] using pass)
    exact query hi (ih _ (ssubset_insert hi)) hist hv growth budget
      fun _ _ => Operations.split power
  push Not at split
  have hn (i : I) (b : Bool) : 0 ≤ p i b := by
    unfold p
    split
    · exact le_rfl
    · exact div_nonneg (sum_nonneg fun t _ => hv t) (zero_le_one.trans mass)
  obtain ⟨z, s, c, disj, cheap, pure⟩ := restrictedTest h hA hp F y p hd scale hn split
  have nonempty : s.Nonempty := by
    by_contra bad
    have empty := not_nonempty_iff_eq_empty.mp bad
    have proj : ∀ u, project u z s = u := fun u => by funext k; simp [project, empty]
    have h₁ := pure x hx
    have h₂ := pure y (fun _ _ => rfl)
    rw [proj] at h₁ h₂
    exact diff (h₁.trans h₂.symm)
  obtain ⟨i, hi⟩ := nonempty
  have free := disjoint_left.mp disj hi
  have small : (∑ k ∈ s, lost a v k (z k) / ∑ t, v t) ≤ 1/16 := by
    apply le_trans _ cheap
    exact le_of_eq (sum_congr rfl fun k hk => by simp [p, disjoint_left.mp disj hk])
  obtain ⟨nn, upper⟩ := double_bounds a hv mass z s c small
  have grow : (∑ t, doubled a v z s c t) ≤ A * (17/16 : ℝ)^(j+1) := by
    apply upper.trans
    apply (mul_le_mul_of_nonneg_left growth (by norm_num : (0:ℝ) ≤ 17/16)).trans_eq
    rw [pow_succ]; ring
  have step := hist.budget h hv hp growth hx diff
  have bounds (b : Bool) : (∑ t, delete a (doubled a v z s c) i b t) ∈
      Set.Icc (0 : ℝ) (17/16 * ∑ t, v t) :=
    ⟨sum_nonneg fun t _ => (delete_bounds a nn i b).1 t,
      (delete_bounds a nn i b).2.trans upper⟩
  exact query free (ih _ (ssubset_insert free)) (hist.test pure) nn grow step
    fun _ _ => binaryTest (hr x y diff) mass (bounds true) (bounds false)

/-- The binary version works for any arity allowance `r+1` that is at least
two when the function is nonconstant. In particular, `r = 1` always works. -/
theorem exactTreeBound (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) (r : ℕ)
    (hr : ∀ x y, f x ≠ f y → 1 ≤ r) :
    ∃ t : Tree I G, (∀ x, t.run x = f x) ∧
      (t.leaves : ℝ) ≤ A ^ exponentD A ρ *
        (((r : ℝ)+1) * (17/16 : ℝ)^exponentD A ρ)^budgetB A := by
  have one := h.one_le hA
  have hp := zero_lt_one.trans_le one
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < exponentD A ρ := by
    have k := zero_lt_one.trans_le (drawRates one h.leakage).1
    have pos := Real.log_pos (show 1 < 4*A by linarith)
    unfold exponentD
    positivity
  have scale : exponentD A ρ * Real.log 2 = 16 * (draws A ρ : ℝ) * Real.log (4*A) :=
    div_mul_cancel₀ _ logpos.ne'
  have build : ∀ S : Finset I, Build a w f A (exponentD A ρ) r Sᶜ := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      apply buildStep h hA hp hd scale r hr
      intro F sub
      have lt : Fᶜ ⊂ S := by simpa using compl_ssubset_compl.mpr sub
      simpa only [compl_compl] using ih Fᶜ lt
  have root : Build a w f A (exponentD A ρ) r ∅ := by simpa using build univ
  let y : Input I := fun _ => false
  obtain ⟨t, run, ops⟩ := root y w 0 (History.start a w f y) h.nonneg
    (by simpa using hA) (Nat.zero_le _)
  refine ⟨t, fun x => run x (by simp [Agrees]), ?_⟩
  have bound := treeBound hd.le ops
  rw [pow_zero, mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg fun t _ => h.nonneg t) hA hd.le) (by positivity))

/-- Both finite-size inequalities of Theorem 1. No bound on the dimension,
number of labels, or number of occurrences is needed. -/
theorem exactTree (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) :
    ∃ t : Tree I G, (∀ x, t.run x = f x) ∧
      (t.leaves : ℝ) ≤ A ^ exponentD A ρ *
        (((relevant f).card + 1 : ℝ) * (17/16 : ℝ)^exponentD A ρ)^budgetB A ∧
      Real.logb 2 t.leaves ≤ 95 * (draws A ρ : ℝ) * (Real.logb 2 (2+A))^2 := by
  obtain ⟨t, run, size⟩ := exactTreeBound h hA (relevant f).card
    fun _ _ diff => card_pos.mpr (relevant_nonempty diff)
  exact ⟨t, run, size, logLeafBound A ρ _ _ (h.one_le hA) h.leakage
    (relevantBound h hA) t.leaves_pos size⟩

/-- Uniform cubic and leakage-sensitive bounds, with division by the reciprocal
logarithm contributing zero at zero leakage. -/
theorem exactTreeRates (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) :
    ∃ t : Tree I G, (∀ x, t.run x = f x) ∧
      Real.logb 2 t.leaves ≤ 4655 * (Real.logb 2 (2+A))^3 ∧
      Real.logb 2 t.leaves ≤ 95 * (Real.logb 2 (2+A))^2 +
        18240 * (Real.logb 2 (2+A))^3 / Real.logb 2 (1/ρ) := by
  obtain ⟨t, run, _, logs⟩ := exactTree h hA
  obtain ⟨_, uniform, sharp⟩ := drawRates (h.one_le hA) h.leakage
  have refineRate {b : ℝ} (ub : (draws A ρ : ℝ) ≤ b) :
      Real.logb 2 t.leaves ≤ 95 * b * (Real.logb 2 (2+A))^2 :=
    logs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub
      (by norm_num : (0:ℝ) ≤ 95)) (sq_nonneg _))
  exact ⟨t, run, (refineRate uniform).trans_eq (by ring), (refineRate sharp).trans_eq (by ring)⟩

theorem pureTree (h : Cover a w f 0) (hA : ∑ t, w t ≤ A) :
    ∃ t : Tree I G, (∀ x, t.run x = f x) ∧
      Real.logb 2 t.leaves ≤ 95 * (Real.logb 2 (2+A))^2 := by
  obtain ⟨t, run, _, logs⟩ := exactTree h hA
  exact ⟨t, run, by simpa [draws] using logs⟩

/-- Theorem 3 for a fixed selector, with an arbitrary summable law of finite
trees. The expected size is that of the entire tree, including unused leaves. -/
theorem expectedTree {Ω : Type*} [Fintype G] (tree : Ω → Tree I G) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (law : HasSum p 1) {s : ℝ}
    (finite : Summable (fun ω => p ω * (tree ω).leaves))
    (budget : (∑' ω, p ω * (tree ω).leaves) ≤ s)
    (selector : ∀ x, 2/3 ≤ ∑' ω, if (tree ω).run x = f x then p ω else 0) :
    ∃ t : Tree I G, (∀ x, t.run x = f x) ∧
      Real.logb 2 t.leaves ≤ 4655 * (Real.logb 2 (2+3/2*s))^3 ∧
      Real.logb 2 t.leaves ≤ 37240 * (Real.logb 2 (2+s))^3 := by
  obtain ⟨w, cover, total⟩ := expectedCover tree p hp law finite budget selector
  obtain ⟨t, run, _, logs⟩ := exactTree cover total
  exact ⟨t, run, expectedRate s _ (cover.one_le total) logs⟩

/-- The canonical-search formulation, including the comparison between
the two size bounds in the displayed inequality of Theorem 3. -/
theorem expectedSearch {Ω : Type*} [Fintype G] (R : Input I → G → Prop)
    (valid : ∀ x, R x (f x)) (tree : Ω → Tree I G) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (law : HasSum p 1) {s : ℝ}
    (finite : Summable (fun ω => p ω * (tree ω).leaves))
    (budget : (∑' ω, p ω * (tree ω).leaves) ≤ s)
    (selector : ∀ x, 2/3 ≤ ∑' ω, if (tree ω).run x = f x then p ω else 0) :
    ∃ t : Tree I G, (∀ x, t.run x = f x ∧ R x (t.run x)) ∧
      Real.logb 2 t.leaves ≤ 4655 * (Real.logb 2 (2+3/2*s))^3 ∧
      4655 * (Real.logb 2 (2+3/2*s))^3 ≤ 37240 * (Real.logb 2 (2+s))^3 := by
  obtain ⟨t, run, first, _⟩ := expectedTree tree p hp law finite budget selector
  refine ⟨t, fun x => ⟨run x, (run x).symm ▸ valid x⟩, first, ?_⟩
  have hs : 0 ≤ s := le_trans (tsum_nonneg fun ω => mul_nonneg (hp ω) (Nat.cast_nonneg _)) budget
  have scale := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity : 0 < 2+3/2*s)
    (show 2+3/2*s ≤ (2+s)^2 by nlinarith)
  rw [Real.logb_pow] at scale
  norm_num at scale
  have low : 0 ≤ Real.logb 2 (2+3/2*s) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low scale 3)
    (by norm_num : (0:ℝ) ≤ 4655)).trans_eq (by ring)

variable {H : Type*}

private def Tree.relabel (g : H → G) : Tree I H → Tree I G
  | .leaf x => .leaf (g x)
  | .query i y n => .query i (y.relabel g) (n.relabel g)

omit [Fintype I] [DecidableEq I] in
private theorem Tree.relabel_spec (g : H → G) (t : Tree I H) :
    (t.relabel g).leaves = t.leaves ∧ ∀ x, (t.relabel g).run x = g (t.run x) := by
  induction t with
  | leaf => exact ⟨rfl, fun _ => rfl⟩
  | query i y n hy hn =>
    exact ⟨by simp [relabel, leaves, hy.1, hn.1],
      fun x => by cases e : x i <;> simp [relabel, run, e, hy.2, hn.2]⟩

/-- Theorem 3 with an arbitrary output type for sampled trees. Outputs not
representing answers may be mapped to any label, without losing a correct run. -/
theorem expectedSearchWithFailures {Ω : Type*} [Fintype G] (R : Input I → G → Prop)
    (valid : ∀ x, R x (f x)) (encode : G ↪ H) (tree : Ω → Tree I H) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (law : HasSum p 1) {s : ℝ}
    (finite : Summable (fun ω => p ω * (tree ω).leaves))
    (budget : (∑' ω, p ω * (tree ω).leaves) ≤ s)
    (selector : ∀ x, 2/3 ≤ ∑' ω, if (tree ω).run x = encode (f x) then p ω else 0) :
    ∃ t : Tree I G, (∀ x, t.run x = f x ∧ R x (t.run x)) ∧
      Real.logb 2 t.leaves ≤ 4655 * (Real.logb 2 (2+3/2*s))^3 ∧
      4655 * (Real.logb 2 (2+3/2*s))^3 ≤ 37240 * (Real.logb 2 (2+s))^3 := by
  let : Nonempty G := ⟨f (fun _ => false)⟩
  let g := Function.invFun encode
  have left : Function.LeftInverse g encode := Function.leftInverse_invFun encode.injective
  refine expectedSearch R valid (fun ω => (tree ω).relabel g) p hp law
    (by simpa only [Tree.relabel_spec g _ |>.1] using finite)
    (by simpa only [Tree.relabel_spec g _ |>.1] using budget) ?_
  intro x
  have summ (P : Ω → Prop) : Summable (fun ω => if P ω then p ω else 0) := by
    apply Summable.of_nonneg_of_le _ _ law.summable
    · intro ω; split <;> simp [hp]
    · intro ω; split <;> simp [hp]
  refine (selector x).trans (Summable.tsum_le_tsum ?_ (summ _) (summ _))
  intro ω
  rw [((tree ω).relabel_spec g).2]
  by_cases e : (tree ω).run x = encode (f x)
  · simp [e, left (f x)]
  · simp only [e, ↓reduceIte]
    split <;> simp [hp]

end
end LeakyCovers
