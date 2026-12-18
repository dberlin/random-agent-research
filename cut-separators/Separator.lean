module
public import Plane
public import Mathlib.Data.Fintype.Card

@[expose] public section

noncomputable section
namespace CutSeparators

variable {V : Type}

/-- A binary graphical model. A directed cut term is a pair table supported
    at `(true, false)`. Neither sign nor monotonicity is required here. -/
structure Model (V : Type) where
  unary : V → Bool → Aff
  pair : V → V → Bool → Bool → Aff

def Model.Supported (M : Model V) (adj : V → V → Prop) : Prop :=
  ∀ i j, ¬ adj i j → ∀ a b, M.pair i j a b = 0

variable [DecidableEq V]

/-- Along a branch, deleting a vertex costs one level. Splitting into
    anticomplete subproblems costs none. Delete a whole separator by
    repeating `pin` once for each of its vertices. -/
inductive Separator (adj : V → V → Prop) : Finset V → ℕ → Prop where
  | empty : Separator adj ∅ 0
  | pin {S : Finset V} {v : V} {d : ℕ} (hv : v ∉ S)
      (child : Separator adj S d) : Separator adj (insert v S) (d + 1)
  | split {A B : Finset V} {d e : ℕ} (disj : Disjoint A B)
      (apart : ∀ i ∈ A, ∀ j ∈ B, ¬ adj i j ∧ ¬ adj j i)
      (left : Separator adj A d) (right : Separator adj B e) :
      Separator adj (A ∪ B) (max d e)

variable {adj : V → V → Prop}

/-- A whole separator contributes exactly its cardinality to the budget,
    regardless of the number of subproblems it separates. -/
theorem Separator.pin_set {R : Finset V} {d : ℕ} (h : Separator adj R d)
    (S : Finset V) (disj : Disjoint S R) : Separator adj (S ∪ R) (d + S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert v S hv ih =>
    rw [Finset.disjoint_insert_left] at disj
    rw [Finset.insert_union, Finset.card_insert_of_notMem hv, ← Nat.add_assoc]
    exact .pin (by simp [hv, disj.1]) (ih disj.2)

variable [Fintype V]

def Model.cost (M : Model V) (x : V → Bool) (p : Point) : ℝ :=
  (∑ i, (M.unary i (x i)).eval p) + ∑ i, ∑ j, (M.pair i j (x i) (x j)).eval p

def Model.Wins (M : Model V) (x : V → Bool) (p : Point) : Prop :=
  ∀ y, y ≠ x → M.cost x p < M.cost y p

private theorem sum_forms {J : Type} (S : Finset J) (f : J → Point → ℝ)
    (h : ∀ i, ∃ a : Aff, ∀ p, a.eval p = f i p) :
    ∃ a : Aff, ∀ p, a.eval p = ∑ i ∈ S, f i p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun p => by simp [Aff.eval_zero]⟩
  | @insert i S hi ih =>
    obtain ⟨a, ha⟩ := h i
    obtain ⟨b, hb⟩ := ih
    exact ⟨a + b, fun p => by rw [Aff.eval_add, ha, hb, Finset.sum_insert hi]⟩

omit [DecidableEq V] in
private theorem Model.cost_form (M : Model V) (x : V → Bool) :
    ∃ a : Aff, ∀ p, a.eval p = M.cost x p := by
  obtain ⟨u, hu⟩ := sum_forms Finset.univ (fun i => (M.unary i (x i)).eval)
    (fun i => ⟨_, fun _ => rfl⟩)
  obtain ⟨v, hv⟩ := sum_forms Finset.univ
    (fun i p => ∑ j, (M.pair i j (x i) (x j)).eval p)
    (fun i => sum_forms Finset.univ (fun j => (M.pair i j (x i) (x j)).eval)
      (fun j => ⟨_, fun _ => rfl⟩))
  exact ⟨u + v, fun p => by rw [Aff.eval_add, hu, hv, Model.cost]⟩

/-- Outside the current subproblem, the assignment is pinned to `base`. -/
private def FreeOn (S : Finset V) (base x : V → Bool) : Prop :=
  ∀ i, i ∉ S → x i = base i

private def patch (A : Finset V) (x y : V → Bool) : V → Bool :=
  fun i => if i ∈ A then x i else y i

/-- Allocate a factor to the left subproblem if it touches `A`, otherwise
    to the right. In particular, fully pinned terms occur exactly once. -/
private def Model.part (M : Model V) (A : Finset V) (left : Bool) : Model V where
  unary i a := if decide (i ∈ A) = left then M.unary i a else 0
  pair i j a b := if decide (i ∈ A ∨ j ∈ A) = left then M.pair i j a b else 0

omit [Fintype V] in
private theorem Model.part_supported (M : Model V) (hs : M.Supported adj)
    (A : Finset V) (b : Bool) : (M.part A b).Supported adj := by
  intro i j hij a c
  simp [Model.part, hs i j hij]

private theorem Model.glue (M : Model V) (hs : M.Supported adj) {A B : Finset V}
    (apart : ∀ i ∈ A, ∀ j ∈ B, ¬ adj i j ∧ ¬ adj j i)
    {base x y : V → Bool} (hx : FreeOn A base x) (hy : FreeOn B base y) (p : Point) :
    M.cost (patch A x y) p = (M.part A true).cost x p + (M.part A false).cost y p := by
  unfold Model.cost
  conv_rhs =>
    rw [add_add_add_comm]
    arg 1
    rw [← Finset.sum_add_distrib]
  conv_rhs =>
    arg 2
    rw [← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [Model.part, patch, hi, Aff.eval_zero]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : adj i j
    · by_cases hi : i ∈ A
      · by_cases hj : j ∈ A
        · simp [Model.part, patch, hi, hj, Aff.eval_zero]
        · have hj' : j ∉ B := fun h => (apart i hi j h).1 hij
          simp [Model.part, patch, hi, hj, hx j hj, hy j hj', Aff.eval_zero]
      · by_cases hj : j ∈ A
        · have hi' : i ∉ B := fun h => (apart j hj i h).2 hij
          simp [Model.part, patch, hi, hj, hx i hi, hy i hi', Aff.eval_zero]
        · simp [Model.part, patch, hi, hj, Aff.eval_zero]
    · simp [Model.part, hs i j hij, Aff.eval_zero]

/-- Record an actual attaining assignment, not just its optimum value:
    the selected affine form must agree with its cost at *every* query. -/
private def Solves (M : Model V) (S : Finset V) (base : V → Bool) (e : Expr) : Prop :=
  ∀ p, ∃ x, FreeOn S base x ∧ (∀ q, (e.pick p).eval q = M.cost x q) ∧
    ∀ y, FreeOn S base y → M.cost x p ≤ M.cost y p

private theorem solve_split (M : Model V) (hs : M.Supported adj) {A B : Finset V}
    (apart : ∀ i ∈ A, ∀ j ∈ B, ¬ adj i j ∧ ¬ adj j i)
    {base : V → Bool} {l r : Expr} (hl : Solves (M.part A true) A base l)
    (hr : Solves (M.part A false) B base r) : Solves M (A ∪ B) base (.plus l r) := by
  intro p
  obtain ⟨x, hx, fx, ox⟩ := hl p
  obtain ⟨y, hy, fy, oy⟩ := hr p
  refine ⟨patch A x y, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_union, not_or] at hi
    simp [patch, hi.1, hy i hi.2]
  · intro q
    rw [Expr.pick, Aff.eval_add, fx, fy, M.glue hs apart hx hy]
  · intro z hz
    have ha : FreeOn A base (patch A z base) := by
      intro i hi
      simp [patch, hi]
    have hb : FreeOn B base (patch A base z) := by
      intro i hi
      by_cases h : i ∈ A
      · simp [patch, h]
      · simp [patch, h, hz i (by simp [h, hi])]
    have eq : patch A (patch A z base) (patch A base z) = z := by
      funext i
      by_cases hi : i ∈ A <;> simp [patch, hi]
    have h := M.glue hs apart ha hb p
    rw [eq] at h
    rw [M.glue hs apart hx hy, h]
    exact add_le_add (ox _ ha) (oy _ hb)

private theorem solve_pin (M : Model V) {S : Finset V} {v : V} {base : V → Bool}
    {l r : Expr} (hl : Solves M S (Function.update base v false) l)
    (hr : Solves M S (Function.update base v true) r) :
    Solves M (insert v S) base (.min l r) := by
  intro p
  obtain ⟨x, hx, fx, ox⟩ := hl p
  obtain ⟨y, hy, fy, oy⟩ := hr p
  have lift {b : Bool} {z : V → Bool} (h : FreeOn S (Function.update base v b) z) :
      FreeOn (insert v S) base z := by
    intro i hi
    simp only [Finset.mem_insert, not_or] at hi
    rw [h i hi.2, Function.update_of_ne hi.1]
  have restrict {z : V → Bool} (hz : FreeOn (insert v S) base z) :
      FreeOn S (Function.update base v (z v)) z := by
    intro i hi
    by_cases hv : i = v
    · simp [hv]
    · rw [Function.update_of_ne hv, hz i (by simp [hv, hi])]
  have best (z : V → Bool) (hz : FreeOn (insert v S) base z) :
      M.cost x p ≤ M.cost z p ∨ M.cost y p ≤ M.cost z p := by
    have h := restrict hz
    cases he : z v with
    | false => rw [he] at h; exact Or.inl (ox z h)
    | true => rw [he] at h; exact Or.inr (oy z h)
  by_cases h : (l.pick p).eval p ≤ (r.pick p).eval p
  · refine ⟨x, lift hx, fun q => by rw [Expr.pick, ite_eq_left h, fx], ?_⟩
    rw [fx, fy] at h
    exact fun z hz => (best z hz).elim id (fun h' => h.trans h')
  · refine ⟨y, lift hy, fun q => by rw [Expr.pick, ite_eq_right h, fy], ?_⟩
    rw [fx, fy] at h
    exact fun z hz => (best z hz).elim (fun h' => (le_of_not_ge h).trans h') id

private theorem compile_separator {S : Finset V} {d : ℕ} (hd : Separator adj S d)
    (M : Model V) (hs : M.Supported adj) (base : V → Bool) :
    ∃ e : Expr, e.depth ≤ d ∧ e.count ≤ S.card * 2^d ∧ Solves M S base e := by
  induction hd generalizing M base with
  | empty =>
    obtain ⟨a, ha⟩ := M.cost_form base
    refine ⟨.leaf a, le_rfl, Nat.zero_le _, ?_⟩
    intro p
    refine ⟨base, fun _ _ => rfl, ha, ?_⟩
    intro y hy
    have eq : y = base := funext fun i => hy i (by simp)
    rw [eq]
  | @pin S v d hv _ ih =>
    obtain ⟨l, dl, cl, hl⟩ := ih M hs (Function.update base v false)
    obtain ⟨r, dr, cr, hr⟩ := ih M hs (Function.update base v true)
    refine ⟨.min l r, Nat.succ_le_succ (max_le dl dr), ?_, solve_pin M hl hr⟩
    rw [Expr.count, Finset.card_insert_of_notMem hv, Nat.add_mul, pow_succ, ← Nat.mul_assoc]
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    omega
  | @split A B d e disj apart _ _ il ir =>
    obtain ⟨l, dl, cl, hl⟩ := il (M.part A true) (M.part_supported hs A true) base
    obtain ⟨r, dr, cr, hr⟩ := ir (M.part A false) (M.part_supported hs A false) base
    refine ⟨.plus l r, max_le_max dl dr, ?_, solve_split M hs apart hl hr⟩
    rw [Expr.count, Finset.card_union_of_disjoint disj, Nat.add_mul]
    exact Nat.add_le_add
      (cl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left d e))))
      (cr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right d e))))

/-- Any independently indexed family of distinct strict winners injects
    into the forms picked by one shallow expression at their witnesses. -/
theorem separator_winners {I : Type} {d : ℕ} (hd : Separator adj Finset.univ d)
    (M : Model V) (hs : M.Supported adj) (x : I → V → Bool) (q : I → Point)
    (hx : Function.Injective x) (hw : ∀ i, M.Wins (x i) (q i)) :
    ∃ e : Expr, e.depth ≤ d ∧ e.count ≤ Fintype.card V * 2^d ∧
      Function.Injective (fun i => e.pick (q i)) := by
  obtain ⟨e, he, hc, opt⟩ := compile_separator hd M hs (fun _ => false)
  refine ⟨e, he, by simpa using hc, ?_⟩
  have cert (i : I) (p : Point) : (e.pick (q i)).eval p = M.cost (x i) p := by
    obtain ⟨z, _, hz, oz⟩ := opt (q i)
    have eq : z = x i := by
      by_contra hn
      exact (hw i z hn).not_ge (oz _ (by intro j h; simp at h))
    rw [hz, eq]
  intro i j hij
  apply hx
  by_contra hn
  have lt := hw i (x j) (Ne.symm hn)
  change e.pick (q i) = e.pick (q j) at hij
  rw [← cert i, ← cert j, hij] at lt
  exact (lt_irrefl _) lt

end CutSeparators
