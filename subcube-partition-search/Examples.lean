import Mathlib
import Basic
import Numeric
import Split

/-!
# The examples of Section 6

* `example_a`: four pairwise disjoint subcubes of `{0,1}^6` that do not cover the cube and for
  which the conclusion of the split lemma (Lemma 5) fails with `M = 4`, `q = 4^(-1/3)`.
* `example_b_partition`, `example_b_depth`, `example_b_tree`: the partition of `{0,1}^n` into
  the `n + 1` cells `x₁ = 1`; `x₁ = 0, x₂ = 1`; …; `x₁ = … = xₙ = 0`.  Every search tree has
  depth at least `n`, and there is a search tree with `n + 1` leaves and depth `n`.
* `example_c`: the partition `00*, *10, 1*1, 011, 100` of `{0,1}^3`; every variable is fixed to
  each value by two cells, and the smallest search tree has exactly `6` leaves.
* `minLeaves_le`: a general lower bound on the number of leaves of a search tree, by a
  recursion over subcubes; it is used for `example_c`.
-/

namespace SubcubeSearch

instance {n : ℕ} (x : Fin n → Bool) (T : Term n) : Decidable (Sat x T) := by
  unfold Sat; infer_instance

/-! ### Search trees restricted to a subcube -/

section general

variable {n m : ℕ}

theorem DTree.one_le_leaves {L : Type} : ∀ t : DTree n L, 1 ≤ t.leaves
  | .leaf _ => le_rfl
  | .node _ t0 _ => le_trans (DTree.one_le_leaves t0) (Nat.le_add_right _ _)

/-- `t` is a search tree for `cells` on the points of the subcube `ρ`. -/
def SearchOn (cells : Fin m → Term n) (t : DTree n (Fin m)) (ρ : Term n) : Prop :=
  ∀ x, Sat x ρ → Sat x (cells (t.eval x))

/-- The subcube `ρ` lies inside one cell. -/
def Covered (cells : Fin m → Term n) (ρ : Term n) : Prop :=
  ∃ j, ∀ x, Sat x ρ → Sat x (cells j)

instance (cells : Fin m → Term n) (ρ : Term n) : Decidable (Covered cells ρ) := by
  unfold Covered; infer_instance

/-- A lower bound for the number of leaves of a search tree on `ρ`: `1` if `ρ` lies in a cell,
otherwise the least value of `minLeaves ρ[xᵢ=0] + minLeaves ρ[xᵢ=1]` over the variables `xᵢ`
that `ρ` leaves free.  The first argument bounds the depth of the recursion. -/
def minLeaves (cells : Fin m → Term n) : ℕ → Term n → ℕ
  | 0, _ => 1
  | k + 1, ρ =>
    if Covered cells ρ then 1 else
      (List.finRange n).foldr (fun i acc => if ρ i = none then
        min acc (minLeaves cells k (Function.update ρ i (some false)) +
          minLeaves cells k (Function.update ρ i (some true))) else acc) (2 ^ n)

theorem foldr_min_le (ρ : Term n) (g : Fin n → ℕ) (init : ℕ) :
    ∀ (l : List (Fin n)) (i : Fin n), i ∈ l → ρ i = none →
      l.foldr (fun i acc => if ρ i = none then min acc (g i) else acc) init ≤ g i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi hρ
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [hρ]
    · split_ifs
      · exact le_trans (min_le_left _ _) (ih i hi hρ)
      · exact ih i hi hρ

/-- **Lower bound.**  Every search tree on `ρ` has at least `minLeaves cells k ρ` leaves. -/
theorem minLeaves_le (cells : Fin m → Term n) :
    ∀ (t : DTree n (Fin m)) (k : ℕ) (ρ : Term n), SearchOn cells t ρ →
      minLeaves cells k ρ ≤ t.leaves := by
  intro t
  induction t with
  | leaf j =>
    intro k ρ h
    cases k with
    | zero => simp [minLeaves, DTree.leaves]
    | succ k =>
      have hc : Covered cells ρ := ⟨j, fun x hx => h x hx⟩
      simp [minLeaves, hc, DTree.leaves]
  | node i t0 t1 ih0 ih1 =>
    intro k ρ h
    cases k with
    | zero => exact DTree.one_le_leaves _
    | succ k =>
      by_cases hc : Covered cells ρ
      · simp only [minLeaves, hc, ite_true]
        exact DTree.one_le_leaves _
      cases hρ : ρ i with
      | some b =>
        cases b with
        | false =>
          have := ih0 (k + 1) ρ (fun x hx => by
            have h' := h x hx
            have hxi : x i = false := hx i false hρ
            simpa [DTree.eval, hxi] using h')
          simp only [DTree.leaves]
          omega
        | true =>
          have := ih1 (k + 1) ρ (fun x hx => by
            have h' := h x hx
            have hxi : x i = true := hx i true hρ
            simpa [DTree.eval, hxi] using h')
          simp only [DTree.leaves]
          omega
      | none =>
        have hext : ∀ β x, Sat x (Function.update ρ i (some β)) → Sat x ρ ∧ x i = β := by
          intro β x hx
          refine ⟨fun i' b hb => ?_, ?_⟩
          · have hi : i' ≠ i := by
              intro hi
              rw [hi, hρ] at hb
              cases hb
            apply hx i' b
            rw [Function.update_of_ne hi]
            exact hb
          · exact hx i β (Function.update_self ..)
        have h0 := ih0 k (Function.update ρ i (some false)) (fun x hx => by
          obtain ⟨hx', hxi⟩ := hext false x hx
          have h' := h x hx'
          simpa [DTree.eval, hxi] using h')
        have h1 := ih1 k (Function.update ρ i (some true)) (fun x hx => by
          obtain ⟨hx', hxi⟩ := hext true x hx
          have h' := h x hx'
          simpa [DTree.eval, hxi] using h')
        simp only [minLeaves, hc, ite_false, DTree.leaves]
        refine le_trans (foldr_min_le ρ (fun i => minLeaves cells k (Function.update ρ i (some false)) +
          minLeaves cells k (Function.update ρ i (some true))) (2 ^ n) (List.finRange n) i
          (List.mem_finRange i) hρ) ?_
        exact Nat.add_le_add h0 h1

/-- The variables queried on the path of the input `x`. -/
def DTree.pathVars {L : Type} : DTree n L → (Fin n → Bool) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .node i t0 t1, x => insert i (if x i then t1.pathVars x else t0.pathVars x)

theorem DTree.card_pathVars_le {L : Type} :
    ∀ (t : DTree n L) (x : Fin n → Bool), (t.pathVars x).card ≤ t.depth
  | .leaf _, _ => by simp [DTree.pathVars, DTree.depth]
  | .node i t0 t1, x => by
    simp only [DTree.pathVars, DTree.depth]
    refine (Finset.card_insert_le _ _).trans ?_
    split_ifs
    · have := DTree.card_pathVars_le t1 x; omega
    · have := DTree.card_pathVars_le t0 x; omega

theorem DTree.eval_eq_of_agree {L : Type} :
    ∀ (t : DTree n L) (x y : Fin n → Bool), (∀ i ∈ t.pathVars x, y i = x i) →
      t.eval y = t.eval x
  | .leaf _, _, _, _ => rfl
  | .node i t0 t1, x, y, h => by
    have hi : y i = x i := h i (by simp [DTree.pathVars])
    have hrest : ∀ j ∈ (if x i then t1.pathVars x else t0.pathVars x), y j = x j :=
      fun j hj => h j (by simp [DTree.pathVars, hj])
    simp only [DTree.eval, hi]
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ite_false] at hrest ⊢
      exact DTree.eval_eq_of_agree t0 x y hrest
    · simp only [hx, ite_true] at hrest ⊢
      exact DTree.eval_eq_of_agree t1 x y hrest

end general

/-! ### Example (a): the split lemma needs a cover -/

/-- The six variables `x_{uv}`, `u < v`, of `{0,1,2,3}` (the paper uses `{1,2,3,4}`). -/
def pairOf : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- `T_j` fixes `x_{jv}` to `0` for `v > j` and `x_{uj}` to `1` for `u < j`. -/
def exA (j : Fin 4) : Term 6 := fun i =>
  if (pairOf i).1 = j then some false else if (pairOf i).2 = j then some true else none

/-- **Example (a).**  The four subcubes fix three variables each, are pairwise disjoint, two of
them conflict at exactly one variable, together they contain `32` of the `64` points (so they do
not cover the cube), every variable is fixed to `0` by one cell and to `1` by one cell, and for
`M = 4` and `q = 4^(-1/3)` (so that `q^(M-1) = 1/M`) no variable satisfies
`q^(c_i(0)) + q^(c_i(1)) ≤ 1`: the conclusion of Lemma 5 fails. -/
theorem example_a :
    (∀ j, (Finset.univ.filter fun i => (exA j i).isSome).card = 3) ∧
    (∀ j k, j ≠ k →
      (Finset.univ.filter fun i => ∃ γ, exA j i = some γ ∧ exA k i = some (!γ)).card = 1) ∧
    (∀ x j k, Sat x (exA j) → Sat x (exA k) → j = k) ∧
    (Finset.univ.filter fun x : Fin 6 → Bool => ∃ j, Sat x (exA j)).card = 32 ∧
    ¬ IsPartition exA ∧
    (∀ i β, cnt exA Finset.univ i β = 1) ∧
    qOf 4 ^ (4 - 1) = 1 / (4 : ℝ) ∧
    (∀ i, 1 < qOf 4 ^ cnt exA Finset.univ i false + qOf 4 ^ cnt exA Finset.univ i true) := by
  have hcnt : ∀ i β, cnt exA Finset.univ i β = 1 := by
    intro i β
    have h : ∀ i β, (Finset.univ.filter fun j => exA j i = some β).card = 1 := by decide
    rw [← h i β]
    unfold cnt
    congr 1
  have hq : 1 < 2 * qOf 4 := by
    unfold qOf rootOf
    have hr : (4 : ℝ) ^ (1 / ((4 : ℕ) - 1 : ℝ)) < 2 := by
      rw [show (1 / ((4 : ℕ) - 1 : ℝ)) = (3 : ℝ)⁻¹ by norm_num,
        Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (1 / ((4 : ℕ) - 1 : ℝ)) := by positivity
    push_cast at hr hpos ⊢
    rw [← div_eq_mul_inv, lt_div_iff₀ hpos]
    linarith
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_, hcnt,
    qOf_pow (by norm_num), ?_⟩
  · intro h
    obtain ⟨x, hx⟩ : ∃ x : Fin 6 → Bool, ∀ j, ¬ Sat x (exA j) := by decide +kernel
    obtain ⟨j, hj, _⟩ := h x
    exact hx j hj
  · intro i
    rw [hcnt, hcnt]
    linarith

/-! ### Example (b): the depth bound is attained -/

/-- The cell `k < n` fixes `x_i = 0` for `i < k` and `x_k = 1`; the cell `n` is the point `0`. -/
def exB (n : ℕ) (k : Fin (n + 1)) : Term n := fun i =>
  if i.val < k.val then some false else if i.val = k.val then some true else none

theorem sat_exB {n : ℕ} {x : Fin n → Bool} {k : Fin (n + 1)} :
    Sat x (exB n k) ↔ (∀ i : Fin n, i.val < k.val → x i = false) ∧
      (∀ i : Fin n, i.val = k.val → x i = true) := by
  unfold Sat exB
  constructor
  · intro h
    refine ⟨fun i hi => h i false (by simp [hi]), fun i hi => h i true (by simp [hi])⟩
  · rintro ⟨h1, h2⟩ i b hb
    by_cases hi : i.val < k.val
    · rw [if_pos hi, Option.some.injEq] at hb
      rw [← hb]; exact h1 i hi
    · by_cases hi' : i.val = k.val
      · rw [if_neg hi, if_pos hi', Option.some.injEq] at hb
        rw [← hb]; exact h2 i hi'
      · rw [if_neg hi, if_neg hi'] at hb
        cases hb

/-- **Example (b).**  The `n + 1` cells partition `{0,1}^n`. -/
theorem example_b_partition (n : ℕ) : IsPartition (exB n) := by
  intro x
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    have hi₀ : x i₀ = true := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine ⟨i₀.castSucc, sat_exB.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
    · by_contra hx
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
      have := S.min'_le i hmem
      simp only [Fin.val_castSucc] at hi
      exact absurd (Fin.le_iff_val_le_val.mp this) (by omega)
    · have : i = i₀ := Fin.ext (by simpa using hi)
      rw [this]; exact hi₀
    · intro k hk
      obtain ⟨hk1, hk2⟩ := sat_exB.mp hk
      apply Fin.ext
      simp only [Fin.val_castSucc]
      rcases lt_trichotomy k.val i₀.val with h | h | h
      · have hkn : k.val < n := by have := i₀.2; omega
        have := hk2 ⟨k.val, hkn⟩ rfl
        have hmem : (⟨k.val, hkn⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
        have := S.min'_le _ hmem
        exact absurd (Fin.le_iff_val_le_val.mp this) (by simp; omega)
      · exact h
      · have := hk1 i₀ h
        rw [hi₀] at this
        cases this
  · have hall : ∀ i, x i = false := by
      intro i
      by_contra hx
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
    refine ⟨Fin.last n, sat_exB.mpr ⟨fun i _ => hall i, fun i hi => ?_⟩, ?_⟩
    · exact absurd hi (by simp; omega)
    · intro k hk
      obtain ⟨_, hk2⟩ := sat_exB.mp hk
      by_contra hne
      have hkn : k.val < n := by
        have := Fin.val_lt_last hne
        simpa using this
      have := hk2 ⟨k.val, hkn⟩ rfl
      rw [hall] at this
      cases this

/-- **Example (b).**  Every search tree for the partition has depth at least `n`: all `n`
variables are queried on the input `0`. -/
theorem example_b_depth (n : ℕ) (t : DTree n (Fin (n + 1)))
    (ht : ∀ x, Sat x (exB n (t.eval x))) : n ≤ t.depth := by
  let z : Fin n → Bool := fun _ => false
  have hz : t.eval z = Fin.last n := by
    have h := sat_exB.mp (ht z)
    by_contra hne
    have hkn : (t.eval z).val < n := by
      have := Fin.val_lt_last hne
      simpa using this
    have := h.2 ⟨_, hkn⟩ rfl
    simp [z] at this
  have hall : ∀ i, i ∈ t.pathVars z := by
    intro i
    by_contra hi
    let y := Function.update z i true
    have hy : t.eval y = t.eval z := DTree.eval_eq_of_agree t z y (fun j hj => by
      have : j ≠ i := fun he => hi (he ▸ hj)
      simp [y, Function.update_of_ne this])
    have h := (sat_exB.mp (ht y)).1 i (by rw [hy, hz]; simp)
    simp [y] at h
  have : (Finset.univ : Finset (Fin n)) ⊆ t.pathVars z := fun i _ => hall i
  have hc := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  exact hc.trans (DTree.card_pathVars_le t z)

/-- The tree that queries `x_k, x_{k+1}, …` until it sees a `1`. -/
def chainTree (n : ℕ) : ℕ → ℕ → DTree n (Fin (n + 1))
  | 0, _ => .leaf (Fin.last n)
  | r + 1, k => if h : k < n then .node ⟨k, h⟩ (chainTree n r (k + 1)) (.leaf ⟨k, by omega⟩)
      else .leaf (Fin.last n)

theorem chainTree_spec (n : ℕ) : ∀ r k, k + r = n →
    (chainTree n r k).leaves = r + 1 ∧ (chainTree n r k).depth = r ∧
      ∀ x : Fin n → Bool, (∀ i : Fin n, i.val < k → x i = false) →
        Sat x (exB n ((chainTree n r k).eval x)) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨rfl, rfl, fun x hx => sat_exB.mpr ⟨fun i _ => hx i (by omega), fun i hi => ?_⟩⟩
    exact absurd hi (by simp [chainTree, DTree.eval]; omega)
  | succ r ih =>
    intro k hk
    have hkn : k < n := by omega
    obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega)
    simp only [chainTree, hkn, dite_true, DTree.leaves, DTree.depth, DTree.eval]
    refine ⟨by rw [h1], by rw [h2]; simp, fun x hx => ?_⟩
    cases hxk : x ⟨k, hkn⟩
    · simp only [Bool.false_eq_true, ite_false]
      apply h3
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hx i hi
      · have : i = ⟨k, hkn⟩ := Fin.ext hi
        rw [this]; exact hxk
    · simp only [ite_true]
      refine sat_exB.mpr ⟨fun i hi => hx i hi, fun i hi => ?_⟩
      have : i = ⟨k, hkn⟩ := Fin.ext hi
      rw [this]; exact hxk

/-- **Example (b).**  There is a search tree with `n + 1` leaves and depth `n`. -/
theorem example_b_tree (n : ℕ) : ∃ t : DTree n (Fin (n + 1)),
    (∀ x, Sat x (exB n (t.eval x))) ∧ t.leaves = n + 1 ∧ t.depth = n := by
  obtain ⟨h1, h2, h3⟩ := chainTree_spec n n 0 (by omega)
  exact ⟨chainTree n n 0, fun x => h3 x (fun i hi => absurd hi (by omega)), h1, h2⟩

/-! ### Example (c): more leaves than cells -/

/-- The cells `00*, *10, 1*1, 011, 100` (strings `x₁ x₂ x₃`). -/
def exC : Fin 5 → Term 3 :=
  ![![some false, some false, none], ![none, some true, some false],
    ![some true, none, some true], ![some false, some true, some true],
    ![some true, some false, some false]]

/-- A search tree for `exC` with `6` leaves. -/
def treeC : DTree 3 (Fin 5) :=
  .node 0 (.node 1 (.leaf 0) (.node 2 (.leaf 1) (.leaf 3)))
    (.node 2 (.node 1 (.leaf 4) (.leaf 1)) (.leaf 2))

/-- **Example (c).**  The five subcubes partition `{0,1}^3`, every variable is fixed to each
value by exactly two cells, and the smallest search tree has exactly `6` leaves. -/
theorem example_c :
    IsPartition exC ∧
    (∀ i β, (Finset.univ.filter fun j => exC j i = some β).card = 2) ∧
    (∃ t : DTree 3 (Fin 5), (∀ x, Sat x (exC (t.eval x))) ∧ t.leaves = 6) ∧
    (∀ t : DTree 3 (Fin 5), (∀ x, Sat x (exC (t.eval x))) → 6 ≤ t.leaves) := by
  refine ⟨?_, by decide, ⟨treeC, by decide +kernel, rfl⟩, fun t ht => ?_⟩
  · intro x
    have h : ∀ x : Fin 3 → Bool, (Finset.univ.filter fun j => Sat x (exC j)).card = 1 := by
      decide +kernel
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (h x)
    refine ⟨j, ?_, fun k hk => ?_⟩
    · have : j ∈ Finset.univ.filter fun j => Sat x (exC j) := by rw [hj]; simp
      exact (Finset.mem_filter.mp this).2
    · have : k ∈ Finset.univ.filter fun j => Sat x (exC j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hj] at this
      simpa using this
  · have h6 : minLeaves exC 3 (fun _ => none) = 6 := by decide +kernel
    rw [← h6]
    exact minLeaves_le exC t 3 _ (fun x _ => ht x)

end SubcubeSearch

#print axioms SubcubeSearch.example_a
#print axioms SubcubeSearch.example_b_partition
#print axioms SubcubeSearch.example_b_depth
#print axioms SubcubeSearch.example_b_tree
#print axioms SubcubeSearch.example_c
#print axioms SubcubeSearch.minLeaves_le
