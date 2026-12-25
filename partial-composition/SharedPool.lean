module
public import SlotSharp
public import SlotOscillation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.SharedPool
open Finset Polynomial Unbounded
open scoped Classical
noncomputable section

variable {S G A : Type}

/-- A word in a single slot with binary group labels `y : Cube G` and symbols `z : G → A`. -/
def labeledWord (y : Cube G) (z : G → A) : Row G (Bool × A) :=
  single (fun g => (y g, z g))

private theorem single_injective {α β : Type} {u v : α → β} (h : single u = single v) : u = v := by
  funext g
  have e := congrFun h (g, u g)
  simpa [single] using e

/-- The Boolean shared-pool promise on `Cube (S × G × (Bool × A))`:
    exactly one slot `i` holds a labeled word `(y, z)` with `y ∈ dom (o i)`,
    every other slot `j ≠ i` is broken, and the output is `o i y`. -/
def sharedPool (o : S → Promise (Cube G)) : Promise (Cube (S × G × (Bool × A))) := fun x =>
  if h : ∃ i y z v, atSlot x i = labeledWord y z ∧
      (∀ j, j ≠ i → dead (atSlot x j)) ∧ o i y = some v
  then some h.choose_spec.choose_spec.choose_spec.choose
  else none

theorem sharedPool_iff {o : S → Promise (Cube G)} {x : Cube (S × G × (Bool × A))} {v : Bool} :
    sharedPool o x = some v ↔
      ∃ i y z, atSlot x i = labeledWord y z ∧
        (∀ j, j ≠ i → dead (atSlot x j)) ∧ o i y = some v := by
  unfold sharedPool
  constructor
  · intro h
    split at h
    · rename_i hex
      cases h
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose_spec⟩
    · contradiction
  · rintro ⟨i, y, z, hw, hd, ho⟩
    have hex : ∃ i y z v, atSlot x i = labeledWord y z ∧
        (∀ j, j ≠ i → dead (atSlot x j)) ∧ o i y = some v := ⟨i, y, z, v, hw, hd, ho⟩
    rw [dite_eq_left hex]
    obtain ⟨hw', hd', ho'⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec
    have hi : hex.choose = i := by
      by_contra hne
      exact single_live _ (hw' ▸ hd hex.choose hne)
    subst hi
    have hpair := single_injective (hw'.symm.trans hw)
    have hy : hex.choose_spec.choose = y := funext fun g => congrArg Prod.fst (congrFun hpair g)
    have ho'' : o hex.choose y = some hex.choose_spec.choose_spec.choose_spec.choose :=
      (congrArg (o hex.choose) hy.symm).trans ho'
    rw [ho] at ho''
    exact ho''.symm

variable [Fintype S] [Fintype G] [Fintype A]

/-- Discarding slots means fixing every omitted slot to `false`. -/
theorem fewer_slots [Nonempty G] (o : S → Promise (Cube G)) (T : Finset S) :
    sdeg (ordinary _) (sharedPool (A := A) (fun i : ↥T => o i.val)) ≤
      sdeg (ordinary _) (sharedPool (A := A) o) := by
  let pad (x : Cube (↥T × G × (Bool × A))) (i : S × G × (Bool × A)) :=
    if h : i.1 ∈ T then x (⟨i.1, h⟩, i.2) else false
  obtain ⟨p, dp, sign⟩ := sign_spec (sharedPool (A := A) o)
  have pull := dp.subst (y := (ordinary (↥T × G × (Bool × A))).coord) (a := 1) pad (by
    intro i
    by_cases h : i.1 ∈ T
    · simp only [Bits.coord, ordinary, bit, id_eq, pad, dite_eq_left h]
      exact Deg.var (x := (ordinary (↥T × G × (Bool × A))).coord) (⟨i.1, h⟩, i.2)
    · simp only [Bits.coord, ordinary, bit, id_eq, pad, dite_eq_right h]
      exact Deg.constant _)
  rw [mul_one] at pull
  apply sdeg_le pull
  intro x v hv
  obtain ⟨i, y, z, hw, hd, ho⟩ := sharedPool_iff.mp hv
  apply sign (pad x) v
  apply sharedPool_iff.mpr
  refine ⟨i.val, y, z, ?_, ?_, ho⟩
  · funext j; simp [atSlot, pad, i.property, ← hw]
  · intro j hj
    by_cases hjt : j ∈ T
    · have hkeep : atSlot (pad x) j = atSlot x ⟨j, hjt⟩ := by
        funext k; simp [atSlot, pad, hjt]
      rw [hkeep]
      exact hd ⟨j, hjt⟩ (fun eq => hj (congrArg Subtype.val eq))
    · exact ⟨Classical.choice ‹Nonempty G›, fun _ => by simp [atSlot, pad, hjt]⟩

/-- Any single slot embeds the orientation `o i` into the shared pool. -/
theorem sharedPool_one_slot [Nonempty G] [Nonempty A] (o : S → Promise (Cube G)) (i : S) :
    sdeg (ordinary G) (o i) ≤ sdeg (ordinary _) (sharedPool (A := A) o) := by
  let a₀ : A := Classical.choice ‹Nonempty A›
  let embed (y : Cube G) (k : S × G × (Bool × A)) : Bool :=
    if k.1 = i ∧ k.2.2.2 = a₀ then decide (k.2.2.1 = y k.2.1) else false
  obtain ⟨p, dp, sign⟩ := sign_spec (sharedPool (A := A) o)
  have pull := dp.subst (y := (ordinary G).coord) (a := 1) embed (by
    intro k
    by_cases h : k.1 = i ∧ k.2.2.2 = a₀
    · cases hc : k.2.2.1 with
      | true =>
        convert Deg.var (x := (ordinary G).coord) k.2.1 using 1
        funext y; simp [Bits.coord, ordinary, bit, embed, h, hc]
      | false =>
        convert (Deg.var (x := (ordinary G).coord) k.2.1).neg using 1
        funext y
        change sgn (embed y k) = -sgn (y k.2.1)
        cases hy : y k.2.1 <;> simp [embed, h, hc, hy, sgn]
    · simp only [Bits.coord, ordinary, bit, id_eq, embed, ite_eq_right h]
      exact Deg.constant _)
  rw [mul_one] at pull
  apply sdeg_le pull
  intro y v hv
  apply sign (embed y) v
  apply sharedPool_iff.mpr
  refine ⟨i, y, fun _ => a₀, ?_, ?_, hv⟩
  · funext ⟨g, ⟨c, a⟩⟩
    by_cases ha : a = a₀
    · subst ha; simp [atSlot, embed, labeledWord, single]
    · simp [atSlot, embed, labeledWord, single, ha]
  · intro j hj
    exact ⟨Classical.choice ‹Nonempty G›, fun _ => by simp [atSlot, embed, hj]⟩

/-! ### Upper bounds -/

/-- Exact degree-`K` interpolant on the shared pool: sum over slots and labels
    of `label (o i) y * ∏ g, ∑ a, 1_{x(i, g, y g, a)}`. -/
theorem sharedPool_le_groups (o : S → Promise (Cube G)) :
    sdeg (ordinary _) (sharedPool (A := A) o) ≤ Fintype.card G := by
  let ind (i : S) (y : Cube G) (x : Cube (S × G × (Bool × A))) : ℝ :=
    ∏ g : G, ∑ a : A, if x (i, g, (y g, a)) then (1 : ℝ) else 0
  have hind (i : S) (y : Cube G) :
      Deg (ordinary (S × G × (Bool × A))).coord (Fintype.card G) (ind i y) := by
    unfold ind
    apply Deg.prod
    intro g _
    apply Deg.sum
    intro a _
    exact affine_bool (fun b => if b then (1 : ℝ) else 0) (i, g, (y g, a))
  let P (x : Cube (S × G × (Bool × A))) : ℝ :=
    ∑ i : S, ∑ y : Cube G, label (o i) y * ind i y x
  have hP : Deg (ordinary (S × G × (Bool × A))).coord (Fintype.card G) P := by
    apply Deg.sum; intro i _
    apply Deg.sum; intro y _
    exact (hind i y).smul (label (o i) y)
  apply sdeg_le hP
  intro x v hv
  obtain ⟨i, y₀, z, hw, hd, ho⟩ := sharedPool_iff.mp hv
  have hdead (j : S) (hj : j ≠ i) (y : Cube G) : ind j y x = 0 := by
    obtain ⟨g, hg⟩ := hd j hj
    exact prod_eq_zero (mem_univ g) (by
      apply sum_eq_zero; intro a _
      have h0 : x (j, g, (y g, a)) = false := hg (y g, a)
      simp [h0])
  have hlive (y : Cube G) : ind i y x = if y = y₀ then 1 else 0 := by
    by_cases hy : y = y₀
    · subst hy
      rw [ite_eq_left rfl]
      apply prod_eq_one; intro g _
      rw [sum_eq_single (z g)]
      · have h1 : x (i, g, (y g, z g)) = true := by
          have := congrFun hw (g, (y g, z g))
          simpa [atSlot, labeledWord, single] using this
        simp [h1]
      · intro a _ hne
        have h0 : x (i, g, (y g, a)) = false := by
          have := congrFun hw (g, (y g, a))
          simpa [atSlot, labeledWord, single, hne] using this
        simp [h0]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right hy]
      have ⟨g, hg⟩ : ∃ g, y g ≠ y₀ g := by
        by_contra h; push Not at h; exact hy (funext h)
      exact prod_eq_zero (mem_univ g) (by
        apply sum_eq_zero; intro a _
        have h0 : x (i, g, (y g, a)) = false := by
          have := congrFun hw (g, (y g, a))
          simpa [atSlot, labeledWord, single, hg] using this
        simp [h0])
  have hval : P x = sgn v := by
    unfold P
    rw [sum_eq_single i]
    · rw [sum_eq_single y₀]
      · rw [hlive y₀, ite_eq_left rfl, mul_one, (label_ne ho).1]
      · intro y _ hne; rw [hlive y, ite_eq_right hne, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · intro j _ hne
      apply sum_eq_zero; intro y _
      rw [hdead j hne y, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [hval, ← sq, sgn_sq]; norm_num

/-- Heterogeneous defect-weighted upper bound: for any ordering `e : Fin s ≃ S`,
    `sdeg (sharedPool o) ≤ max_k (sdeg (o (e k)) + 2 * k)`. -/
theorem sharedPool_le_heterogeneous {s : ℕ} (o : S → Promise (Cube G)) (e : Fin s ≃ S) :
    sdeg (ordinary _) (sharedPool (A := A) o) ≤
      univ.sup (fun k : Fin s => sdeg (ordinary G) (o (e k)) + 2 * k.val) := by
  set D := univ.sup (fun k : Fin s => sdeg (ordinary G) (o (e k)) + 2 * k.val)
  choose p dp hp using fun k : Fin s => sign_spec (o (e k))
  have hlift (k : Fin s) : ∃ q : Cube (S × G × (Bool × A)) → ℝ,
      Deg (ordinary (S × G × (Bool × A))).coord (sdeg (ordinary G) (o (e k))) q ∧
      ∀ x y z, atSlot x (e k) = labeledWord y z → q x = p k y := by
    let coord_lift (g : G) (x : Cube (S × G × (Bool × A))) : ℝ :=
      2 * (∑ a : A, if x (e k, g, (true, a)) then (1 : ℝ) else 0) - 1
    have hcoord (g : G) : Deg (ordinary (S × G × (Bool × A))).coord 1 (coord_lift g) := by
      unfold coord_lift
      apply Deg.sub _ (Deg.constant 1)
      apply Deg.smul
      apply Deg.sum; intro a _
      exact affine_bool (fun b => if b then (1 : ℝ) else 0) (e k, g, (true, a))
    have hagree (g : G) (x : Cube (S × G × (Bool × A))) (y : Cube G) (z : G → A)
        (hw : atSlot x (e k) = labeledWord y z) :
        coord_lift g x = (ordinary G).coord g y := by
      unfold coord_lift
      change 2 * (∑ a : A, if x (e k, g, (true, a)) then (1 : ℝ) else 0) - 1 = sgn (y g)
      have hsum : (∑ a : A, if x (e k, g, (true, a)) then (1 : ℝ) else 0) =
          if y g then 1 else 0 := by
        cases hy : y g with
        | false =>
          rw [ite_eq_right (by decide)]
          apply sum_eq_zero; intro a _
          have h0 : x (e k, g, (true, a)) = false := by
            have := congrFun hw (g, (true, a))
            simpa [atSlot, labeledWord, single, hy] using this
          simp [h0]
        | true =>
          rw [ite_eq_left rfl, sum_eq_single (z g)]
          · have h1 : x (e k, g, (true, z g)) = true := by
              have := congrFun hw (g, (true, z g))
              simpa [atSlot, labeledWord, single, hy] using this
            simp [h1]
          · intro a _ hne
            have h0 : x (e k, g, (true, a)) = false := by
              have := congrFun hw (g, (true, a))
              simpa [atSlot, labeledWord, single, hy, hne] using this
            simp [h0]
          · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      cases y g <;> norm_num [sgn]
    have hrec : ∀ {d : ℕ} {f : Cube G → ℝ}, Deg (ordinary G).coord d f →
        ∃ q : Cube (S × G × (Bool × A)) → ℝ,
          Deg (ordinary (S × G × (Bool × A))).coord d q ∧
          ∀ x y z, atSlot x (e k) = labeledWord y z → q x = f y := by
      intro d f hf
      induction hf with
      | const c => exact ⟨fun _ => c, Deg.const c, fun _ _ _ _ => rfl⟩
      | var g => exact ⟨coord_lift g, hcoord g, fun x y z hw => hagree g x y z hw⟩
      | add _ _ ih1 ih2 =>
        obtain ⟨q1, dq1, eq1⟩ := ih1
        obtain ⟨q2, dq2, eq2⟩ := ih2
        exact ⟨fun x => q1 x + q2 x, dq1.add dq2, fun x y z hw => by
          dsimp only; rw [eq1 x y z hw, eq2 x y z hw]⟩
      | mul _ _ ih1 ih2 =>
        obtain ⟨q1, dq1, eq1⟩ := ih1
        obtain ⟨q2, dq2, eq2⟩ := ih2
        exact ⟨fun x => q1 x * q2 x, dq1.mul dq2, fun x y z hw => by
          dsimp only; rw [eq1 x y z hw, eq2 x y z hw]⟩
      | mono _ hle ih =>
        obtain ⟨q, dq, eq⟩ := ih
        exact ⟨q, dq.mono hle, eq⟩
    exact hrec (dp k)
  choose q dq hq using hlift
  let term (k : Fin s) (x : Cube (S × G × (Bool × A))) : ℝ :=
    q k x * ∏ j ∈ univ.filter (fun j : Fin s => j.val < k.val), defect (atSlot x (e j))
  have hterm_deg (k : Fin s) : Deg (ordinary (S × G × (Bool × A))).coord D (term k) := by
    let F := univ.filter (fun j : Fin s => j.val < k.val)
    have hcard : F.card = k.val := by
      have : F = (Finset.range k.val).attach.map
          ⟨fun m => ⟨m.val, lt_trans (Finset.mem_range.mp m.property) k.isLt⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [F, mem_filter, mem_univ, true_and, mem_map, mem_attach, true_and]
        constructor
        · intro h; exact ⟨⟨j.val, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩; exact Finset.mem_range.mp hm
      rw [this, card_map, card_attach, card_range]
    have hprod : Deg (ordinary (S × G × (Bool × A))).coord (2 * k.val)
        (fun x => ∏ j ∈ F, defect (atSlot x (e j))) := by
      let coord (j : Fin s) (z : Fin s → ℝ) := z j
      have d1 := Deg.prod F coord (fun j _ => Deg.var (x := coord) j)
      rw [Nat.mul_comm, ← hcard]
      exact d1.subst (fun x j => defect (atSlot x (e j))) (fun j => defect_degree (e j))
    exact ((dq k).mul hprod).mono (le_sup (f := fun k : Fin s =>
      sdeg (ordinary G) (o (e k)) + 2 * k.val) (mem_univ k))
  -- Positive margin `δ k > 0` on `o (e k)` and finite upper bound `B k ≥ 0` on `|term k x|`.
  have hmargin (k : Fin s) : ∃ δ : ℝ, 0 < δ ∧
      ∀ y v, o (e k) y = some v → δ ≤ sgn v * p k y := by
    let vals : Finset (Cube G × Bool) :=
      univ.filter (fun yv : Cube G × Bool => o (e k) yv.1 = some yv.2)
    by_cases hne : vals.Nonempty
    · refine ⟨vals.inf' hne (fun yv : Cube G × Bool => sgn yv.2 * p k yv.1), ?_, ?_⟩
      · rw [lt_inf'_iff]; intro yv hyv
        exact hp k yv.1 yv.2 (mem_filter.mp hyv).2
      · intro y v hv
        exact inf'_le (f := fun yv : Cube G × Bool => sgn yv.2 * p k yv.1)
          (mem_filter.mpr ⟨mem_univ (y, v), hv⟩)
    · refine ⟨1, zero_lt_one, fun y v hv => ?_⟩
      exfalso; exact hne ⟨(y, v), mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  choose δ hδpos hδ using hmargin
  let B (k : Fin s) : ℝ := ∑ x : Cube (S × G × (Bool × A)), |term k x|
  have hBle (k : Fin s) (x : Cube (S × G × (Bool × A))) : |term k x| ≤ B k := by
    unfold B
    exact single_le_sum (f := fun x => |term k x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  let W : ℕ → ℝ := Nat.rec 1 (fun n prev =>
    if h : n + 1 < s then
      max prev ((1 + prev * ∑ j ∈ univ.filter (fun j : Fin s => j.val ≤ n), B j) / δ ⟨n + 1, h⟩)
    else prev)
  have hWpos : ∀ n, 0 < W n := by
    intro n; induction n with
    | zero => norm_num [W]
    | succ n ih =>
      simp only [W]
      split
      · exact lt_of_lt_of_le ih (le_max_left _ _)
      · exact ih
  have hWmono : ∀ {a b}, a ≤ b → W a ≤ W b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      simp only [W]
      split
      · exact le_max_left _ _
      · exact le_rfl
  let P (x : Cube (S × G × (Bool × A))) : ℝ := ∑ k : Fin s, W k.val * term k x
  have hP : Deg (ordinary (S × G × (Bool × A))).coord D P := by
    apply Deg.sum; intro k _
    exact (hterm_deg k).smul (W k.val)
  apply sdeg_le hP
  intro x v hv
  obtain ⟨i, y, z, hw, hd, ho⟩ := sharedPool_iff.mp hv
  let m : Fin s := e.symm i
  have hm : e m = i := e.apply_symm_apply i
  rw [← hm] at hw ho
  have hlater (k : Fin s) (hk : m.val < k.val) : term k x = 0 := by
    unfold term
    have hdef : defect (atSlot x (e m)) = 0 := by
      rw [hw]; simp [labeledWord, defect, single]
    rw [prod_eq_zero (mem_filter.mpr ⟨mem_univ m, hk⟩) hdef, mul_zero]
  have hself : δ m ≤ sgn v * term m x := by
    unfold term
    have hprod : 1 ≤ ∏ j ∈ univ.filter (fun j : Fin s => j.val < m.val), defect (atSlot x (e j)) := by
      apply one_le_prod₀
      intro j hj
      have hne : e j ≠ i := by
        intro heq
        have : j = m := e.injective (heq.trans hm.symm)
        have hlt := (mem_filter.mp hj).2
        omega
      exact defect_dead (hd (e j) hne)
    have hqm : δ m ≤ sgn v * q m x := by
      rw [hq m x y z hw]
      exact hδ m y v ho
    rw [← mul_assoc]
    nlinarith [hδpos m]
  have hsplit : P x = W m.val * term m x +
      ∑ k ∈ univ.filter (fun k : Fin s => k.val < m.val), W k.val * term k x := by
    unfold P
    rw [← sum_filter_add_sum_filter_not univ (fun k : Fin s => k.val < m.val)]
    rw [add_comm]
    congr 1
    rw [sum_eq_single m]
    · intro k hk hne
      have hnotlt := (mem_filter.mp hk).2
      have hgt : m.val < k.val := by
        have hne' : k.val ≠ m.val := fun eq => hne (Fin.ext eq)
        omega
      rw [hlater k hgt, mul_zero]
    · intro h
      exfalso; exact h (mem_filter.mpr ⟨mem_univ m, Nat.lt_irrefl _⟩)
  rw [hsplit, mul_add]
  cases hmval : m.val with
  | zero =>
    have hempty : univ.filter (fun k : Fin s => k.val < 0) = ∅ := by ext k; simp
    rw [hempty, sum_empty, mul_zero, add_zero, ← mul_assoc, mul_comm (sgn v), mul_assoc]
    exact mul_pos (hWpos 0) (lt_of_lt_of_le (hδpos m) hself)
  | succ n =>
    have hdom : |sgn v * ∑ k ∈ univ.filter (fun k : Fin s => k.val < n + 1), W k.val * term k x| ≤
        W n * ∑ k ∈ univ.filter (fun k : Fin s => k.val ≤ n), B k := by
      rw [abs_mul, show |sgn v| = 1 by cases v <;> norm_num [sgn], one_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      have hfeq : univ.filter (fun k : Fin s => k.val < n + 1) =
          univ.filter (fun k : Fin s => k.val ≤ n) := by
        ext k; simp
      rw [hfeq]
      apply sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_pos (hWpos k.val)]
      exact mul_le_mul (hWmono (mem_filter.mp hk).2) (hBle k x) (abs_nonneg _) (hWpos n).le
    have hWge : (1 + W n * ∑ k ∈ univ.filter (fun k : Fin s => k.val ≤ n), B k) / δ m ≤ W (n + 1) := by
      have hm_eq : (⟨n + 1, by omega⟩ : Fin s) = m := Fin.ext hmval.symm
      simp only [W, dite_eq_left (show n + 1 < s by omega), hm_eq]
      exact le_max_right _ _
    have hmain : 1 + W n * ∑ k ∈ univ.filter (fun k : Fin s => k.val ≤ n), B k ≤
        W (n + 1) * (sgn v * term m x) := by
      have h1 := (div_le_iff₀ (hδpos m)).mp hWge
      exact h1.trans (mul_le_mul_of_nonneg_left hself (hWpos (n + 1)).le)
    rw [← mul_assoc, mul_comm (sgn v) (W (n + 1)), mul_assoc]
    linarith [(abs_le.mp hdom).1]

/-- Combined heterogeneous upper bound: `sdeg ≤ min K (max_k (d_k + 2 * k))`. -/
theorem sharedPool_upper {s : ℕ} (o : S → Promise (Cube G)) (e : Fin s ≃ S) :
    sdeg (ordinary _) (sharedPool (A := A) o) ≤
      min (Fintype.card G) (univ.sup (fun k : Fin s => sdeg (ordinary G) (o (e k)) + 2 * k.val)) :=
  le_min (sharedPool_le_groups o) (sharedPool_le_heterogeneous o e)

/-- Homogeneous upper bound: if every slot has orientation degree `≤ d`, then
    `sdeg (sharedPool o) ≤ min K (d + 2 * (s - 1))`. -/
theorem sharedPool_upper_homogeneous (o : S → Promise (Cube G)) {d : ℕ}
    (hd : ∀ i : S, sdeg (ordinary G) (o i) ≤ d) :
    sdeg (ordinary _) (sharedPool (A := A) o) ≤
      min (Fintype.card G) (d + 2 * (Fintype.card S - 1)) := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine (sharedPool_upper o e).trans (min_le_min_left _ ?_)
  apply Finset.sup_le
  intro k _
  have := hd (e k)
  omega

/-! ### Explicit degree-one counterexample (`d = 1`, `b = 1`) -/

/-- Antipodal 2-word orientation on `Cube G`: all-true ↦ true, all-false ↦ false. -/
def antipodalPos : Promise (Cube G) := fun y =>
  if y = (fun _ => true) then some true
  else if y = (fun _ => false) then some false
  else none

/-- Opposite antipodal orientation on `Cube G`: all-true ↦ false, all-false ↦ true. -/
def antipodalNeg : Promise (Cube G) := fun y =>
  if y = (fun _ => true) then some false
  else if y = (fun _ => false) then some true
  else none

theorem sdeg_antipodalPos [Nonempty G] : sdeg (ordinary G) (antipodalPos (G := G)) = 1 := by
  let g₀ : G := Classical.choice ‹Nonempty G›
  apply le_antisymm
  · apply sdeg_le (Deg.var (x := (ordinary G).coord) g₀)
    intro y v hv
    unfold antipodalPos at hv
    split at hv
    · next h => cases hv; subst h; norm_num [Bits.coord, ordinary, bit, sgn]
    · split at hv
      · next h => cases hv; subst h; norm_num [Bits.coord, ordinary, bit, sgn]
      · contradiction
  · by_contra! hlt
    have hz : sdeg (ordinary G) (antipodalPos (G := G)) = 0 := by omega
    obtain ⟨p, dp, sign⟩ := sign_spec (antipodalPos (G := G))
    rw [hz] at dp
    have hconst : ∀ y : Cube G, p y = p (fun _ => false) := by
      have hrec : ∀ {n : ℕ} {f : Cube G → ℝ}, Deg (ordinary G).coord n f → n = 0 →
          ∀ y, f y = f (fun _ => false) := by
        intro n f hf
        induction hf with
        | const c => intro _ _; rfl
        | var _ => intro h; omega
        | add _ _ ih1 ih2 => intro hn y; dsimp only; rw [ih1 hn y, ih2 hn y]
        | mul _ _ ih1 ih2 =>
          intro hn y; dsimp only
          rw [ih1 (by omega) y, ih2 (by omega) y]
        | mono _ hle ih => intro hn; exact ih (by omega)
      exact hrec dp rfl
    have ht := sign (fun _ => true) true (by simp [antipodalPos])
    have hf := sign (fun _ => false) false (by
      have hne : (fun _ : G => false) ≠ (fun _ : G => true) := fun eq =>
        Bool.false_ne_true (congrFun eq g₀)
      simp [antipodalPos, hne])
    rw [hconst (fun _ => true)] at ht
    norm_num [sgn] at ht hf
    linarith

theorem sdeg_antipodalNeg [Nonempty G] : sdeg (ordinary G) (antipodalNeg (G := G)) = 1 := by
  let g₀ : G := Classical.choice ‹Nonempty G›
  apply le_antisymm
  · apply sdeg_le (Deg.var (x := (ordinary G).coord) g₀).neg
    intro y v hv
    unfold antipodalNeg at hv
    split at hv
    · next h => cases hv; subst h; norm_num [Bits.coord, ordinary, bit, sgn]
    · split at hv
      · next h => cases hv; subst h; norm_num [Bits.coord, ordinary, bit, sgn]
      · contradiction
  · by_contra! hlt
    have hz : sdeg (ordinary G) (antipodalNeg (G := G)) = 0 := by omega
    obtain ⟨p, dp, sign⟩ := sign_spec (antipodalNeg (G := G))
    rw [hz] at dp
    have hconst : ∀ y : Cube G, p y = p (fun _ => false) := by
      have hrec : ∀ {n : ℕ} {f : Cube G → ℝ}, Deg (ordinary G).coord n f → n = 0 →
          ∀ y, f y = f (fun _ => false) := by
        intro n f hf
        induction hf with
        | const c => intro _ _; rfl
        | var _ => intro h; omega
        | add _ _ ih1 ih2 => intro hn y; dsimp only; rw [ih1 hn y, ih2 hn y]
        | mul _ _ ih1 ih2 =>
          intro hn y; dsimp only
          rw [ih1 (by omega) y, ih2 (by omega) y]
        | mono _ hle ih => intro hn; exact ih (by omega)
      exact hrec dp rfl
    have ht := sign (fun _ => true) false (by simp [antipodalNeg])
    have hf := sign (fun _ => false) true (by
      have hne : (fun _ : G => false) ≠ (fun _ : G => true) := fun eq =>
        Bool.false_ne_true (congrFun eq g₀)
      simp [antipodalNeg, hne])
    rw [hconst (fun _ => true)] at ht
    norm_num [sgn] at ht hf
    linarith

/-- Explicit degree-one counterexample at `b = 1` (`A = Unit`): two slots with antipodal
    degree-1 orientations admit a strict sign polynomial of degree `2` for all `K ≥ 1`
    (so for `K ≥ 3`, `sdeg ≤ 2 < 3 = min K (1 + 2 * (2 - 1))`). -/
theorem counterexample_d1 :
    sdeg (ordinary _) (sharedPool (S := Fin 2) (G := G) (A := Unit)
      ![antipodalPos, antipodalNeg]) ≤ 2 := by
  let K : ℝ := (Fintype.card G : ℝ)
  let Upos (r : Row G (Bool × Unit)) : ℝ := ∑ g : G, if r (g, (true, ())) then (1 : ℝ) else 0
  let Uneg (r : Row G (Bool × Unit)) : ℝ := ∑ g : G, if r (g, (false, ())) then (1 : ℝ) else 0
  let F (r : Row G (Bool × Unit)) : ℝ := (K - Uneg r)^2 - (K - Upos r)^2
  have hFdeg (s : Fin 2) :
      Deg (ordinary (Fin 2 × G × (Bool × Unit))).coord 2 (fun x => F (atSlot x s)) := by
    unfold F Upos Uneg atSlot
    apply Deg.sub
    · exact ((Deg.constant K).sub (Deg.sum univ _ fun g _ =>
        affine_bool (fun b => if b then (1 : ℝ) else 0) (s, g, (false, ())))).pow 2
    · exact ((Deg.constant K).sub (Deg.sum univ _ fun g _ =>
        affine_bool (fun b => if b then (1 : ℝ) else 0) (s, g, (true, ())))).pow 2
  apply sdeg_le ((hFdeg 0).sub (hFdeg 1))
  intro x v hv
  obtain ⟨i, y, z, hw, hd, ho⟩ := sharedPool_iff.mp hv
  have hUpos_true (z : G → Unit) : Upos (labeledWord (fun _ => true) z) = K := by
    unfold Upos K
    simp [labeledWord, single]
  have hUneg_true (z : G → Unit) : Uneg (labeledWord (fun _ => true) z) = 0 := by
    unfold Uneg
    simp [labeledWord, single]
  have hUpos_false (z : G → Unit) : Upos (labeledWord (fun _ => false) z) = 0 := by
    unfold Upos
    simp [labeledWord, single]
  have hUneg_false (z : G → Unit) : Uneg (labeledWord (fun _ => false) z) = K := by
    unfold Uneg K
    simp [labeledWord, single]
  have hdead_bound (r : Row G (Bool × Unit)) (hr : dead r) : |F r| ≤ K^2 - 1 := by
    obtain ⟨g₀, hg₀⟩ := hr
    have hpos_nn : 0 ≤ Upos r := sum_nonneg fun _ _ => by split <;> norm_num
    have hneg_nn : 0 ≤ Uneg r := sum_nonneg fun _ _ => by split <;> norm_num
    have hpos_le : Upos r ≤ K - 1 := by
      unfold Upos K
      have h0 : (if r (g₀, (true, ())) then (1 : ℝ) else 0) = 0 := by simp [hg₀ (true, ())]
      rw [← sum_erase_add _ _ (mem_univ g₀), h0, add_zero]
      calc
        _ ≤ ∑ _g ∈ univ.erase g₀, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
        _ = ((univ.erase g₀).card : ℝ) := by simp
        _ = (Fintype.card G : ℝ) - 1 := by
          rw [card_erase_of_mem (mem_univ g₀), card_univ,
            Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨g₀⟩), Nat.cast_one]
    have hneg_le : Uneg r ≤ K - 1 := by
      unfold Uneg K
      have h0 : (if r (g₀, (false, ())) then (1 : ℝ) else 0) = 0 := by simp [hg₀ (false, ())]
      rw [← sum_erase_add _ _ (mem_univ g₀), h0, add_zero]
      calc
        _ ≤ ∑ _g ∈ univ.erase g₀, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
        _ = ((univ.erase g₀).card : ℝ) := by simp
        _ = (Fintype.card G : ℝ) - 1 := by
          rw [card_erase_of_mem (mem_univ g₀), card_univ,
            Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨g₀⟩), Nat.cast_one]
    have h1 : 1 ≤ (K - Upos r)^2 := by nlinarith
    have h2 : (K - Upos r)^2 ≤ K^2 := by nlinarith
    have h3 : 1 ≤ (K - Uneg r)^2 := by nlinarith
    have h4 : (K - Uneg r)^2 ≤ K^2 := by nlinarith
    unfold F; rw [abs_le]; constructor <;> linarith
  fin_cases i
  · -- Slot 0 is live, slot 1 is dead
    have hb := abs_le.mp (hdead_bound (atSlot x 1) (hd 1 (by decide)))
    change atSlot x 0 = labeledWord y z at hw
    change antipodalPos y = some v at ho
    unfold antipodalPos at ho
    split at ho
    · next hy =>
      cases ho; subst hy
      have hF0 : F (atSlot x 0) = K^2 := by
        rw [hw]; unfold F; rw [hUpos_true, hUneg_true]; ring
      change 0 < sgn true * (F (atSlot x 0) - F (atSlot x 1))
      rw [hF0]; norm_num [sgn]; linarith
    · split at ho
      · next hy =>
        cases ho; subst hy
        have hF0 : F (atSlot x 0) = -K^2 := by
          rw [hw]; unfold F; rw [hUpos_false, hUneg_false]; ring
        change 0 < sgn false * (F (atSlot x 0) - F (atSlot x 1))
        rw [hF0]; norm_num [sgn]; linarith
      · contradiction
  · -- Slot 1 is live, slot 0 is dead
    have hb := abs_le.mp (hdead_bound (atSlot x 0) (hd 0 (by decide)))
    change atSlot x 1 = labeledWord y z at hw
    change antipodalNeg y = some v at ho
    unfold antipodalNeg at ho
    split at ho
    · next hy =>
      cases ho; subst hy
      have hF1 : F (atSlot x 1) = K^2 := by
        rw [hw]; unfold F; rw [hUpos_true, hUneg_true]; ring
      change 0 < sgn false * (F (atSlot x 0) - F (atSlot x 1))
      rw [hF1]; norm_num [sgn]; linarith
    · split at ho
      · next hy =>
        cases ho; subst hy
        have hF1 : F (atSlot x 1) = -K^2 := by
          rw [hw]; unfold F; rw [hUpos_false, hUneg_false]; ring
        change 0 < sgn true * (F (atSlot x 0) - F (atSlot x 1))
        rw [hF1]; norm_num [sgn]; linarith
      · contradiction

/-! ### Moment-matching distributions and scaled conditioned clouds -/

/-- Dual moment-matching probability distributions for an orientation of sign degree `≥ d ≥ 1`. -/
theorem dual_pair {o : Promise (Cube G)} {d : ℕ} (hd : 1 ≤ d) (hdeg : d ≤ sdeg (ordinary G) o) :
    ∃ νp νm : Cube G → ℝ,
      (∑ y, νp y = 1) ∧ (∀ y, 0 ≤ νp y) ∧ (∀ y, νp y ≠ 0 → o y = some true) ∧
      (∑ y, νm y = 1) ∧ (∀ y, 0 ≤ νm y) ∧ (∀ y, νm y ≠ 0 → o y = some false) ∧
      (∀ q : Cube G → ℝ, Deg (ordinary G).coord (d - 1) q → ∑ y, νp y * q y = ∑ y, νm y * q y) := by
  have hno : ∀ p, Deg (ordinary G).coord (d - 1) p → ¬ ∀ y v, o y = some v → 0 < sgn v * p y := by
    intro p dp hsign
    have := sdeg_le dp hsign
    omega
  obtain ⟨ψ, hoff, hsign, horth, hpos⟩ := sign_dual (x := (ordinary G).coord) o hno
  let wp (y : Cube G) : ℝ := max (ψ y) 0
  let wm (y : Cube G) : ℝ := max (-ψ y) 0
  have hdiff (y : Cube G) : wp y - wm y = ψ y := by
    unfold wp wm
    rcases le_total 0 (ψ y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsum_zero : ∑ y, ψ y = 0 := by
    simpa using horth (fun _ => 1) (Deg.constant 1)
  have heq_mass : ∑ y, wp y = ∑ y, wm y := by
    have : ∑ y, (wp y - wm y) = 0 := by
      rw [sum_congr rfl (fun y _ => hdiff y), hsum_zero]
    rw [sum_sub_distrib] at this
    linarith
  have hlab_eq (y : Cube G) : ψ y * label o y = wp y + wm y := by
    rcases signs o y with h0 | h1 | hm1
    · simp [wp, wm, hoff y h0]
    · have hnn : 0 ≤ ψ y := by have := hsign y; rw [h1, one_mul] at this; exact this
      rw [h1, mul_one]; unfold wp wm
      rw [max_eq_left hnn, max_eq_right (by linarith), add_zero]
    · have hnp : ψ y ≤ 0 := by have := hsign y; rw [hm1] at this; linarith
      rw [hm1]; unfold wp wm
      rw [max_eq_right hnp, max_eq_left (by linarith)]; ring
  let Z : ℝ := ∑ y, wp y
  have hZpos : 0 < Z := by
    have : ∑ y, ψ y * label o y = 2 * Z := by
      rw [sum_congr rfl (fun y _ => hlab_eq y), sum_add_distrib]
      change Z + ∑ y, wm y = 2 * Z
      rw [← heq_mass]; ring
    linarith
  refine ⟨fun y => wp y / Z, fun y => wm y / Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sum_div, div_self hZpos.ne']
  · intro y; exact div_nonneg (le_max_right _ _) hZpos.le
  · intro y hy
    have hwp : 0 < wp y := lt_of_le_of_ne (le_max_right _ _) (fun e => hy (by simp [← e]))
    have hψ : 0 < ψ y := by
      unfold wp at hwp
      by_contra! hle
      rw [max_eq_right hle] at hwp
      exact lt_irrefl 0 hwp
    have hnn := hsign y
    rcases h : o y with _ | v
    · exfalso; have h0 : label o y = 0 := by simp [label, h]
      exact hψ.ne' (hoff y h0)
    · cases v with
      | true => rfl
      | false =>
        exfalso
        have hm1 : label o y = -1 := by simp [label, h, sgn]
        rw [hm1] at hnn; linarith
  · rw [← sum_div, ← heq_mass, div_self hZpos.ne']
  · intro y; exact div_nonneg (le_max_right _ _) hZpos.le
  · intro y hy
    have hwm : 0 < wm y := lt_of_le_of_ne (le_max_right _ _) (fun e => hy (by simp [← e]))
    have hψ : ψ y < 0 := by
      unfold wm at hwm
      by_contra! hge
      rw [max_eq_right (by linarith)] at hwm
      exact lt_irrefl 0 hwm
    have hnn := hsign y
    rcases h : o y with _ | v
    · exfalso; have h0 : label o y = 0 := by simp [label, h]
      exact hψ.ne (hoff y h0)
    · cases v with
      | false => rfl
      | true =>
        exfalso
        have h1 : label o y = 1 := by simp [label, h, sgn]
        rw [h1] at hnn; linarith
  · intro q dq
    have hsub : ∑ y, (wp y / Z * q y - wm y / Z * q y) = 0 := by
      calc
        _ = (1 / Z) * ∑ y, ψ y * q y := by
          rw [mul_sum]
          apply sum_congr rfl; intro y _
          rw [← hdiff y]; ring
        _ = 0 := by rw [horth q dq, mul_zero]
    rw [sum_sub_distrib] at hsub
    linarith

/-- Condition a row `r : Row G A` on a label vector `y : Cube G` by placing `r` in the
    `y g` half and setting the opposite half `!y g` to `false`. -/
def embedRow (y : Cube G) (r : Row G A) : Row G (Bool × A) :=
  fun k => if k.2.1 = y k.1 then r (k.1, k.2.2) else false

omit [Fintype G] [Fintype A] in
theorem embedRow_single (y : Cube G) (z : G → A) :
    embedRow y (single z) = labeledWord y z := by
  funext ⟨g, ⟨c, a⟩⟩
  by_cases hc : c = y g
  · subst hc; simp [embedRow, labeledWord, single]
  · simp [embedRow, labeledWord, single, hc]

omit [Fintype G] [Fintype A] in
theorem embedRow_dead (y : Cube G) {r : Row G A} (hr : dead r) :
    dead (embedRow y r) := by
  obtain ⟨g, hg⟩ := hr
  refine ⟨g, fun ⟨c, a⟩ => ?_⟩
  by_cases hc : c = y g
  · simp [embedRow, hc, hg a]
  · simp [embedRow, hc]

/-- Scaled broken-slot group law: puts mass `1 - c / (b * p)` on the empty group
    and `c / (b * p)` on i.i.d. `coin p`. -/
def lawC (c p : ℝ) (x : Cube A) : ℝ :=
  (1 - c / ((Fintype.card A : ℝ) * p)) * (if x = (fun _ => false) then 1 else 0) +
  (c / ((Fintype.card A : ℝ) * p)) * (∏ a, coin p (x a))

private theorem lawC_sum (c p : ℝ) (f : Cube A → ℝ) :
    ∑ x, lawC c p x * f x = (1 - c / ((Fintype.card A : ℝ) * p)) * f (fun _ => false) +
      (c / ((Fintype.card A : ℝ) * p)) * (∑ x, (∏ a, coin p (x a)) * f x) := by
  simp only [lawC, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp

private theorem lawC_mass (c p : ℝ) : ∑ x : Cube A, lawC c p x = 1 := by
  have total : ∑ x : Cube A, ∏ a, coin p (x a) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun _ b => coin p b)]
    apply prod_eq_one; intro a _; simp [coin]
  simpa only [mul_one, total, sub_add_cancel] using lawC_sum c p (fun _ : Cube A => 1)

private theorem lawC_atom {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (one : p ≤ 1)
    (room : 2 * c ≤ (Fintype.card A : ℝ) * p) :
    (∀ x : Cube A, 0 ≤ lawC c p x) ∧ 1 / 2 ≤ lawC c p (fun _ : A => false) := by
  have bpos : 0 ≤ (Fintype.card A : ℝ) * p := by positivity
  have hhalf : c / ((Fintype.card A : ℝ) * p) ≤ 1 / 2 := by
    by_cases hz : (Fintype.card A : ℝ) * p = 0
    · rw [hz, div_zero]; norm_num
    · rw [div_le_iff₀ (lt_of_le_of_ne bpos (Ne.symm hz))]; linarith
  have hnn : 0 ≤ c / ((Fintype.card A : ℝ) * p) := div_nonneg hc bpos
  have tail (x : Cube A) : 0 ≤ (c / ((Fintype.card A : ℝ) * p)) * (∏ a, coin p (x a)) := by
    apply mul_nonneg hnn
    apply prod_nonneg; intro a _; unfold coin; split <;> linarith
  constructor
  · intro x; apply add_nonneg _ (tail x)
    exact mul_nonneg (by linarith) (by split <;> norm_num)
  · unfold lawC; rw [ite_eq_left rfl, mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (tail _)

private def indA (a : A) (x : Cube A) : ℝ := if x a then 1 else 0
private def monA (s : Finset A) (x : Cube A) : ℝ := ∏ a ∈ s, indA a x

private theorem coin_monA (s : Finset A) (p : ℝ) :
    ∑ x : Cube A, (∏ a, coin p (x a)) * monA s x = p ^ s.card := by
  let W := fun (a : A) (b : Bool) => coin p b * (if a ∈ s then if b then 1 else 0 else 1)
  have e (a : A) : ∑ b, W a b = if a ∈ s then p else 1 := by
    by_cases h : a ∈ s <;> simp [W, coin, h]
  calc
    _ = ∑ x : Cube A, ∏ a, W a (x a) := by
      apply sum_congr rfl; intro x _
      simp only [W, prod_mul_distrib, ← prod_filter, monA, indA]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Bool) W]
      simp only [e, ← prod_filter]
      simp

private theorem lawC_monA [Nonempty A] (s : Finset A) {c p : ℝ} (hp : 0 < p) :
    ∑ x : Cube A, lawC c p x * monA s x =
      if s = ∅ then 1 else (c / (Fintype.card A : ℝ)) * p ^ (s.card - 1) := by
  by_cases hs : s = ∅
  · subst hs; simp [monA, lawC_mass]
  · rw [ite_eq_right hs, lawC_sum, coin_monA]
    obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr hs
    have h0 : monA s (fun _ => false) = 0 := prod_eq_zero ha₀ (by simp [indA])
    rw [h0, mul_zero, zero_add]
    have hcard : 1 ≤ s.card := card_pos.mpr ⟨a₀, ha₀⟩
    have hb : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hp' : p ^ s.card = p * p ^ (s.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hcard]
    rw [hp']
    field_simp

/-- Bivariate scaled-cloud representation of a row polynomial of degree `n`:
    sums of `g y * c^k * t^j` with `Deg (ordinary G).coord k g`, `k + j ≤ n`, `j ≤ n - 1`. -/
inductive Scaled (G : Type) [Fintype G] (n : ℕ) : (Cube G → ℝ → ℝ → ℝ) → Prop where
  | term (k j : ℕ) (g : Cube G → ℝ) (hg : Deg (ordinary G).coord k g)
      (tot : k + j ≤ n) (tbound : j ≤ n - 1) :
      Scaled G n (fun y c t => g y * c^k * t^j)
  | add {U V} : Scaled G n U → Scaled G n V → Scaled G n (fun y c t => U y c t + V y c t)

private theorem Scaled.mono {n m : ℕ} {U : Cube G → ℝ → ℝ → ℝ} (h : Scaled G n U) (hle : n ≤ m) :
    Scaled G m U := by
  induction h with
  | term k j g hg tot tb => exact Scaled.term k j g hg (tot.trans hle) (tb.trans (by omega))
  | add _ _ ih1 ih2 => exact ih1.add ih2

private theorem Scaled.smul {n : ℕ} {U : Cube G → ℝ → ℝ → ℝ} (a : ℝ) (h : Scaled G n U) :
    Scaled G n (fun y c t => a * U y c t) := by
  induction h with
  | term k j g hg tot tb =>
    convert Scaled.term k j (fun y => a * g y) (hg.smul a) tot tb using 1
    funext y c t; ring
  | add _ _ ih1 ih2 =>
    convert ih1.add ih2 using 1
    funext y c t; ring

private theorem Scaled.mul {n₁ n₂ : ℕ} {U V : Cube G → ℝ → ℝ → ℝ}
    (h1 : Scaled G n₁ U) (h2 : Scaled G n₂ V) :
    Scaled G (n₁ + n₂) (fun y c t => U y c t * V y c t) := by
  induction h1 with
  | add _ _ ih1 ih2 =>
    convert ih1.add ih2 using 1
    funext y c t; ring
  | term k₁ j₁ g₁ hg₁ tot₁ tb₁ =>
    induction h2 with
    | add _ _ jh1 jh2 =>
      convert jh1.add jh2 using 1
      funext y c t; ring
    | term k₂ j₂ g₂ hg₂ tot₂ tb₂ =>
      have hterm := Scaled.term (G := G) (n := n₁ + n₂) (k₁ + k₂) (j₁ + j₂)
        (fun y => g₁ y * g₂ y) (hg₁.mul hg₂) (by omega) (by omega)
      convert hterm using 1
      funext y c t; rw [pow_add, pow_add]; ring

private theorem Scaled.prod {I : Type} (s : Finset I) (n : I → ℕ)
    (U : I → Cube G → ℝ → ℝ → ℝ) (hU : ∀ i ∈ s, Scaled G (n i) (U i)) :
    Scaled G (∑ i ∈ s, n i) (fun y c t => ∏ i ∈ s, U i y c t) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using Scaled.term (G := G) (n := 0) 0 0 (fun _ => 1) (Deg.constant 1) le_rfl le_rfl
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h1 := hU i (mem_insert_self i s)
    have h2 := ih (fun j hj => hU j (mem_insert_of_mem hj))
    convert h1.mul h2 using 1
    funext y c t; rw [prod_insert hi]

/-- Group-level scaled-cloud expansion for a single group `g : G`. -/
private theorem group_scaled_line [Nonempty A] (g : G) {n : ℕ} {f : Cube (Bool × A) → ℝ}
    (deg : Deg (ordinary (Bool × A)).coord n f) :
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = ∑ a : A, uni A * f (fun ca => decide (ca = (y g, a)))) ∧
      (∀ y c p, 0 < p → H y c p = ∑ x : Cube A, lawC c p x *
        f (fun ca => if ca.1 = y g then x ca.2 else false)) := by
  let indBA (ca : Bool × A) (x : Cube (Bool × A)) : ℝ := if x ca then 1 else 0
  let monBA (s : Finset (Bool × A)) (x : Cube (Bool × A)) : ℝ := ∏ ca ∈ s, indBA ca x
  have base (ca : Bool × A) : Deg indBA 1 (fun x => (ordinary (Bool × A)).coord ca (id x)) := by
    convert ((Deg.var (x := indBA) ca).smul 2).sub (Deg.constant 1) using 1
    funext x; change sgn (x ca) = 2 * indBA ca x - 1
    cases h : x ca <;> norm_num [indBA, sgn, h]
  have b : Deg indBA n f := by simpa using deg.subst id base
  let Good (d : ℕ) (h : Cube (Bool × A) → ℝ) : Prop :=
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G d H ∧
      (∀ y, H y 1 0 = ∑ a : A, uni A * h (fun ca => decide (ca = (y g, a)))) ∧
      (∀ y c p, 0 < p → H y c p = ∑ x : Cube A, lawC c p x *
        h (fun ca => if ca.1 = y g then x ca.2 else false))
  have mon_good (α : ℝ) (s : Finset (Bool × A)) :
      Good s.card (fun x => α * monBA s x) := by
    by_cases hs : s = ∅
    · subst hs
      refine ⟨fun _ _ _ => α, ?_, ?_, ?_⟩
      · simpa using Scaled.term (G := G) (n := 0) 0 0 (fun _ => α) (Deg.constant α) le_rfl le_rfl
      · intro y
        simp only [monBA, prod_empty, mul_one]
        rw [← sum_mul, uniform, one_mul]
      · intro y c p _
        simp only [monBA, prod_empty, mul_one]
        rw [← sum_mul, lawC_mass, one_mul]
    · -- Nonempty `s`: either all elements have `true`, all have `false`, or mixed (zero!).
      by_cases hT : ∀ ca ∈ s, ca.1 = true
      · let sA : Finset A := s.image Prod.snd
        have hcard : sA.card = s.card := by
          apply card_image_of_injOn
          intro u hu v hv heq
          exact Prod.ext ((hT u hu).trans (hT v hv).symm) heq
        have hsA : sA ≠ ∅ := by
          intro e; exact hs (Finset.image_eq_empty.mp e)
        let gfun (y : Cube G) : ℝ := α * uni A * (if y g then 1 else 0)
        have hgfun : Deg (ordinary G).coord 1 gfun := by
          unfold gfun
          have h1 := affine_bool (fun b => if b then (1 : ℝ) else 0) g
          exact h1.smul (α * uni A)
        refine ⟨fun y c t => gfun y * c ^ 1 * t ^ (s.card - 1), ?_, ?_, ?_⟩
        · exact Scaled.term 1 (s.card - 1) gfun hgfun
            (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega) le_rfl
        · intro y
          have h1 : (∑ a : A, uni A * (α * monBA s (fun ca => decide (ca = (y g, a))))) =
              gfun y * 1 ^ 1 * (0 : ℝ) ^ (s.card - 1) := by
            cases hy : y g with
            | false =>
              obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
              have hzero (a : A) : monBA s (fun ca => decide (ca = (false, a))) = 0 :=
                prod_eq_zero hca₀ (by
                  have hne : ca₀ ≠ (false, a) := fun e => by
                    have := hT ca₀ hca₀; rw [e] at this; exact Bool.false_ne_true this
                  simp [indBA, hne])
              simp [gfun, hy, hzero]
            | true =>
              by_cases h1c : s.card = 1
              · obtain ⟨⟨b₀, a₀⟩, hmem⟩ := Finset.card_eq_one.mp h1c
                have hb₀ : b₀ = true := hT (b₀, a₀) (by rw [hmem]; simp)
                subst hb₀
                rw [h1c, Nat.sub_self, pow_zero, pow_one, mul_one, sum_eq_single a₀]
                · simp [gfun, hy, hmem, monBA, indBA]; ring
                · intro a _ hne; simp [hmem, monBA, indBA, Ne.symm hne]
                · intro h; exact absurd (mem_univ _) h
              · have hge2 : 1 < s.card := by
                  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega
                rw [zero_pow (by omega), mul_zero]
                apply sum_eq_zero; intro a _
                have hzero : monBA s (fun ca => decide (ca = (true, a))) = 0 := by
                  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
                  by_cases h1 : u = (true, a)
                  · exact prod_eq_zero hv (by
                      have hne : v ≠ (true, a) := fun e => huv (h1.trans e.symm)
                      simp [indBA, hne])
                  · exact prod_eq_zero hu (by simp [indBA, h1])
                rw [hzero, mul_zero, mul_zero]
          exact h1.symm
        · intro y c p hp
          cases hy : y g with
          | false =>
            obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
            have hzero (x : Cube A) :
                monBA s (fun ca => if ca.1 = false then x ca.2 else false) = 0 :=
              prod_eq_zero hca₀ (by simp [indBA, hT ca₀ hca₀])
            simp only [gfun, hy, Bool.false_eq_true, ite_false, mul_zero, zero_mul]
            symm; apply sum_eq_zero; intro x _
            rw [hzero x, mul_zero, mul_zero]
          | true =>
            have hmon (x : Cube A) :
                monBA s (fun ca => if ca.1 = true then x ca.2 else false) = monA sA x := by
              unfold monBA monA sA
              rw [prod_image (fun u hu v hv heq =>
                Prod.ext ((hT u hu).trans (hT v hv).symm) heq)]
              apply prod_congr rfl; intro ca hca
              simp [indBA, indA, hT ca hca]
            simp only [hmon, ← mul_assoc]
            have hcomm : ∀ x : Cube A, lawC c p x * α * monA sA x =
                α * (lawC c p x * monA sA x) := fun _ => by ring
            simp only [hcomm, ← mul_sum, lawC_monA sA hp, ite_eq_right hsA, hcard]
            unfold gfun uni; simp [hy]; ring
      · by_cases hF : ∀ ca ∈ s, ca.1 = false
        · let sA : Finset A := s.image Prod.snd
          have hcard : sA.card = s.card := by
            apply card_image_of_injOn
            intro u hu v hv heq
            exact Prod.ext ((hF u hu).trans (hF v hv).symm) heq
          have hsA : sA ≠ ∅ := by
            intro e; exact hs (Finset.image_eq_empty.mp e)
          let gfun (y : Cube G) : ℝ := α * uni A * (if y g then 0 else 1)
          have hgfun : Deg (ordinary G).coord 1 gfun := by
            unfold gfun
            have h1 := affine_bool (fun b => if b then (0 : ℝ) else 1) g
            exact h1.smul (α * uni A)
          refine ⟨fun y c t => gfun y * c ^ 1 * t ^ (s.card - 1), ?_, ?_, ?_⟩
          · exact Scaled.term 1 (s.card - 1) gfun hgfun
              (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega) le_rfl
          · intro y
            have h1 : (∑ a : A, uni A * (α * monBA s (fun ca => decide (ca = (y g, a))))) =
                gfun y * 1 ^ 1 * (0 : ℝ) ^ (s.card - 1) := by
              cases hy : y g with
              | true =>
                obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
                have hzero (a : A) : monBA s (fun ca => decide (ca = (true, a))) = 0 :=
                  prod_eq_zero hca₀ (by
                    have hne : ca₀ ≠ (true, a) := fun e => by
                      have := hF ca₀ hca₀; rw [e] at this; exact Bool.false_ne_true this.symm
                    simp [indBA, hne])
                simp [gfun, hy, hzero]
              | false =>
                by_cases h1c : s.card = 1
                · obtain ⟨⟨b₀, a₀⟩, hmem⟩ := Finset.card_eq_one.mp h1c
                  have hb₀ : b₀ = false := hF (b₀, a₀) (by rw [hmem]; simp)
                  subst hb₀
                  rw [h1c, Nat.sub_self, pow_zero, pow_one, mul_one, sum_eq_single a₀]
                  · simp [gfun, hy, hmem, monBA, indBA]; ring
                  · intro a _ hne; simp [hmem, monBA, indBA, Ne.symm hne]
                  · intro h; exact absurd (mem_univ _) h
                · have hge2 : 1 < s.card := by
                    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega
                  rw [zero_pow (by omega), mul_zero]
                  apply sum_eq_zero; intro a _
                  have hzero : monBA s (fun ca => decide (ca = (false, a))) = 0 := by
                    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
                    by_cases h1 : u = (false, a)
                    · exact prod_eq_zero hv (by
                        have hne : v ≠ (false, a) := fun e => huv (h1.trans e.symm)
                        simp [indBA, hne])
                    · exact prod_eq_zero hu (by simp [indBA, h1])
                  rw [hzero, mul_zero, mul_zero]
            exact h1.symm
          · intro y c p hp
            cases hy : y g with
            | true =>
              obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
              have hzero (x : Cube A) :
                  monBA s (fun ca => if ca.1 = true then x ca.2 else false) = 0 :=
                prod_eq_zero hca₀ (by simp [indBA, hF ca₀ hca₀])
              simp only [gfun, hy, ite_true, mul_zero, zero_mul]
              symm; apply sum_eq_zero; intro x _
              rw [hzero x, mul_zero, mul_zero]
            | false =>
              have hmon (x : Cube A) :
                  monBA s (fun ca => if ca.1 = false then x ca.2 else false) = monA sA x := by
                unfold monBA monA sA
                rw [prod_image (fun u hu v hv heq =>
                  Prod.ext ((hF u hu).trans (hF v hv).symm) heq)]
                apply prod_congr rfl; intro ca hca
                simp [indBA, indA, hF ca hca]
              simp only [hmon, ← mul_assoc]
              have hcomm : ∀ x : Cube A, lawC c p x * α * monA sA x =
                  α * (lawC c p x * monA sA x) := fun _ => by ring
              simp only [hcomm, ← mul_sum, lawC_monA sA hp, ite_eq_right hsA, hcard]
              unfold gfun uni; simp [hy]; ring
        · -- Mixed `true` and `false` in `s`: identically zero!
          push Not at hT hF
          obtain ⟨u, hu, huF⟩ := hT
          obtain ⟨v, hv, hvT⟩ := hF
          refine ⟨fun _ _ _ => 0, ?_, ?_, ?_⟩
          · simpa using Scaled.term (G := G) (n := s.card) 0 0 (fun _ => 0)
              (Deg.constant 0) (Nat.zero_le _) (Nat.zero_le _)
          · intro y
            symm; apply sum_eq_zero; intro a _
            have hz : monBA s (fun ca => decide (ca = (y g, a))) = 0 := by
              cases hy : y g with
              | true =>
                have hne : u ≠ (true, a) := fun e => huF (by rw [e])
                exact prod_eq_zero hu (by simp [indBA, hne])
              | false =>
                have hne : v ≠ (false, a) := fun e => hvT (by rw [e])
                exact prod_eq_zero hv (by simp [indBA, hne])
            dsimp only; rw [hz, mul_zero, mul_zero]
          · intro y c p _
            symm; apply sum_eq_zero; intro x _
            have hz : monBA s (fun ca => if ca.1 = y g then x ca.2 else false) = 0 := by
              cases hy : y g with
              | true => exact prod_eq_zero hu (by simp [indBA, huF])
              | false => exact prod_eq_zero hv (by simp [indBA, hvT])
            dsimp only; rw [hz, mul_zero, mul_zero]
  have hmon_insert (s : Finset (Bool × A)) (ca : Bool × A) (x : Cube (Bool × A)) :
      monBA (insert ca s) x = indBA ca x * monBA s x := by
    by_cases h : ca ∈ s
    · rw [insert_eq_of_mem h]
      by_cases e : x ca = true
      · simp [indBA, e]
      · have z : monBA s x = 0 := prod_eq_zero h (by simp [indBA, e])
        rw [z, mul_zero]
    · exact prod_insert h
  let P (m : ℕ) (h : Cube (Bool × A) → ℝ) : Prop :=
    ∀ s : Finset (Bool × A), Good (m + s.card) (fun x => h x * monBA s x)
  have hk : P n f := by
    apply b.by_var P
    · intro α s; rw [zero_add]; exact mon_good α s
    · intro m u v hu hv s
      obtain ⟨Hu, hSu, hzu, heu⟩ := hu s
      obtain ⟨Hv, hSv, hzv, hev⟩ := hv s
      refine ⟨fun y c t => Hu y c t + Hv y c t, hSu.add hSv, ?_, ?_⟩
      · intro y; simp only [hzu, hzv, add_mul, mul_add, sum_add_distrib]
      · intro y c p hp; simp only [heu y c p hp, hev y c p hp, add_mul, mul_add, sum_add_distrib]
    · intro m u hu ca s
      obtain ⟨H, hS, hz, he⟩ := hu (insert ca s)
      refine ⟨H, hS.mono (by have := card_insert_le ca s; omega), ?_, ?_⟩
      · intro y; simpa only [hmon_insert, mul_assoc] using hz y
      · intro y c p hp; simpa only [hmon_insert, mul_assoc] using he y c p hp
    · intro j m u hu le s
      obtain ⟨H, hS, hz, he⟩ := hu s
      exact ⟨H, hS.mono (by omega), hz, he⟩
  simpa [Good, monBA] using hk ∅

/-- Row-level scaled-cloud expansion for any row polynomial `f : Row G (Bool × A) → ℝ` of degree `n`. -/
private theorem row_scaled_line [Nonempty A] {n : ℕ} {f : Row G (Bool × A) → ℝ}
    (deg : Deg (ordinary (G × (Bool × A))).coord n f) :
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = start (fun r => f (embedRow y (joint r)))) ∧
      (∀ y c p, 0 < p → H y c p = mean (fun _ : G => lawC c p)
        (fun r => f (embedRow y (joint r)))) := by
  let Target (F : (G → Cube (Bool × A)) → ℝ) : Prop :=
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = start (fun r => F (fun g ca => if ca.1 = y g then r g ca.2 else false))) ∧
      (∀ y c p, 0 < p → H y c p = mean (fun _ : G => lawC c p)
        (fun r => F (fun g ca => if ca.1 = y g then r g ca.2 else false)))
  have htarget : Target (fun x => f (joint x)) := by
    apply factor f deg Target
    · rintro u v ⟨Hu, hSu, hzu, heu⟩ ⟨Hv, hSv, hzv, hev⟩
      refine ⟨fun y c t => Hu y c t + Hv y c t, hSu.add hSv, ?_, ?_⟩
      · intro y
        dsimp only; rw [hzu y, hzv y]; unfold start
        exact (mean_add _ _ _).symm
      · intro y c p hp
        dsimp only; rw [heu y c p hp, hev y c p hp]
        exact (mean_add _ _ _).symm
    · intro α m q size low
      choose H hS hz he using fun g => group_scaled_line g (low g)
      refine ⟨fun y c t => α * ∏ g, H g y c t,
        (Scaled.prod univ m H (fun g _ => hS g)).mono size |>.smul α, ?_, ?_⟩
      · intro y
        simp_rw [fun g => hz g y]
        unfold start
        refine (disjoint_mean (fun _ : G => fun _ : A => uni A) α
          (fun g a => q g (fun ca => decide (ca = (y g, a))))).symm.trans ?_
        unfold mean
        apply sum_congr rfl; intro z _
        dsimp only
        congr 1
        congr 1
        apply prod_congr rfl; intro g _
        congr 1; funext ⟨cb, a⟩
        by_cases hcb : cb = y g <;> simp [hcb]
      · intro y c p hp
        simp_rw [fun g => he g y c p hp]
        exact (disjoint_mean (fun _ : G => lawC c p) α
          (fun g r => q g (fun ca => if ca.1 = y g then r ca.2 else false))).symm
  obtain ⟨H, hS, hz, he⟩ := htarget
  refine ⟨H, hS, ?_, ?_⟩
  · intro y
    rw [hz y]; unfold start mean
    apply sum_congr rfl; intro z _; congr 2
  · intro y c p hp
    rw [he y c p hp]; unfold mean
    apply sum_congr rfl; intro r _; congr 2

private lemma two_slot_pin_contradiction {d : ℕ} (hd : 2 ≤ d)
    {a r00 r01 r02 r03 r10 r11 r12 r13 : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (ha_small : a * (2 : ℝ) ^ 2 ≤ 1 / 16) (h64a : 64 * a ≤ 1 / 8)
    (hslot0_dom : ∀ c1 : ℝ, 0 ≤ c1 → c1 ≤ 4 → ∀ t1 : ℝ, a ≤ t1 → t1 ≤ 1 →
      |c1 ^ d * (r10 + r11 * c1 + r12 + r13 * t1)| < r00 + r01 + r02 * c1)
    (hslot1_dom : ∀ c0 : ℝ, 0 ≤ c0 → c0 ≤ 4 → ∀ t0 : ℝ, a ≤ t0 → t0 ≤ 1 →
      |c0 ^ d * (r00 + r01 * c0 + r02 + r03 * t0)| < r10 + r11 + r12 * c0) :
    False := by
  have hextrap (α β γ : ℝ) (hdom : ∀ t : ℝ, a ≤ t → t ≤ 1 → |α + β * t| < γ) :
      |α| < (9 / 8) * γ := by
    have ha_lt := hdom a le_rfl ha1
    have hγpos : 0 < γ := lt_of_le_of_lt (abs_nonneg _) ha_lt
    let q : ℝ[X] := C α + C β * X
    have hqdeg : q.natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hqev (u : ℝ) : q.eval u = α + β * u := by simp [q]
    have hpin := Triangle.signed_pin (n := 2) le_rfl ha (by push_cast; exact ha_small)
      (by positivity : 0 < 2 * γ) hqdeg (by
        intro u au u1
        rw [hqev u, hqev a]
        have h1 := abs_lt.mp (hdom u au u1)
        have h2 := abs_lt.mp ha_lt
        rw [abs_le]; constructor <;> linarith)
    rw [hqev 0, hqev a] at hpin
    have hpin' : |α - (α + β * a)| ≤ 64 * a * γ := by
      simpa only [mul_zero, add_zero] using hpin.trans_eq (by push_cast; ring)
    have hstep : |α| < (1 + 64 * a) * γ := by
      have htri := abs_le.mp hpin'
      have hlt := abs_lt.mp ha_lt
      rw [abs_lt]; constructor <;> linarith
    exact hstep.trans_le (mul_le_mul_of_nonneg_right (by linarith) hγpos.le)
  have hextrap0 (c1 : ℝ) (hc0 : 0 ≤ c1) (hc4 : c1 ≤ 4) :
      c1 ^ d * |r10 + r11 * c1 + r12| < (9 / 8) * (r00 + r01 + r02 * c1) := by
    have h := hextrap (c1 ^ d * (r10 + r11 * c1 + r12)) (c1 ^ d * r13) (r00 + r01 + r02 * c1)
      (fun t ht1 ht2 => by
        convert hslot0_dom c1 hc0 hc4 t ht1 ht2 using 2; ring)
    rwa [abs_mul, abs_of_nonneg (pow_nonneg hc0 d)] at h
  have hextrap1 (c0 : ℝ) (hc0 : 0 ≤ c0) (hc4 : c0 ≤ 4) :
      c0 ^ d * |r00 + r01 * c0 + r02| < (9 / 8) * (r10 + r11 + r12 * c0) := by
    have h := hextrap (c0 ^ d * (r00 + r01 * c0 + r02)) (c0 ^ d * r03) (r10 + r11 + r12 * c0)
      (fun t ht1 ht2 => by
        convert hslot1_dom c0 hc0 hc4 t ht1 ht2 using 2; ring)
    rwa [abs_mul, abs_of_nonneg (pow_nonneg hc0 d)] at h
  have h2d : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h4d : (16 : ℝ) ≤ (4 : ℝ) ^ d := by
    calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  let R0_1 : ℝ := r00 + r01 + r02
  let R1_1 : ℝ := r10 + r11 + r12
  have hR0_0 : 0 < r00 + r01 := by
    simpa using lt_of_le_of_lt (abs_nonneg _) (hslot0_dom 0 le_rfl (by norm_num) a le_rfl ha1)
  have hR1_0 : 0 < r10 + r11 := by
    simpa using lt_of_le_of_lt (abs_nonneg _) (hslot1_dom 0 le_rfl (by norm_num) a le_rfl ha1)
  have h0_2 := hextrap0 2 (by norm_num) (by norm_num)
  have h0_4 := hextrap0 4 (by norm_num) (by norm_num)
  have h1_2 := hextrap1 2 (by norm_num) (by norm_num)
  have h1_4 := hextrap1 4 (by norm_num) (by norm_num)
  have hR1_lt : |R1_1| < R0_1 := by
    have hlin : R1_1 = (3 / 2) * (r10 + r11 * 2 + r12) - (1 / 2) * (r10 + r11 * 4 + r12) := by
      unfold R1_1; ring
    have htri : |R1_1| ≤ (3 / 2) * |r10 + r11 * 2 + r12| + (1 / 2) * |r10 + r11 * 4 + r12| := by
      rw [hlin]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb2 : 4 * |r10 + r11 * 2 + r12| < (9 / 8) * (2 * R0_1) := by
      have : 4 * |r10 + r11 * 2 + r12| ≤ (2 : ℝ) ^ d * |r10 + r11 * 2 + r12| :=
        mul_le_mul_of_nonneg_right h2d (abs_nonneg _)
      unfold R0_1; linarith
    have hb4 : 16 * |r10 + r11 * 4 + r12| < (9 / 8) * (4 * R0_1) := by
      have : 16 * |r10 + r11 * 4 + r12| ≤ (4 : ℝ) ^ d * |r10 + r11 * 4 + r12| :=
        mul_le_mul_of_nonneg_right h4d (abs_nonneg _)
      unfold R0_1; linarith
    have hR0_pos : 0 < R0_1 := by
      have : 0 < (9 / 8 : ℝ) * (r00 + r01 + r02 * 2) := lt_of_le_of_lt (by positivity) h0_2
      unfold R0_1; linarith
    linarith
  have hR0_lt : |R0_1| < R1_1 := by
    have hlin : R0_1 = (3 / 2) * (r00 + r01 * 2 + r02) - (1 / 2) * (r00 + r01 * 4 + r02) := by
      unfold R0_1; ring
    have htri : |R0_1| ≤ (3 / 2) * |r00 + r01 * 2 + r02| + (1 / 2) * |r00 + r01 * 4 + r02| := by
      rw [hlin]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb2 : 4 * |r00 + r01 * 2 + r02| < (9 / 8) * (2 * R1_1) := by
      have : 4 * |r00 + r01 * 2 + r02| ≤ (2 : ℝ) ^ d * |r00 + r01 * 2 + r02| :=
        mul_le_mul_of_nonneg_right h2d (abs_nonneg _)
      unfold R1_1; linarith
    have hb4 : 16 * |r00 + r01 * 4 + r02| < (9 / 8) * (4 * R1_1) := by
      have : 16 * |r00 + r01 * 4 + r02| ≤ (4 : ℝ) ^ d * |r00 + r01 * 4 + r02| :=
        mul_le_mul_of_nonneg_right h4d (abs_nonneg _)
      unfold R1_1; linarith
    have hR1_pos : 0 < R1_1 := by
      have : 0 < (9 / 8 : ℝ) * (r10 + r11 + r12 * 2) := lt_of_le_of_lt (by positivity) h1_2
      unfold R1_1; linarith
    linarith
  linarith [le_abs_self R0_1, le_abs_self R1_1]

/-- For `S = Fin 2`, `d ≥ 2`, `D = min K (d + 2)`, and `4096 * D^2 ≤ b` (in fact `4096 ≤ b`),
    no polynomial of degree `< D` strictly sign-represents `sharedPool o`. -/
theorem sharedPool_lower_two [Nonempty G] {o : Fin 2 → Promise (Cube G)} {d : ℕ}
    (hd : 2 ≤ d) (ho : ∀ i : Fin 2, d ≤ sdeg (ordinary G) (o i))
    (room : 4096 * min (Fintype.card G) (d + 2) ^ 2 ≤ Fintype.card A) :
    min (Fintype.card G) (d + 2) ≤ sdeg (ordinary _) (sharedPool (A := A) o) := by
  set D := min (Fintype.card G) (d + 2)
  have hDpos : 0 < D := by unfold D; have := Fintype.card_pos (α := G); omega
  have hb4096 : 4096 ≤ Fintype.card A := by
    have : 1 ≤ D ^ 2 := by nlinarith
    nlinarith
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  by_contra! hlt
  obtain ⟨p, dp, hsign⟩ := sign_spec (sharedPool (A := A) o)
  set m := sdeg (ordinary _) (sharedPool (A := A) o)
  have hmK : m < Fintype.card G := hlt.trans_le (min_le_left _ _)
  have hmd : m < d + 2 := hlt.trans_le (min_le_right _ _)
  -- Dual moment-matching pairs on each slot
  choose νp νm hpmass hpnn hpsupp hmmass hmnn hmsupp horth using
    fun i : Fin 2 => dual_pair (o := o i) (by omega) (ho i)
  let μ0 (i : Fin 2) (y : Cube G) : ℝ := (νp i y + νm i y) / 2
  let δ (i : Fin 2) (y : Cube G) : ℝ := (νp i y - νm i y) / 2
  have hδ_orth (i : Fin 2) {q : Cube G → ℝ} (hq : Deg (ordinary G).coord (d - 1) q) :
      ∑ y, δ i y * q y = 0 := by
    unfold δ
    calc
      _ = (1 / 2) * (∑ y, νp i y * q y - ∑ y, νm i y * q y) := by
        rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro y _; ring
      _ = 0 := by rw [horth i q hq, sub_self, mul_zero]
  let ν (i : Fin 2) (b : Bool) (y : Cube G) : ℝ := if b then νp i y else νm i y
  let avg (w : Cube G → ℝ) (H : Cube G → ℝ → ℝ → ℝ) (c t : ℝ) : ℝ :=
    ∑ y, w y * H y c t
  have havg_δ {i : Fin 2} {n : ℕ} {H : Cube G → ℝ → ℝ → ℝ} (hS : Scaled G n H) :
      ∃ a₀ a₁ b₀ : ℝ,
        (n < d → ∀ c t, avg (δ i) H c t = 0) ∧
        (n ≤ d + 1 → ∀ c t, avg (δ i) H c t = c ^ d * (a₀ + a₁ * c + b₀ * t)) := by
    induction hS with
    | add _ _ ih1 ih2 =>
      obtain ⟨a01, a11, b01, hz1, hf1⟩ := ih1
      obtain ⟨a02, a12, b02, hz2, hf2⟩ := ih2
      refine ⟨a01 + a02, a11 + a12, b01 + b02, ?_, ?_⟩
      · intro hlt c t
        unfold avg at hz1 hz2 ⊢
        simp only [mul_add, sum_add_distrib]
        rw [hz1 hlt c t, hz2 hlt c t, add_zero]
      · intro hle c t
        unfold avg at hf1 hf2 ⊢
        simp only [mul_add, sum_add_distrib]
        rw [hf1 hle c t, hf2 hle c t]; ring
    | term k j g hg tot tb =>
      by_cases hkd : k < d
      · refine ⟨0, 0, 0, ?_, ?_⟩
        · intro _ c t
          unfold avg
          have : ∑ y, δ i y * (g y * c ^ k * t ^ j) = (∑ y, δ i y * g y) * (c ^ k * t ^ j) := by
            rw [sum_mul]; apply sum_congr rfl; intro y _; ring
          rw [this, hδ_orth i (hg.mono (by omega)), zero_mul]
        · intro _ c t
          unfold avg
          have : ∑ y, δ i y * (g y * c ^ k * t ^ j) = (∑ y, δ i y * g y) * (c ^ k * t ^ j) := by
            rw [sum_mul]; apply sum_congr rfl; intro y _; ring
          rw [this, hδ_orth i (hg.mono (by omega)), zero_mul]; ring
      · set α := ∑ y, δ i y * g y
        have hval (c t : ℝ) : avg (δ i) (fun y c t => g y * c ^ k * t ^ j) c t =
            α * c ^ k * t ^ j := by
          unfold avg α
          rw [sum_mul, sum_mul]
          apply sum_congr rfl; intro y _; ring
        by_cases hk0 : k = d ∧ j = 0
        · refine ⟨α, 0, 0, fun h => by omega, fun _ c t => ?_⟩
          rw [hval, hk0.1, hk0.2]; ring
        · by_cases hk1 : k = d + 1 ∧ j = 0
          · refine ⟨0, α, 0, fun h => by omega, fun _ c t => ?_⟩
            rw [hval, hk1.1, hk1.2, pow_succ]; ring
          · by_cases hj1 : k = d ∧ j = 1
            · refine ⟨0, 0, α, fun h => by omega, fun _ c t => ?_⟩
              rw [hval, hj1.1, hj1.2]; ring
            · refine ⟨0, 0, 0, fun h => by omega, fun hle _ _ => ?_⟩
              exfalso; omega
  have havg_μ0 {i : Fin 2} {n : ℕ} {H : Cube G → ℝ → ℝ → ℝ} (hS : Scaled G n H)
      (hn : n ≤ 1) : ∃ α β : ℝ, ∀ c t, avg (μ0 i) H c t = α + β * c := by
    induction hS with
    | add _ _ ih1 ih2 =>
      obtain ⟨a1, b1, h1⟩ := ih1
      obtain ⟨a2, b2, h2⟩ := ih2
      refine ⟨a1 + a2, b1 + b2, fun c t => ?_⟩
      simp only [avg, mul_add, sum_add_distrib, h1, h2]; ring
    | term k j g hg tot tb =>
      have hj : j = 0 := by omega
      subst hj
      set α := ∑ y, μ0 i y * g y
      have hval (c t : ℝ) : avg (μ0 i) (fun y c t => g y * c ^ k * t ^ 0) c t = α * c ^ k := by
        unfold avg α; rw [sum_mul]; apply sum_congr rfl; intro y _; ring
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · exact ⟨α, 0, fun c t => by rw [hval]; ring⟩
      · exact ⟨0, α, fun c t => by rw [hval]; ring⟩
  -- Build a fixed single-slot measure family `W i b c t` for all valid `(c, t)`.
  let ValidCT (c t : ℝ) : Prop :=
    (c = 1 ∧ t = 0) ∨ (0 ≤ c ∧ 0 < t ∧ t ≤ 1 ∧ 2 * c ≤ (Fintype.card A : ℝ) * t)
  have hrow_measure (i : Fin 2) (b : Bool) (c t : ℝ) :
      ∃ w : Row G (Bool × A) → ℝ, ValidCT c t →
        (∑ x, w x = 1) ∧ (∀ x, 0 ≤ w x) ∧
        (∀ x, w x ≠ 0 →
          if t = 0 then ∃ y z, x = labeledWord y z ∧ o i y = some b
          else dead x) ∧
        ∀ {n : ℕ} {f : Row G (Bool × A) → ℝ}, n < Fintype.card G →
          Deg (ordinary (G × (Bool × A))).coord n f →
          ∀ {H : Cube G → ℝ → ℝ → ℝ},
            (∀ y, H y 1 0 = start (fun r => f (embedRow y (joint r)))) →
            (∀ y c' p', 0 < p' → H y c' p' = mean (fun _ : G => lawC c' p')
              (fun r => f (embedRow y (joint r)))) →
            ∑ x, w x * f x = ∑ y, ν i b y * H y c t := by
    by_cases hct : ValidCT c t
    · have hνmass : ∑ y, ν i b y = 1 := by cases b <;> simp [ν, hpmass, hmmass]
      have hνnn : ∀ y, 0 ≤ ν i b y := by cases b <;> simp [ν, hpnn, hmnn]
      have hνsupp : ∀ y, ν i b y ≠ 0 → o i y = some b := by
        cases b <;> intro y hy
        · exact hmsupp i y hy
        · exact hpsupp i y hy
      rcases hct with ⟨rfl, rfl⟩ | ⟨hc0, ht0, ht1, hroom⟩
      · let w (x : Row G (Bool × A)) : ℝ :=
          ∑ y : Cube G, ∑ z : G → A,
            if x = labeledWord y z then ν i b y * (∏ _ : G, uni A) else 0
        have hsum_u : ∑ _z : G → A, (∏ _ : G, uni A) = 1 := by
          rw [← Fintype.prod_sum (κ := fun _ : G => A) (fun _ _ => uni A)]
          exact prod_eq_one fun _ _ => uniform
        have heval (f : Row G (Bool × A) → ℝ) :
            ∑ x, w x * f x = ∑ y, ν i b y * start (fun r => f (embedRow y (joint r))) := by
          simp only [w, sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [sum_comm]
          simp only [sum_ite_eq', mem_univ, ite_true]
          unfold start mean
          rw [mul_sum]
          apply sum_congr rfl; intro z _
          have hemb : embedRow y (joint (fun g a => decide (a = z g))) = labeledWord y z :=
            embedRow_single y z
          dsimp only; rw [hemb]; ring
        refine ⟨w, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · have h1 := heval (fun _ => 1)
          simp only [mul_one] at h1
          rw [h1]
          have hstart : start (fun _ : G → Cube A => (1 : ℝ)) = 1 := by
            unfold start mean; simpa using hsum_u
          simp [hstart, hνmass]
        · intro x
          apply sum_nonneg; intro y _
          apply sum_nonneg; intro z _
          split
          · exact mul_nonneg (hνnn y) (prod_nonneg fun _ _ => by unfold uni; positivity)
          · exact le_rfl
        · intro x hx
          rw [ite_eq_left rfl]
          by_contra! hbad
          apply hx
          apply sum_eq_zero; intro y _
          apply sum_eq_zero; intro z _
          split
          · rename_i heq
            by_cases hν0 : ν i b y = 0
            · simp [hν0]
            · exfalso; exact hbad y z heq (hνsupp y hν0)
          · rfl
        · intro n f _ _ H hH0 _
          rw [heval f]
          apply sum_congr rfl; intro y _; rw [hH0 y]
      · obtain ⟨hnn, hhalf⟩ := lawC_atom hc0 ht0 ht1 hroom
        obtain ⟨u, humass, hunn, husupp, hueq⟩ :=
          filter_law (G := G) (lawC c t) (lawC_mass c t) hnn hhalf
        let w (x : Row G (Bool × A)) : ℝ :=
          ∑ y : Cube G, ∑ r : G → Cube A,
            if x = embedRow y (joint r) then ν i b y * u r else 0
        have heval (f : Row G (Bool × A) → ℝ) :
            ∑ x, w x * f x = ∑ y, ν i b y * ∑ r, u r * f (embedRow y (joint r)) := by
          simp only [w, sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [sum_comm]
          simp only [sum_ite_eq', mem_univ, ite_true, mul_sum]
          apply sum_congr rfl; intro r _; ring
        refine ⟨w, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · have h1 := heval (fun _ => 1)
          simp only [mul_one, humass, hνmass] at h1
          exact h1
        · intro x
          apply sum_nonneg; intro y _
          apply sum_nonneg; intro r _
          split
          · exact mul_nonneg (hνnn y) (hunn r)
          · exact le_rfl
        · intro x hx
          rw [ite_eq_right ht0.ne']
          by_contra hnotdead
          apply hx
          apply sum_eq_zero; intro y _
          apply sum_eq_zero; intro r _
          split
          · rename_i heq
            by_cases hu0 : u r = 0
            · simp [hu0]
            · exfalso; exact hnotdead (heq ▸ embedRow_dead y (husupp r hu0))
          · rfl
        · intro n f hn df H _ hHt
          rw [heval f]
          apply sum_congr rfl; intro y _
          rw [hHt y c t ht0]
          have df' : Deg (ordinary (G × A)).coord n (fun r : Row G A => f (embedRow y r)) := by
            have hsub := df.subst (y := (ordinary (G × A)).coord) (a := 1) (embedRow y) (by
              intro ⟨g, ⟨cb, a⟩⟩
              by_cases hcb : cb = y g
              · simp only [Bits.coord, ordinary, bit, id_eq, embedRow, ite_eq_left hcb]
                exact Deg.var (x := (ordinary (G × A)).coord) (g, a)
              · simp only [Bits.coord, ordinary, bit, id_eq, embedRow, ite_eq_right hcb]
                exact Deg.constant _)
            rwa [mul_one] at hsub
          rw [hueq hn df']
    · exact ⟨fun _ => 0, fun h => (hct h).elim⟩
  choose W hW using hrow_measure
  -- Now factor `p` across `Fin 2` against the fixed measure family `W`!
  let FactorProp (F : (Fin 2 → Row G (Bool × A)) → ℝ) : Prop :=
    ∃ (eval : (Fin 2 → Bool) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (r00 r01 r02 r03 r10 r11 r12 r13 : ℝ),
      (∀ (σ : Fin 2 → Bool) (c t : Fin 2 → ℝ), (∀ i, ValidCT (c i) (t i)) →
        eval σ c t = mean (fun i => W i (σ i) (c i) (t i)) F) ∧
      (∀ c0 c1 t0 t1,
        (eval ![true, true] ![c0, c1] ![t0, t1] + eval ![true, false] ![c0, c1] ![t0, t1] -
          eval ![false, true] ![c0, c1] ![t0, t1] - eval ![false, false] ![c0, c1] ![t0, t1]) / 4 =
          c0 ^ d * (r00 + r01 * c0 + r02 * c1 + r03 * t0)) ∧
      (∀ c0 c1 t0 t1,
        (eval ![true, true] ![c0, c1] ![t0, t1] - eval ![true, false] ![c0, c1] ![t0, t1] +
          eval ![false, true] ![c0, c1] ![t0, t1] - eval ![false, false] ![c0, c1] ![t0, t1]) / 4 =
          c1 ^ d * (r10 + r11 * c1 + r12 * c0 + r13 * t1))
  have hfac : FactorProp (fun x => p (joint x)) := by
    apply factor p dp FactorProp
    · rintro u v ⟨eu, a00, a01, a02, a03, a10, a11, a12, a13, hmu, hu0, hu1⟩
        ⟨ev, b00, b01, b02, b03, b10, b11, b12, b13, hmv, hv0, hv1⟩
      refine ⟨fun σ c t => eu σ c t + ev σ c t,
        a00 + b00, a01 + b01, a02 + b02, a03 + b03,
        a10 + b10, a11 + b11, a12 + b12, a13 + b13, ?_, ?_, ?_⟩
      · intro σ c t hct
        dsimp only; rw [hmu σ c t hct, hmv σ c t hct]
        exact (mean_add _ _ _).symm
      · intro c0 c1 t0 t1
        have h1 := hu0 c0 c1 t0 t1; have h2 := hv0 c0 c1 t0 t1; linarith
      · intro c0 c1 t0 t1
        have h1 := hu1 c0 c1 t0 t1; have h2 := hv1 c0 c1 t0 t1; linarith
    · intro α n f size hf
      have hcost (i : Fin 2) : n i ≤ m :=
        (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans size
      choose H hS hH0 hHt using fun i : Fin 2 => row_scaled_line (hf i)
      let eval (σ : Fin 2 → Bool) (c t : Fin 2 → ℝ) : ℝ :=
        α * ∏ i : Fin 2, avg (ν i (σ i)) (H i) (c i) (t i)
      have hagree (σ : Fin 2 → Bool) (c t : Fin 2 → ℝ) (hct : ∀ i, ValidCT (c i) (t i)) :
          eval σ c t = mean (fun i => W i (σ i) (c i) (t i)) (fun y => α * ∏ i, f i (y i)) := by
        rw [disjoint_mean]
        unfold eval
        congr 1
        apply prod_congr rfl; intro i _
        have hwi := (hW i (σ i) (c i) (t i) (hct i)).2.2.2
          ((hcost i).trans_lt hmK) (hf i) (hH0 i) (hHt i)
        unfold avg
        rw [← hwi]
      have hcomb0 (c0 c1 t0 t1 : ℝ) :
          (eval ![true, true] ![c0, c1] ![t0, t1] + eval ![true, false] ![c0, c1] ![t0, t1] -
            eval ![false, true] ![c0, c1] ![t0, t1] - eval ![false, false] ![c0, c1] ![t0, t1]) / 4 =
            α * avg (δ 0) (H 0) c0 t0 * avg (μ0 1) (H 1) c1 t1 := by
        unfold eval avg δ μ0 ν
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
          Bool.false_eq_true, ite_false]
        have hsub0 : ∑ y, (νp 0 y - νm 0 y) / 2 * H 0 y c0 t0 =
            ((∑ y, νp 0 y * H 0 y c0 t0) - ∑ y, νm 0 y * H 0 y c0 t0) / 2 := by
          rw [← sum_sub_distrib, sum_div]; apply sum_congr rfl; intro y _; ring
        have hadd1 : ∑ y, (νp 1 y + νm 1 y) / 2 * H 1 y c1 t1 =
            ((∑ y, νp 1 y * H 1 y c1 t1) + ∑ y, νm 1 y * H 1 y c1 t1) / 2 := by
          rw [← sum_add_distrib, sum_div]; apply sum_congr rfl; intro y _; ring
        rw [hsub0, hadd1]; ring
      have hcomb1 (c0 c1 t0 t1 : ℝ) :
          (eval ![true, true] ![c0, c1] ![t0, t1] - eval ![true, false] ![c0, c1] ![t0, t1] +
            eval ![false, true] ![c0, c1] ![t0, t1] - eval ![false, false] ![c0, c1] ![t0, t1]) / 4 =
            α * avg (μ0 0) (H 0) c0 t0 * avg (δ 1) (H 1) c1 t1 := by
        unfold eval avg δ μ0 ν
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
          Bool.false_eq_true, ite_false]
        have hadd0 : ∑ y, (νp 0 y + νm 0 y) / 2 * H 0 y c0 t0 =
            ((∑ y, νp 0 y * H 0 y c0 t0) + ∑ y, νm 0 y * H 0 y c0 t0) / 2 := by
          rw [← sum_add_distrib, sum_div]; apply sum_congr rfl; intro y _; ring
        have hsub1 : ∑ y, (νp 1 y - νm 1 y) / 2 * H 1 y c1 t1 =
            ((∑ y, νp 1 y * H 1 y c1 t1) - ∑ y, νm 1 y * H 1 y c1 t1) / 2 := by
          rw [← sum_sub_distrib, sum_div]; apply sum_congr rfl; intro y _; ring
        rw [hadd0, hsub1]; ring
      have hsize2 : n 0 + n 1 ≤ d + 1 := by
        have : ∑ i : Fin 2, n i = n 0 + n 1 := Fin.sum_univ_two n
        omega
      have havg_const {w : Cube G → ℝ} {k₀ : ℕ} {H₀ : Cube G → ℝ → ℝ → ℝ}
          (hS₀ : Scaled G k₀ H₀) (hn : k₀ = 0) : ∃ γ : ℝ, ∀ c t, avg w H₀ c t = γ := by
        induction hS₀ with
        | add _ _ ih1 ih2 =>
          obtain ⟨g1, h1⟩ := ih1; obtain ⟨g2, h2⟩ := ih2
          exact ⟨g1 + g2, fun c t => by simp only [avg, mul_add, sum_add_distrib, h1, h2]⟩
        | term k j g _ tot _ =>
          have hk : k = 0 := by omega
          have hj : j = 0 := by omega
          subst hk; subst hj
          exact ⟨∑ y, w y * g y, fun c t => by simp [avg]⟩
      have havg_pure {i : Fin 2} {k₀ : ℕ} {H₀ : Cube G → ℝ → ℝ → ℝ}
          (hS₀ : Scaled G k₀ H₀) (hn : k₀ = d) : ∃ γ : ℝ, ∀ c t, avg (δ i) H₀ c t = γ * c ^ d := by
        induction hS₀ with
        | add _ _ ih1 ih2 =>
          obtain ⟨g1, h1⟩ := ih1; obtain ⟨g2, h2⟩ := ih2
          exact ⟨g1 + g2, fun c t => by simp only [avg, mul_add, sum_add_distrib, h1, h2]; ring⟩
        | term k j g hg tot _ =>
          by_cases hkd : k < d
          · refine ⟨0, fun c t => ?_⟩
            unfold avg
            have : ∑ y, δ i y * (g y * c ^ k * t ^ j) =
                (∑ y, δ i y * g y) * (c ^ k * t ^ j) := by
              rw [sum_mul]; apply sum_congr rfl; intro y _; ring
            rw [this, hδ_orth i (hg.mono (by omega)), zero_mul, zero_mul]
          · have hk : k = d := by omega
            have hj : j = 0 := by omega
            subst hk; subst hj
            refine ⟨∑ y, δ i y * g y, fun c t => ?_⟩
            unfold avg; rw [sum_mul]; apply sum_congr rfl; intro y _; ring
      -- Slot 0 coefficients
      have hslot0 : ∃ r00 r01 r02 r03 : ℝ, ∀ c0 c1 t0 t1,
          α * avg (δ 0) (H 0) c0 t0 * avg (μ0 1) (H 1) c1 t1 =
            c0 ^ d * (r00 + r01 * c0 + r02 * c1 + r03 * t0) := by
        obtain ⟨a0, a1, b0, hz, hf0⟩ := havg_δ (i := 0) (hS 0)
        by_cases hn0 : n 0 < d
        · refine ⟨0, 0, 0, 0, fun c0 c1 t0 t1 => ?_⟩
          rw [hz hn0, mul_zero, zero_mul]; ring
        · have hn1 : n 1 ≤ 1 := by omega
          obtain ⟨u0, u1, hu⟩ := havg_μ0 (i := 1) (hS 1) hn1
          by_cases hn10 : n 1 = 0
          · obtain ⟨γ, hγ⟩ := havg_const (w := μ0 1) (hS 1) hn10
            refine ⟨α * γ * a0, α * γ * a1, 0, α * γ * b0, fun c0 c1 t0 t1 => ?_⟩
            rw [hf0 (by omega), hγ]; ring
          · obtain ⟨γ, hγ⟩ := havg_pure (i := 0) (hS 0) (by omega)
            refine ⟨α * γ * u0, 0, α * γ * u1, 0, fun c0 c1 t0 t1 => ?_⟩
            rw [hγ, hu]; ring
      -- Slot 1 coefficients (symmetric!)
      have hslot1 : ∃ r10 r11 r12 r13 : ℝ, ∀ c0 c1 t0 t1,
          α * avg (μ0 0) (H 0) c0 t0 * avg (δ 1) (H 1) c1 t1 =
            c1 ^ d * (r10 + r11 * c1 + r12 * c0 + r13 * t1) := by
        obtain ⟨a0, a1, b0, hz, hf1⟩ := havg_δ (i := 1) (hS 1)
        by_cases hn1 : n 1 < d
        · refine ⟨0, 0, 0, 0, fun c0 c1 t0 t1 => ?_⟩
          rw [hz hn1, mul_zero]; ring
        · have hn0 : n 0 ≤ 1 := by omega
          obtain ⟨u0, u1, hu⟩ := havg_μ0 (i := 0) (hS 0) hn0
          by_cases hn00 : n 0 = 0
          · obtain ⟨γ, hγ⟩ := havg_const (w := μ0 0) (hS 0) hn00
            refine ⟨α * γ * a0, α * γ * a1, 0, α * γ * b0, fun c0 c1 t0 t1 => ?_⟩
            rw [hf1 (by omega), hγ]; ring
          · obtain ⟨γ, hγ⟩ := havg_pure (i := 1) (hS 1) (by omega)
            refine ⟨α * γ * u0, 0, α * γ * u1, 0, fun c0 c1 t0 t1 => ?_⟩
            rw [hγ, hu]; ring
      obtain ⟨r00, r01, r02, r03, hr0⟩ := hslot0
      obtain ⟨r10, r11, r12, r13, hr1⟩ := hslot1
      exact ⟨eval, r00, r01, r02, r03, r10, r11, r12, r13, hagree,
        fun c0 c1 t0 t1 => (hcomb0 c0 c1 t0 t1).trans (hr0 c0 c1 t0 t1),
        fun c0 c1 t0 t1 => (hcomb1 c0 c1 t0 t1).trans (hr1 c0 c1 t0 t1)⟩
  -- Extract the signs from `hfac` and `hsign`, then apply `Triangle.signed_pin`!
  obtain ⟨eval, r00, r01, r02, r03, r10, r11, r12, r13, hagree, hP0, hP1⟩ := hfac
  have hstrict (σ : Fin 2 → Bool) (c t : Fin 2 → ℝ) (i : Fin 2)
      (hct : ∀ j, ValidCT (c j) (t j)) (hi : t i = 0) (hother : ∀ j, j ≠ i → t j ≠ 0) :
      0 < sgn (σ i) * eval σ c t := by
    rw [hagree σ c t hct]
    let prodW (y : Fin 2 → Row G (Bool × A)) := ∏ j : Fin 2, W j (σ j) (c j) (t j) (y j)
    have hmass : ∑ y, prodW y = 1 := by
      unfold prodW
      rw [← Fintype.prod_sum (κ := fun _ : Fin 2 => Row G (Bool × A))
        (fun j => W j (σ j) (c j) (t j))]
      exact prod_eq_one fun j _ => (hW j (σ j) (c j) (t j) (hct j)).1
    have hgood (y : Fin 2 → Row G (Bool × A)) (hy : prodW y ≠ 0) :
        0 < sgn (σ i) * (p (joint y) * prodW y) := by
      have hnz (j : Fin 2) : W j (σ j) (c j) (t j) (y j) ≠ 0 :=
        prod_ne_zero_iff.mp hy j (mem_univ j)
      have hnn : 0 ≤ prodW y := prod_nonneg fun j _ => (hW j (σ j) (c j) (t j) (hct j)).2.1 _
      have hlive := (hW i (σ i) (c i) (t i) (hct i)).2.2.1 (y i) (hnz i)
      rw [ite_eq_left hi] at hlive
      obtain ⟨lbl, z, hyl, hoi⟩ := hlive
      have hdead (j : Fin 2) (hj : j ≠ i) : dead (y j) := by
        have hdj := (hW j (σ j) (c j) (t j) (hct j)).2.2.1 (y j) (hnz j)
        rwa [ite_eq_right (hother j hj)] at hdj
      rw [← mul_assoc]
      refine mul_pos (hsign (joint y) (σ i) (sharedPool_iff.mpr ⟨i, lbl, z, ?_, ?_, hoi⟩))
        (lt_of_le_of_ne hnn hy.symm)
      · funext k; simp [atSlot, joint, hyl]
      · intro j hj; exact hdead j hj
    unfold mean
    rw [mul_sum]
    apply sum_pos'
    · intro y _
      by_cases h : prodW y = 0
      · change 0 ≤ sgn (σ i) * (p (joint y) * prodW y)
        rw [h, mul_zero, mul_zero]
      exact (hgood y h).le
    · obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero (hmass.trans_ne one_ne_zero)
      exact ⟨y, by simp, hgood y hy⟩
  let a : ℝ := 8 / (Fintype.card A : ℝ)
  have hb_real : (4096 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hb4096
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; rw [div_le_one (by positivity)]; linarith
  have ha_small : a * (2 : ℝ) ^ 2 ≤ 1 / 16 := by
    unfold a; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have h64a : 64 * a ≤ 1 / 8 := by
    unfold a; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  -- Bound on slot 0 live, slot 1 dead:
  have hslot0_dom (c1 : ℝ) (hc0 : 0 ≤ c1) (hc4 : c1 ≤ 4) (t1 : ℝ) (htlo : a ≤ t1) (hthi : t1 ≤ 1) :
      |c1 ^ d * (r10 + r11 * c1 + r12 + r13 * t1)| < r00 + r01 + r02 * c1 := by
    have hct : ∀ j : Fin 2, ValidCT (![1, c1] j) (![0, t1] j) := by
      intro j; fin_cases j
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨hc0, ha.trans_le htlo, hthi, ?_⟩
        have : 8 ≤ (Fintype.card A : ℝ) * t1 := by
          have : (Fintype.card A : ℝ) * a = 8 := by unfold a; field_simp
          nlinarith
        change 2 * c1 ≤ (Fintype.card A : ℝ) * t1
        linarith
    have hne1 : ∀ j : Fin 2, j ≠ 0 → ![0, t1] j ≠ 0 := by
      intro j hj; fin_cases j
      · exact (hj rfl).elim
      · exact (ha.trans_le htlo).ne'
    have htt := hstrict ![true, true] ![1, c1] ![0, t1] 0 hct rfl hne1
    have htf := hstrict ![true, false] ![1, c1] ![0, t1] 0 hct rfl hne1
    have hft := hstrict ![false, true] ![1, c1] ![0, t1] 0 hct rfl hne1
    have hff := hstrict ![false, false] ![1, c1] ![0, t1] 0 hct rfl hne1
    simp only [Matrix.cons_val_zero, sgn, ite_true, Bool.false_eq_true, ite_false] at htt htf hft hff
    have hp0 := hP0 1 c1 0 t1
    have hp1 := hP1 1 c1 0 t1
    simp only [one_pow, one_mul, mul_one, mul_zero, add_zero] at hp0 hp1
    rw [abs_lt]; constructor <;> linarith
  -- Bound on slot 1 live, slot 0 dead:
  have hslot1_dom (c0 : ℝ) (hc0 : 0 ≤ c0) (hc4 : c0 ≤ 4) (t0 : ℝ) (htlo : a ≤ t0) (hthi : t0 ≤ 1) :
      |c0 ^ d * (r00 + r01 * c0 + r02 + r03 * t0)| < r10 + r11 + r12 * c0 := by
    have hct : ∀ j : Fin 2, ValidCT (![c0, 1] j) (![t0, 0] j) := by
      intro j; fin_cases j
      · refine Or.inr ⟨hc0, ha.trans_le htlo, hthi, ?_⟩
        have : 8 ≤ (Fintype.card A : ℝ) * t0 := by
          have : (Fintype.card A : ℝ) * a = 8 := by unfold a; field_simp
          nlinarith
        change 2 * c0 ≤ (Fintype.card A : ℝ) * t0
        linarith
      · exact Or.inl ⟨rfl, rfl⟩
    have hne0 : ∀ j : Fin 2, j ≠ 1 → ![t0, 0] j ≠ 0 := by
      intro j hj; fin_cases j
      · exact (ha.trans_le htlo).ne'
      · exact (hj rfl).elim
    have htt := hstrict ![true, true] ![c0, 1] ![t0, 0] 1 hct rfl hne0
    have htf := hstrict ![true, false] ![c0, 1] ![t0, 0] 1 hct rfl hne0
    have hft := hstrict ![false, true] ![c0, 1] ![t0, 0] 1 hct rfl hne0
    have hff := hstrict ![false, false] ![c0, 1] ![t0, 0] 1 hct rfl hne0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sgn, ite_true, Bool.false_eq_true, ite_false] at htt htf hft hff
    have hp0 := hP0 c0 1 t0 0
    have hp1 := hP1 c0 1 t0 0
    simp only [one_pow, one_mul, mul_one, mul_zero, add_zero] at hp0 hp1
    rw [abs_lt]; constructor <;> linarith
  exact two_slot_pin_contradiction hd ha ha1 ha_small h64a hslot0_dom hslot1_dom

/-- Exact sharp strict sign degree for two homogeneous slots with orientation degree `d ≥ 2`. -/
theorem sharp_sharedPool_two [Nonempty G] {o : Fin 2 → Promise (Cube G)} {d : ℕ}
    (hd : 2 ≤ d) (ho : ∀ i : Fin 2, sdeg (ordinary G) (o i) = d)
    (room : 4096 * min (Fintype.card G) (d + 2) ^ 2 ≤ Fintype.card A) :
    sdeg (ordinary _) (sharedPool (A := A) o) = min (Fintype.card G) (d + 2) := by
  apply le_antisymm
  · simpa using sharedPool_upper_homogeneous (A := A) o (d := d) (fun i => (ho i).le)
  · exact sharedPool_lower_two hd (fun i => (ho i).ge) room

/-- Exact sharp strict sign degree for two heterogeneous slots with sorted degrees `d₀ ≥ d₁ ≥ 2`. -/
theorem sharp_sharedPool_two_heterogeneous [Nonempty G] {o : Fin 2 → Promise (Cube G)}
    {d₀ d₁ : ℕ} (h1 : 2 ≤ d₁) (hsort : d₁ ≤ d₀)
    (ho0 : sdeg (ordinary G) (o 0) = d₀) (ho1 : sdeg (ordinary G) (o 1) = d₁)
    (room : 4096 * min (Fintype.card G) (max d₀ (d₁ + 2)) ^ 2 ≤ Fintype.card A) :
    sdeg (ordinary _) (sharedPool (A := A) o) = min (Fintype.card G) (max d₀ (d₁ + 2)) := by
  have hDpos : 0 < min (Fintype.card G) (max d₀ (d₁ + 2)) := by
    have := Fintype.card_pos (α := G); omega
  let _ : Nonempty A := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  apply le_antisymm
  · have hup := sharedPool_upper (A := A) o (Equiv.refl (Fin 2))
    have hsup : univ.sup (fun k : Fin 2 => sdeg (ordinary G) (o k) + 2 * k.val) =
        max d₀ (d₁ + 2) := by
      rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sup_insert, sup_singleton]
      simp [ho0, ho1]
    simpa [hsup] using hup
  · have hle0 : min (Fintype.card G) d₀ ≤ sdeg (ordinary _) (sharedPool (A := A) o) := by
      refine (min_le_right _ _).trans ?_
      rw [← ho0]
      exact sharedPool_one_slot o 0
    have hle1 : min (Fintype.card G) (d₁ + 2) ≤ sdeg (ordinary _) (sharedPool (A := A) o) := by
      apply sharedPool_lower_two h1
      · intro i; fin_cases i
        · change d₁ ≤ sdeg (ordinary G) (o 0); rw [ho0]; exact hsort
        · change d₁ ≤ sdeg (ordinary G) (o 1); rw [ho1]
      · refine le_trans ?_ room
        gcongr
        exact le_max_right d₀ (d₁ + 2)
    rw [min_max_distrib_left]
    exact max_le hle0 hle1

private lemma poly_exists_pos_ne_zero {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ P.eval t ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : Set.Infinite {t : ℝ | P.eval t = 0} :=
    (Set.Ioi_infinite (0 : ℝ)).mono (fun t ht => h t ht)
  exact hinf (P.roots.toFinset.finite_toSet.subset (fun t ht =>
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr ht)))

private lemma mvPolynomial_exists_pos_ne_zero :
    ∀ {n : ℕ} (H : MvPolynomial (Fin n) ℝ), H ≠ 0 →
      ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ MvPolynomial.eval u H ≠ 0
  | 0, H, hH => by
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro hev
    apply hH
    have h0 : H = MvPolynomial.C (MvPolynomial.eval Fin.elim0 H) := by
      clear hH hev
      induction H using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
      | mul_X _ i => exact i.elim0
    rw [h0, hev, map_zero]
  | n + 1, H, hH => by
    let e := MvPolynomial.finSuccEquiv ℝ n
    have heH : e H ≠ 0 := fun h => hH (e.injective (by simpa using h))
    have hcoeff : (e H).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr heH
    obtain ⟨u', hu', hne'⟩ := mvPolynomial_exists_pos_ne_zero (e H).leadingCoeff hcoeff
    let P : ℝ[X] := (e H).map (MvPolynomial.eval u')
    have hPne : P ≠ 0 := by
      intro hP0
      have := congrArg (fun q : ℝ[X] => q.coeff (e H).natDegree) hP0
      simp only [P, coeff_map, coeff_zero] at this
      exact hne' this
    obtain ⟨t, ht, hPt⟩ := poly_exists_pos_ne_zero hPne
    refine ⟨Fin.cons t u', Fin.cases ht hu', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons t u') H = P.eval t := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' u' t H
      simpa [P, e, Polynomial.eval_map] using h1
    rw [hev]
    exact hPt

private lemma poly_dom_deg_le {d : ℕ} {c : ℝ} (hc : 0 < c) {P Q : ℝ[X]} (hP : P ≠ 0)
    (hdom : ∀ t : ℝ, 0 ≤ t → c * t ^ d * |P.eval t| ≤ Q.eval t) :
    d + P.natDegree ≤ Q.natDegree := by
  by_contra hlt
  push Not at hlt
  let m := P.natDegree
  let L := |P.leadingCoeff|
  have hL : 0 < L := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  let AP : ℝ := ∑ i ∈ Finset.range m, |P.coeff i|
  let AQ : ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|
  have hAP : 0 ≤ AP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAQ : 0 ≤ AQ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let T : ℝ := max 1 (max (2 * AP / L + 1) (2 * AQ / (c * L) + 1))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hT_P : 2 * AP / L < T :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have hT_Q : 2 * AQ / (c * L) < T :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  -- Lower bound on `|P.eval T|`:
  have hP_lb : (L / 2) * T ^ m ≤ |P.eval T| := by
    have hsplit : P.eval T = P.leadingCoeff * T ^ m +
        ∑ i ∈ Finset.range m, P.coeff i * T ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_comm]
    have hrem : |∑ i ∈ Finset.range m, P.coeff i * T ^ i| ≤ AP * T ^ (m - 1) := by
      calc |∑ i ∈ Finset.range m, P.coeff i * T ^ i|
          ≤ ∑ i ∈ Finset.range m, |P.coeff i * T ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range m, |P.coeff i| * T ^ i := by
            apply Finset.sum_congr rfl; intro i _
            rw [abs_mul, abs_of_nonneg (pow_nonneg hT0.le _)]
        _ ≤ ∑ i ∈ Finset.range m, |P.coeff i| * T ^ (m - 1) := by
            apply Finset.sum_le_sum; intro i hi
            have hi' : i ≤ m - 1 := by
              rw [Finset.mem_range] at hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hi') (abs_nonneg _)
        _ = AP * T ^ (m - 1) := (Finset.sum_mul _ _ _).symm
    have hAP_small : AP * T ^ (m - 1) ≤ (L / 2) * T ^ m := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp [AP, hm0]; positivity
      · have hTm : T ^ m = T * T ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hTm]
        have h1 : AP ≤ (L / 2) * T := by
          have := (div_lt_iff₀ hL).mp hT_P
          linarith
        nlinarith [pow_nonneg hT0.le (m - 1)]
    have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * T ^ m)
      (-(∑ i ∈ Finset.range m, P.coeff i * T ^ i))
    rw [sub_neg_eq_add, ← hsplit, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hT0.le _)] at htri
    linarith
  -- Upper bound on `Q.eval T`:
  have hQ_ub : Q.eval T ≤ AQ * T ^ Q.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * T ^ i
        ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * T ^ i := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hT0.le _)
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * T ^ Q.natDegree := by
          apply Finset.sum_le_sum; intro i hi
          have hi' : i ≤ Q.natDegree := by rw [Finset.mem_range] at hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hi') (abs_nonneg _)
      _ = AQ * T ^ Q.natDegree := (Finset.sum_mul _ _ _).symm
  have hmain := hdom T hT0.le
  have hpow : T ^ (Q.natDegree + 1) ≤ T ^ (d + m) :=
    pow_le_pow_right₀ hT1 (by omega)
  have hlhs : c * (L / 2) * T ^ (d + m) ≤ c * T ^ d * |P.eval T| := by
    have h1 : c * T ^ d * ((L / 2) * T ^ m) ≤ c * T ^ d * |P.eval T| :=
      mul_le_mul_of_nonneg_left hP_lb (by positivity)
    calc c * (L / 2) * T ^ (d + m) = c * T ^ d * ((L / 2) * T ^ m) := by rw [pow_add]; ring
      _ ≤ c * T ^ d * |P.eval T| := h1
  have hAQ_lt : AQ < c * (L / 2) * T := by
    have := (div_lt_iff₀ (mul_pos hc hL)).mp hT_Q
    linarith
  have hcontra : AQ * T ^ Q.natDegree < c * (L / 2) * T ^ (Q.natDegree + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos hT0 Q.natDegree]
  have hcontra2 : c * (L / 2) * T ^ (Q.natDegree + 1) ≤ c * (L / 2) * T ^ (d + m) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

private lemma mvPoly_eval_aeval {α β : Type} (v : β → ℝ) (f : α → MvPolynomial β ℝ)
    (p : MvPolynomial α ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

private lemma mvPoly_eval_aeval_poly {α : Type} (t : ℝ) (f : α → ℝ[X])
    (p : MvPolynomial α ℝ) :
    (MvPolynomial.aeval f p).eval t = MvPolynomial.eval (fun i => (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Exact `t = 0` algebraic obstruction for all `s = k + 1 ≥ 1` slots and `d ≥ 2`:
    no polynomial `R(x_0; x_1, ..., x_k)` of total degree `< 2 * k` that is symmetric in
    `x_1, ..., x_k` can satisfy `0 < R(1; x)` and
    `x_1^d * |R(x_1; 1, x_2, ..., x_k)| ≤ R(1; x)` for all `x : Fin k → ℝ` with `∀ j, 0 ≤ x j`. -/
theorem scaled_polynomial_impossible :
    ∀ (k : ℕ) {d : ℕ}, 2 ≤ d →
    ∀ (R : MvPolynomial (Fin (k + 1)) ℝ),
      R.totalDegree < 2 * k →
      (∀ (π : Equiv.Perm (Fin k)) (x0 : ℝ) (x : Fin k → ℝ),
        MvPolynomial.eval (Fin.cons x0 (x ∘ π)) R = MvPolynomial.eval (Fin.cons x0 x) R) →
      (∀ (x : Fin k → ℝ), (∀ j, 0 ≤ x j) →
        0 < MvPolynomial.eval (Fin.cons 1 x) R) →
      (∀ (x : Fin k → ℝ) (hk : 0 < k), (∀ j, 0 ≤ x j) →
        (x ⟨0, hk⟩) ^ d *
          |MvPolynomial.eval (Fin.cons (x ⟨0, hk⟩) (Function.update x ⟨0, hk⟩ 1)) R| ≤
          MvPolynomial.eval (Fin.cons 1 x) R) →
      False
  | 0, _, _, R, hdeg, _, _, _ => by omega
  | k + 1, d, hd, R, hdeg, hsym, hpos, hdom => by
    let subst : Fin (k + 2) → MvPolynomial (Fin (k + 1)) ℝ :=
      Fin.cons (MvPolynomial.X 0) (Fin.cons 1 (fun j : Fin k => MvPolynomial.X j.succ))
    let R₁ : MvPolynomial (Fin (k + 1)) ℝ := MvPolynomial.aeval subst R
    have hev₁ (x0 : ℝ) (y : Fin k → ℝ) :
        MvPolynomial.eval (Fin.cons x0 y) R₁ =
          MvPolynomial.eval (Fin.cons x0 (Fin.cons 1 y)) R := by
      rw [show R₁ = MvPolynomial.aeval subst R from rfl, mvPoly_eval_aeval]
      congr 2; funext i
      refine Fin.cases (by simp [subst]) (fun j => Fin.cases (by simp [subst]) (fun l => by simp [subst]) j) i
    -- `R₁` is nonzero since `0 < R₁(1; 1, ..., 1)`:
    have hR₁_ne : R₁ ≠ 0 := by
      intro h0
      have hp := hpos (fun _ => 1) (fun _ => zero_le_one)
      have h1 : MvPolynomial.eval (Fin.cons (1 : ℝ) (fun _ : Fin k => (1 : ℝ))) R₁ =
          MvPolynomial.eval (Fin.cons (1 : ℝ) (fun _ : Fin (k + 1) => (1 : ℝ))) R := by
        rw [hev₁]
        congr 2; funext i
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
      rw [h0, map_zero] at h1
      linarith
    -- Pick `u ∈ (0, ∞)^{k+1}` where the top homogeneous component of `R₁` is nonzero:
    let M := R₁.totalDegree
    have hHM_ne : MvPolynomial.homogeneousComponent M R₁ ≠ 0 := by
      have hsupp : R₁.support.Nonempty := MvPolynomial.support_nonempty.mpr hR₁_ne
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup R₁.support hsupp
        (fun s => s.sum fun _ e => e)
      have hdeg_s : Finsupp.degree s = M := by
        rw [show M = R₁.totalDegree from rfl, MvPolynomial.totalDegree, hmax]; rfl
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin (k + 1)) ℝ => p.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_s] at hc
      exact (MvPolynomial.mem_support_iff.mp hs) (by simpa using hc)
    obtain ⟨u, hu_pos, hu_ne⟩ := mvPolynomial_exists_pos_ne_zero _ hHM_ne
    -- Define univariate rays `P(t) = R₁(u * t)` and `Q(t) = R(1; u * t)`:
    let g : Fin (k + 2) → ℝ[X] := Fin.cons 1 (fun j : Fin (k + 1) => C (u j) * X)
    let P : ℝ[X] := MvPolynomial.aeval (fun i : Fin (k + 1) => C (u i) * X) R₁
    let Q : ℝ[X] := MvPolynomial.aeval g R
    have hP_eval (t : ℝ) : P.eval t = MvPolynomial.eval (fun i => u i * t) R₁ := by
      rw [show P = MvPolynomial.aeval (fun i : Fin (k + 1) => C (u i) * X) R₁ from rfl,
        mvPoly_eval_aeval_poly]
      congr 2; funext i; simp
    have hQ_eval (t : ℝ) : Q.eval t = MvPolynomial.eval (Fin.cons 1 (fun j => u j * t)) R := by
      rw [show Q = MvPolynomial.aeval g R from rfl, mvPoly_eval_aeval_poly]
      congr 2; funext i
      refine Fin.cases (by simp [g]) (fun j => by simp [g]) i
    -- `P.coeff M = (homogeneousComponent M R₁).eval u ≠ 0`, so `M ≤ P.natDegree` and `P ≠ 0`:
    have hP_coeff : P.coeff M = MvPolynomial.eval u (MvPolynomial.homogeneousComponent M R₁) := by
      rw [MvPolynomial.homogeneousComponent_apply]
      have hP_eq : P = ∑ s ∈ R₁.support,
          C (R₁.coeff s * ∏ i ∈ s.support, u i ^ s i) * X ^ (s.sum fun _ e => e) := by
        conv_lhs => rw [show P = MvPolynomial.aeval (fun i => C (u i) * X) R₁ from rfl,
          R₁.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [MvPolynomial.aeval_monomial, Finsupp.prod]
        simp only [Polynomial.algebraMap_eq, mul_pow, Finset.prod_mul_distrib, ← map_pow,
          ← map_prod, Finset.prod_pow_eq_pow_sum, map_mul, mul_assoc]
        rfl
      rw [hP_eq]
      change (Polynomial.lcoeff ℝ M) _ = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [map_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext s; simp only [Finset.mem_filter, eq_comm]; rfl) ?_
      intro s _
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hP_coeff; exact hu_ne hP_coeff.symm
    have hM_le_P : M ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff]; exact hu_ne)
    -- `Q.natDegree ≤ R.totalDegree`:
    have hQ_deg : Q.natDegree ≤ R.totalDegree := by
      have hQ_eq : Q = ∑ s ∈ R.support, C (R.coeff s) * ∏ i ∈ s.support, (g i) ^ s i := by
        conv_lhs => rw [show Q = MvPolynomial.aeval g R from rfl, R.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [MvPolynomial.aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
      rw [hQ_eq]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun s hs => ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ s.support, ((g i) ^ s i).natDegree
          ≤ ∑ i ∈ s.support, s i * (g i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i ∈ s.support, s i := by
            apply Finset.sum_le_sum; intro i _
            have hle1 : (g i).natDegree ≤ 1 := by
              refine Fin.cases (by simp [g]) (fun j => ?_) i
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            nlinarith
        _ = s.sum (fun _ e => e) := rfl
        _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hs
    -- Domination along the ray `x_j = u_j * t`:
    have hray : ∀ t : ℝ, 0 ≤ t → (u 0) ^ d * t ^ d * |P.eval t| ≤ Q.eval t := by
      intro t ht
      rw [hP_eval t, hQ_eval t]
      have h1 := hdom (fun j => u j * t) (Nat.succ_pos k) (fun j => mul_nonneg (hu_pos j).le ht)
      have h2 : MvPolynomial.eval (fun i => u i * t) R₁ =
          MvPolynomial.eval (Fin.cons (u 0 * t) (Function.update (fun j => u j * t) 0 1)) R := by
        have hcons : (fun i : Fin (k + 1) => u i * t) =
            Fin.cons (u 0 * t) (fun j : Fin k => u j.succ * t) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons, hev₁]
        congr 2; funext i
        refine Fin.cases rfl (fun j => Fin.cases (by simp) (fun l => by simp) j) i
      rw [h2]
      simpa [mul_pow] using h1
    have hdeg_drop : d + M ≤ R.totalDegree :=
      (Nat.add_le_add_left hM_le_P d).trans
        ((poly_dom_deg_le (pow_pos (hu_pos 0) d) hP_ne hray).trans hQ_deg)
    have hM_lt : R₁.totalDegree < 2 * k := by omega
    -- Apply induction hypothesis to `R₁`:
    refine scaled_polynomial_impossible k hd R₁ hM_lt ?_ ?_ ?_
    · intro π x0 y
      rw [hev₁, hev₁]
      let π' : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun j => (π j).succ)
          invFun := Fin.cases 0 (fun j => (π.symm j).succ)
          left_inv := fun i => Fin.cases rfl (fun j => by simp) i
          right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
      have hcomp : Fin.cons (1 : ℝ) (y ∘ π) = (Fin.cons (1 : ℝ) y) ∘ π' := by
        funext i; refine Fin.cases rfl (fun j => rfl) i
      rw [hcomp]
      exact hsym π' x0 (Fin.cons 1 y)
    · intro y hy
      rw [hev₁]
      exact hpos (Fin.cons 1 y) (Fin.cases zero_le_one hy)
    · intro y hk hy
      rw [hev₁, hev₁]
      let x : Fin (k + 1) → ℝ := (Fin.cons 1 y) ∘ Equiv.swap 0 ⟨1, Nat.succ_lt_succ hk⟩
      have hx0 : x ⟨0, Nat.succ_pos k⟩ = y ⟨0, hk⟩ := by
        simp only [x, Function.comp_apply]
        have hsw : Equiv.swap (0 : Fin (k + 1)) ⟨1, Nat.succ_lt_succ hk⟩ ⟨0, Nat.succ_pos k⟩ =
            (⟨0, hk⟩ : Fin k).succ := by
          have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
          rw [h0, Equiv.swap_apply_left]; ext; rfl
        rw [hsw, Fin.cons_succ]
      have hx_nn : ∀ j, 0 ≤ x j := fun j => by
        dsimp only [x, Function.comp_apply]
        generalize Equiv.swap (0 : Fin (k + 1)) ⟨1, Nat.succ_lt_succ hk⟩ j = i
        exact Fin.cases zero_le_one hy i
      have hupd : Fin.cons (1 : ℝ) (Function.update y ⟨0, hk⟩ 1) =
          Function.update x ⟨0, Nat.succ_pos k⟩ 1 := by
        have h0eq : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0eq]
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · simp
        · by_cases hl : l = ⟨0, hk⟩
          · subst hl
            have hne : (⟨0, hk⟩ : Fin k).succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero _
            rw [Function.update_of_ne hne]
            simp [x]
          · have hne0 : l.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero _
            have hne1 : l.succ ≠ ⟨1, Nat.succ_lt_succ hk⟩ := by
              intro h; apply hl; ext; simpa using congrArg Fin.val h
            rw [Function.update_of_ne hne0]
            simp [x, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Function.update_of_ne hl]
      have h1 := hdom x (Nat.succ_pos k) hx_nn
      rw [hx0, ← hupd] at h1
      have h2 := hsym (Equiv.swap 0 ⟨1, Nat.succ_lt_succ hk⟩) 1 (Fin.cons 1 y)
      exact h1.trans_eq h2

#check sharedPool_iff
#print axioms sharedPool_iff
#check fewer_slots
#print axioms fewer_slots
#check sharedPool_one_slot
#print axioms sharedPool_one_slot
#check sharedPool_le_groups
#print axioms sharedPool_le_groups
#check sharedPool_le_heterogeneous
#print axioms sharedPool_le_heterogeneous
#check sharedPool_upper
#print axioms sharedPool_upper
#check sharedPool_upper_homogeneous
#print axioms sharedPool_upper_homogeneous
#check sdeg_antipodalPos
#print axioms sdeg_antipodalPos
#check sdeg_antipodalNeg
#print axioms sdeg_antipodalNeg
#check counterexample_d1
#print axioms counterexample_d1
#check dual_pair
#print axioms dual_pair
#check embedRow_single
#print axioms embedRow_single
#check embedRow_dead
#print axioms embedRow_dead
#check sharedPool_lower_two
#print axioms sharedPool_lower_two
#check sharp_sharedPool_two
#print axioms sharp_sharedPool_two
#check sharp_sharedPool_two_heterogeneous
#print axioms sharp_sharedPool_two_heterogeneous
#check scaled_polynomial_impossible
#print axioms scaled_polynomial_impossible
end
end PartialComposition.Secret.Linear.Slot.SharedPool

