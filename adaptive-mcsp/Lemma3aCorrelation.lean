module

public import ScheduleExistence
public import WalkBound
public import WindowBias
public import ColumnJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical
noncomputable section

/-!
# Lemma 3a Finite Pairwise Correlation Bound

Formalization of the "Removing repeated queries" correlation bound from Section 3.1 of
`Paper.typ`, joining:
- `ScheduleExistence` (good group schedule `grp` and good slot schedule `slot`),
- `PartitionInversion` (rank-truncated Möbius inversion and binary-character expansion),
- `WindowBias` (`δ`-biased row windows), and
- `WalkBound` (wide replacement walk expectation bound `8^w * δ^(w - 3*(w/r) - v)`).

Main result: `lemma3a_correlation_bound`.
-/

/-! ### Section 1: Outer space, walk trajectories, shift tables, and correlation -/

/-- Outer walk vertex space: window offset `Fin X₀`, group selector `Fin M₀`,
slot selector `Fin M₁`, and arbitrary unused padding `P`. -/
abbrev OuterSpace (X₀ M₀ M₁ : ℕ) (P : Type) := (Fin X₀ × Fin M₀ × Fin M₁) × P

/-- Walk address space: initial outer vertex, initial auxiliary state `Fin r → G_aux`,
and `w` shift-table indices `Fin w → K`. -/
abbrev WalkAddr (X G_aux : Type*) (r : ℕ) (K : Type*) (w : ℕ) :=
  X × (Fin r → G_aux) × (Fin w → K)

/-- Normalized uniform correlation of two Boolean truth tables. -/
def corr {Ω : Type*} [Fintype Ω] (f g : Ω → Bool) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (sign (f ω) : ℝ) * (sign (g ω) : ℝ)

/-- Helper for walk vertices starting at `(x, h)` and step counter `start`. -/
def walkVertexAux {X G_aux : Type*} [AddCommGroup G_aux] {r : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (hr : 0 < r) :
    (len start : ℕ) → X → (Fin r → G_aux) → (Fin len → (Fin r → G_aux)) → Fin len → X
  | 0, _, _, _, _ => Fin.elim0
  | len + 1, start, x, h, shifts =>
      Fin.cons x
        (walkVertexAux walkPerm hr len (start + 1)
          (walkPerm (h ⟨start % r, Nat.mod_lt _ hr⟩) x)
          (h + shifts 0)
          (fun i => shifts i.succ))

/-- The `w` outer vertices visited along a walk starting from `(x₀, h₀)` with auxiliary shifts
`shifts`. -/
def walkVertex {X G_aux : Type*} [AddCommGroup G_aux] {r w : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (hr : 0 < r)
    (x₀ : X) (h₀ : Fin r → G_aux) (shifts : Fin w → (Fin r → G_aux)) : Fin w → X :=
  walkVertexAux walkPerm hr w 0 x₀ h₀ shifts

/-- Empirical shift distribution on `Fin r → G_aux` induced by a shift table `shiftTbl`. -/
def shiftDist {G_aux : Type*} [Fintype G_aux] {r : ℕ} {K : Type*} [Fintype K]
    (shiftTbl : K → (Fin r → G_aux)) (s : Fin r → G_aux) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ((univ.filter fun k : K => shiftTbl k = s).card : ℝ)

lemma shiftDist_nonneg {G_aux : Type*} [Fintype G_aux] {r : ℕ} {K : Type*} [Fintype K]
    (shiftTbl : K → (Fin r → G_aux)) (s : Fin r → G_aux) :
    0 ≤ shiftDist shiftTbl s := by
  unfold shiftDist
  positivity

lemma sum_shiftDist_mul {G_aux : Type*} [Fintype G_aux] {r : ℕ} {K : Type*} [Fintype K]
    (shiftTbl : K → (Fin r → G_aux)) (φ : (Fin r → G_aux) → ℝ) :
    ∑ s : Fin r → G_aux, shiftDist shiftTbl s * φ s =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, φ (shiftTbl k) := by
  unfold shiftDist
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := shiftTbl) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => ?_
  have h1 : ∑ k ∈ univ.filter (fun k : K => shiftTbl k = s), φ (shiftTbl k) =
      ∑ _k ∈ univ.filter (fun k : K => shiftTbl k = s), φ s :=
    sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [h1, sum_const, nsmul_eq_mul]

lemma shiftDist_sum_eq_one {G_aux : Type*} [Fintype G_aux] {r : ℕ}
    {K : Type*} [Fintype K] [Nonempty K]
    (shiftTbl : K → (Fin r → G_aux)) :
    ∑ s : Fin r → G_aux, shiftDist shiftTbl s = 1 := by
  have h := sum_shiftDist_mul shiftTbl (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h]
  have hne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hne

private lemma walkOp_apply_one_eq_avg_shiftTbl {X G_aux K : Type*} [Fintype G_aux] [AddCommGroup G_aux]
    [Fintype K] [Nonempty K] {r : ℕ} (walkPerm : G_aux → Equiv.Perm X)
    (shiftTbl : K → (Fin r → G_aux)) (hr : 0 < r) :
    ∀ (len start : ℕ) (f : Fin len → X → ℝ) (x : X) (h : Fin r → G_aux),
      walkOp.walkOpAux walkPerm (shiftDist shiftTbl) hr len start f (fun _ => 1) (x, h) =
        ((Fintype.card K : ℝ) ^ len)⁻¹ *
          ∑ ks : Fin len → K,
            ∏ t : Fin len, f t (walkVertexAux walkPerm hr len start x h (shiftTbl ∘ ks) t) := by
  intro len
  induction len with
  | zero =>
    intro start f x h
    simp [walkOp.walkOpAux]
  | succ len ih =>
    cases len with
    | zero =>
      intro start f x h
      simp only [walkOp.walkOpAux, stepOp, LinearMap.coe_mk, AddHom.coe_mk, mul_one,
        walkVertexAux, Fin.prod_univ_succ, Fin.cons_zero, Fin.prod_univ_zero]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, pow_one, pow_one,
        nsmul_eq_mul, ← mul_assoc]
      have hne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [inv_mul_cancel₀ hne, one_mul]
    | succ len' =>
      intro start f x h
      simp only [walkOp.walkOpAux, LinearMap.comp_apply, stepOp, shiftOp_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_shiftDist_mul shiftTbl]
      simp_rw [ih (start + 1) (fun i => f i.succ)]
      have hsplit :
          ∑ ks : Fin (len' + 2) → K,
              ∏ t : Fin (len' + 2),
                f t (walkVertexAux walkPerm hr (len' + 2) start x h (shiftTbl ∘ ks) t) =
            ∑ k₀ : K, ∑ ks' : Fin (len' + 1) → K,
              ∏ t : Fin (len' + 2),
                f t (walkVertexAux walkPerm hr (len' + 2) start x h
                  (shiftTbl ∘ Fin.cons (α := fun _ => K) k₀ ks') t) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (len' + 2) => K)).symm _ _ ?_
        intro ks
        simp
      rw [hsplit, ← mul_assoc, mul_sum, mul_sum]
      refine sum_congr rfl fun k₀ _ => ?_
      rw [← mul_assoc, mul_sum, mul_sum]
      refine sum_congr rfl fun ks' _ => ?_
      have hprod_rhs :
          ∏ t : Fin (len' + 2),
              f t (walkVertexAux walkPerm hr (len' + 2) start x h
                (shiftTbl ∘ Fin.cons (α := fun _ => K) k₀ ks') t) =
            f 0 x * ∏ t : Fin (len' + 1),
              f t.succ (walkVertexAux walkPerm hr (len' + 1) (start + 1)
                (walkPerm (h ⟨start % r, Nat.mod_lt _ hr⟩) x) (h + shiftTbl k₀)
                (shiftTbl ∘ ks') t) := by
        rw [Fin.prod_univ_succ]
        simp only [walkVertexAux, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      rw [hprod_rhs, pow_succ', mul_inv]
      ring

/-- The uniform average over walk addresses `WalkAddr` of a product of `w` outer functions equals
the `walkOp` expectation `uInner 1 (walkOp walkPerm (shiftDist shiftTbl) hr w f 1)`. -/
theorem walk_avg_prod_eq_walkOp {X G_aux K : Type*} [Fintype X] [Fintype G_aux] [AddCommGroup G_aux]
    [Fintype K] [Nonempty K] {r w : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (shiftTbl : K → (Fin r → G_aux)) (hr : 0 < r)
    (f : Fin w → X → ℝ) :
    (Fintype.card (WalkAddr X G_aux r K w) : ℝ)⁻¹ *
        ∑ addr : WalkAddr X G_aux r K w,
          ∏ t : Fin w, f t (walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2) t) =
      uInner (fun _ => 1) (walkOp walkPerm (shiftDist shiftTbl) hr w f (fun _ => 1)) := by
  have hwalk_eq :
      walkOp walkPerm (shiftDist shiftTbl) hr w f =
        walkOp.walkOpAux walkPerm (shiftDist shiftTbl) hr w 0 f := by
    cases w with
    | zero => rfl
    | succ w' =>
      cases w' with
      | zero => simp [walkOp, walkOp.walkOpAux]
      | succ w'' => simp [walkOp, walkOp.walkOpAux]
  rw [hwalk_eq]
  unfold uInner
  simp only [one_mul]
  simp_rw [walkOp_apply_one_eq_avg_shiftTbl walkPerm shiftTbl hr w 0 f]
  rw [← mul_sum, ← mul_assoc]
  have hcard :
      (Fintype.card (WalkAddr X G_aux r K w) : ℝ)⁻¹ =
        (Fintype.card (X × (Fin r → G_aux)) : ℝ)⁻¹ * ((Fintype.card K : ℝ) ^ w)⁻¹ := by
    simp only [WalkAddr, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, mul_inv, mul_assoc]
  rw [hcard]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ### Section 2: Retained-first-occurrence query table `walkTable` -/

/-- Under partition `π`, whether slot `(t, s)` is the chronologically first member of its block. -/
def isFirstSlot {w b : ℕ} (π : SlotPartition (w * b)) (t : Fin w) (s : Fin b) : Bool :=
  decide (blockRep π (finProdFinEquiv (t, s)) = finProdFinEquiv (t, s))

/-- The slots dropped at time `t` under partition `π`. -/
def droppedSlotsAt {w b : ℕ} (π : SlotPartition (w * b)) (t : Fin w) : Finset (Fin b) :=
  univ.filter fun s => blockRep π (finProdFinEquiv (t, s)) ≠ finProdFinEquiv (t, s)

/-- Row-parity vector at time `t` for payload `A` using the provisionally retained slots of `π`,
placing each slot `s : Fin b` into its own disjoint slice of length `ρ` inside `Fin (G * ρ)`. -/
def timeRowVec {w M₀ M₁ b G L ρ h : ℕ}
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (π : SlotPartition (w * b)) (A : ColumnPayload G L ρ h)
    (t : Fin w) (z : Fin M₀) (y : Fin M₁) (j : Fin (G * ρ)) : Bool :=
  let p := finProdFinEquiv.symm j
  if hlt : p.1.val < b then
    let s : Fin b := ⟨p.1.val, hlt⟩
    if isFirstSlot π t s then
      columnParity (A (grp t z s, (slot t z y s).1) p.2) (slot t z y s).2
    else false
  else false

/-- Single-time window parity bit under provisional deletion rule `π`. -/
def timeBit {w M₀ M₁ b G L ρ h X₀ : ℕ}
    (win : Fin (X₀ + G * ρ) → Bool)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (π : SlotPartition (w * b)) (A : ColumnPayload G L ρ h)
    (t : Fin w) (u : Fin X₀ × Fin M₀ × Fin M₁) : Bool :=
  windowParity win (timeRowVec grp slot π A t u.2.1 u.2.2) u.1

/-- Walk query table under a fixed provisional deletion partition `π`: XOR over all `w` times
of `timeBit`. -/
def fixedWalkTable {w r M₀ M₁ b G L ρ h X₀ : ℕ} {P G_aux K : Type}
    [AddCommGroup G_aux]
    (win : Fin (X₀ + G * ρ) → Bool)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P)) (hr : 0 < r)
    (shiftTbl : K → (Fin r → G_aux))
    (π : SlotPartition (w * b)) (A : ColumnPayload G L ρ h)
    (addr : WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) : Bool :=
  let verts := walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2)
  decide ((univ.filter fun t : Fin w => timeBit win grp slot π A t (verts t).1).card % 2 = 1)

/-- The `w`-tuple of group-selector indices `z` visited along a walk address. -/
def walkZ {w r M₀ M₁ X₀ : ℕ} {P G_aux K : Type} [AddCommGroup G_aux]
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P)) (hr : 0 < r)
    (shiftTbl : K → (Fin r → G_aux))
    (addr : WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) : Fin w → Fin M₀ :=
  fun t => (walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2) t).1.2.1

/-- Retained-first-occurrence walk query table: uses the actual kernel partition
`kerPartition (walkGroups grp (walkZ ... addr))` to retain only the chronologically first slot
naming each group across all `w * b` slots, and XORs the resulting window inner products. -/
def walkTable {w r M₀ M₁ b G L ρ h X₀ : ℕ} {P G_aux K : Type}
    [AddCommGroup G_aux]
    (win : Fin (X₀ + G * ρ) → Bool)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P)) (hr : 0 < r)
    (shiftTbl : K → (Fin r → G_aux))
    (A : ColumnPayload G L ρ h)
    (addr : WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) : Bool :=
  fixedWalkTable win grp slot walkPerm hr shiftTbl
    (kerPartition (walkGroups grp (walkZ walkPerm hr shiftTbl addr))) A addr

private lemma prod_sign_eq_sign_xor {α : Type*} (s : Finset α) (f : α → Bool) :
    (∏ i ∈ s, (sign (f i) : ℝ)) =
      (sign (decide ((s.filter fun i => f i).card % 2 = 1)) : ℝ) := by
  have h : (∏ i ∈ s, (sign (f i) : ℝ)) = (-1 : ℝ) ^ (s.filter fun i => f i).card := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    cases f i <;> simp [sign]
  rw [h]
  generalize (s.filter fun i => f i).card = n
  conv => lhs; rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn, sign]

lemma sign_fixedWalkTable {w r M₀ M₁ b G L ρ h X₀ : ℕ} {P G_aux K : Type}
    [AddCommGroup G_aux]
    (win : Fin (X₀ + G * ρ) → Bool)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P)) (hr : 0 < r)
    (shiftTbl : K → (Fin r → G_aux))
    (π : SlotPartition (w * b)) (A : ColumnPayload G L ρ h)
    (addr : WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) :
    (sign (fixedWalkTable win grp slot walkPerm hr shiftTbl π A addr) : ℝ) =
      ∏ t : Fin w,
        (sign (timeBit win grp slot π A t
          (walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2) t).1) : ℝ) := by
  unfold fixedWalkTable
  exact (prod_sign_eq_sign_xor univ _).symm

lemma sign_mul_windowParity {X R : ℕ} (win : Fin (X + R) → Bool)
    (v₁ v₂ : Fin R → Bool) (x : Fin X) :
    (sign (windowParity win v₁ x) : ℝ) * (sign (windowParity win v₂ x) : ℝ) =
      (sign (windowParity win (fun j => v₁ j ^^ v₂ j) x) : ℝ) := by
  have hint :
      sign (windowParity win v₁ x) * sign (windowParity win v₂ x) =
        sign (windowParity win (fun j => v₁ j ^^ v₂ j) x) := by
    rw [← prod_sign_windowParity, ← prod_sign_windowParity, ← prod_sign_windowParity]
    rw [prod_filter, prod_filter, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    cases v₁ j <;> cases v₂ j <;> cases win (windowIndex x j) <;> simp [sign]
  exact_mod_cast hint

/-! ### Section 3: Partition rank, dropped slots, and per-time mean bound -/

lemma sum_card_droppedSlotsAt {w b : ℕ} (π : SlotPartition (w * b)) :
    ∑ t : Fin w, (droppedSlotsAt π t).card = rank π := by
  let dropped : Finset (Fin (w * b)) := univ.filter fun i => blockRep π i ≠ i
  let kept : Finset (Fin (w * b)) := univ.filter fun i => blockRep π i = i
  have hsum_eq : ∑ t : Fin w, (droppedSlotsAt π t).card = dropped.card := by
    have h1 : ∀ t : Fin w, (droppedSlotsAt π t).card =
        ∑ s : Fin b, if blockRep π (finProdFinEquiv (t, s)) ≠ finProdFinEquiv (t, s) then 1 else 0 := by
      intro t
      unfold droppedSlotsAt
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type (fun p : Fin w × Fin b =>
      if blockRep π (finProdFinEquiv p) ≠ finProdFinEquiv p then 1 else 0)]
    rw [Equiv.sum_comp finProdFinEquiv (fun i : Fin (w * b) => if blockRep π i ≠ i then 1 else 0)]
    rw [← Finset.card_filter]
  rw [hsum_eq]
  have hkept_card : kept.card = π.parts.card := by
    refine Finset.card_bij (fun i _ => π.part i) ?_ ?_ ?_
    · intro i _; exact π.part_mem.mpr (mem_univ i)
    · intro i₁ hi₁ i₂ hi₂ hpart
      have h1 : blockRep π i₁ = i₁ := (mem_filter.mp hi₁).2
      have h2 : blockRep π i₂ = i₂ := (mem_filter.mp hi₂).2
      have hrep : blockRep π i₁ = blockRep π i₂ := by
        unfold blockRep
        simp [hpart]
      rw [← h1, ← h2, hrep]
    · intro B hB
      let m := B.min' (π.nonempty_of_mem_parts hB)
      have hmB : m ∈ B := B.min'_mem _
      have hpart : π.part m = B := π.part_eq_of_mem hB hmB
      refine ⟨m, mem_filter.mpr ⟨mem_univ _, ?_⟩, hpart⟩
      unfold blockRep
      simp [hpart, m]
  have hsplit : dropped.card + kept.card = w * b := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (w * b))))
      (p := fun i => blockRep π i ≠ i)
    have hnot : (univ.filter fun i : Fin (w * b) => ¬ blockRep π i ≠ i) = kept := by
      ext i; simp [kept]
    rw [hnot] at h
    simpa [dropped] using h
  unfold rank
  omega

/-- For any partition `π` of rank `< 2 * w`, at most `2 * w / a` times lose more than `a` slots. -/
lemma card_badTimes_le {w b a : ℕ} (π : SlotPartition (w * b)) (ha : 0 < a)
    (hrank : rank π < 2 * w) :
    (univ.filter fun t : Fin w => a < (droppedSlotsAt π t).card).card ≤ 2 * w / a := by
  let badT := univ.filter fun t : Fin w => a < (droppedSlotsAt π t).card
  have hmul : badT.card * a ≤ 2 * w := by
    calc
      badT.card * a = ∑ _t ∈ badT, a := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ badT, (droppedSlotsAt π t).card :=
        sum_le_sum fun t ht => le_of_lt (mem_filter.mp ht).2
      _ ≤ ∑ t : Fin w, (droppedSlotsAt π t).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = rank π := sum_card_droppedSlotsAt π
      _ ≤ 2 * w := le_of_lt hrank
  exact (Nat.le_div_iff_mul_le ha).mpr hmul

private lemma columnParity_ne_of_columnSign_xor_ne_one {h : ℕ}
    (a b m : ColumnWord h) (hsign : columnSign (fun k => a k ^^ b k) m ≠ 1) :
    columnParity a m ≠ columnParity b m := by
  intro heq
  have hxor : columnSign (fun k => a k ^^ b k) m = columnSign a m * columnSign b m := by
    unfold columnSign
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    cases ha : a k <;> cases hb : b k <;> cases m k <;> simp [ha, hb, sign]
  have hcases : ∀ v : ColumnWord h, columnSign v m = 1 ∨ columnSign v m = -1 := by
    intro v
    have hsq : columnSign v m * columnSign v m = 1 := by
      have : columnSign (fun k => v k ^^ v k) m = columnSign v m * columnSign v m := by
        unfold columnSign
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        cases v k <;> cases m k <;> simp [sign]
      rw [← this]
      simp [columnSign]
    exact sq_eq_one_iff.mp (by rw [pow_two]; exact hsq)
  rw [hxor] at hsign
  unfold columnParity at heq
  rcases hcases a with ha | ha <;> rcases hcases b with hb | hb <;> simp [ha, hb] at heq hsign

/-- Given `S ⊆ blockDiff A B`, pick one differing row per cell in `S` to form a `ColumnLabel`
marking such that any slot hitting `(S, lbl)` distinguishes `A` and `B` on that row. -/
private lemma exists_marking_of_blockDiff {G L ρ h : ℕ}
    (A B : ColumnPayload G L ρ h) (S : ColumnMarks G L) (hS : S ⊆ blockDiff A B) :
    ∃ (rowIdx : S → Fin ρ) (lbl : S → ColumnLabel h),
      ∀ (c : S) (m : ColumnWord h), columnSign (lbl c).val m ≠ 1 →
        columnParity (A c.val (rowIdx c)) m ≠ columnParity (B c.val (rowIdx c)) m := by
  have hdiff : ∀ c : S, ∃ i : Fin ρ, ∃ k : Fin h, A c.val i k ≠ B c.val i k := by
    intro c
    by_contra! hall
    exact mem_blockDiff.mp (hS c.property) (funext fun i => funext (hall i))
  choose rowIdx bitIdx hbit using hdiff
  let lbl : S → ColumnLabel h := fun c =>
    ⟨fun k => A c.val (rowIdx c) k ^^ B c.val (rowIdx c) k, by
      refine ⟨bitIdx c, ?_⟩
      have hne := hbit c
      cases hA : A c.val (rowIdx c) (bitIdx c) <;> cases hB : B c.val (rowIdx c) (bitIdx c) <;>
        simp [hA, hB] at hne ⊢⟩
  refine ⟨rowIdx, lbl, fun c m hne => ?_⟩
  exact columnParity_ne_of_columnSign_xor_ne_one _ _ m hne

/-- At any time `t` where `π` drops at most `a` slots, the outer-space mean of the
difference-sign times any bounded selector sign `sel : Fin M₀ → ℝ` is at most `2 * δ`. -/
lemma abs_mean_timeFactor_le {w M₀ M₁ b G L ρ h X₀ a : ℕ} {P : Type}
    [Fintype P] [Nonempty P] {δ : ℝ}
    (hbG : b ≤ G) (hX₀ : 0 < X₀) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hδ0 : 0 ≤ δ)
    (win : Fin (X₀ + G * ρ) → Bool)
    (hwin : ∀ v : Fin (G * ρ) → Bool, (∃ i, v i = true) →
      |(X₀ : ℝ)⁻¹ * ∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ δ)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (π : SlotPartition (w * b)) (A B : ColumnPayload G L ρ h)
    (S : ColumnMarks G L) (rowIdx : S → Fin ρ) (lbl : S → ColumnLabel h)
    (hlbl : ∀ (c : S) (m : ColumnWord h), columnSign (lbl c).val m ≠ 1 →
      columnParity (A c.val (rowIdx c)) m ≠ columnParity (B c.val (rowIdx c)) m)
    (t : Fin w)
    (hslot_t : ((badSlotPairs grp slot t S lbl a).card : ℝ) ≤ δ * M₀ * M₁)
    (hdrop : (droppedSlotsAt π t).card ≤ a)
    (sel : Fin M₀ → ℝ) (hsel : ∀ z, |sel z| ≤ 1) :
    |mean (fun u : OuterSpace X₀ M₀ M₁ P =>
      (sign (timeBit win grp slot π A t u.1) : ℝ) *
        (sign (timeBit win grp slot π B t u.1) : ℝ) * sel u.1.2.1)| ≤ 2 * δ := by
  let diffX (z : Fin M₀) (y : Fin M₁) : ℝ :=
    (X₀ : ℝ)⁻¹ * ∑ x : Fin X₀,
      (sign (timeBit win grp slot π A t (x, z, y)) : ℝ) *
        (sign (timeBit win grp slot π B t (x, z, y)) : ℝ)
  have hX₀_ne : (X₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hX₀)
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM₀)
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM₁)
  have hP_ne : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_eq :
      mean (fun u : OuterSpace X₀ M₀ M₁ P =>
        (sign (timeBit win grp slot π A t u.1) : ℝ) *
          (sign (timeBit win grp slot π B t u.1) : ℝ) * sel u.1.2.1) =
      ((M₀ : ℝ) * M₁)⁻¹ * ∑ zy : Fin M₀ × Fin M₁, sel zy.1 * diffX zy.1 zy.2 := by
    unfold mean
    simp only [OuterSpace, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv]
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hfactor :
        ∑ zy : Fin M₀ × Fin M₁, ∑ x : Fin X₀,
            (sign (timeBit win grp slot π A t (x, zy.1, zy.2)) : ℝ) *
              (sign (timeBit win grp slot π B t (x, zy.1, zy.2)) : ℝ) * sel zy.1 =
          (X₀ : ℝ) * ∑ zy : Fin M₀ × Fin M₁, sel zy.1 * diffX zy.1 zy.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun zy _ => ?_
      dsimp only [diffX]
      rw [← sum_mul]
      field_simp [hX₀_ne]
    rw [hfactor]
    field_simp [hX₀_ne, hM₀_ne, hM₁_ne, hP_ne]
  rw [hmean_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hdiff_le_one : ∀ z y, |diffX z y| ≤ 1 := by
    intro z y
    dsimp only [diffX]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      (X₀ : ℝ)⁻¹ * |∑ x : Fin X₀,
          (sign (timeBit win grp slot π A t (x, z, y)) : ℝ) *
            (sign (timeBit win grp slot π B t (x, z, y)) : ℝ)|
          ≤ (X₀ : ℝ)⁻¹ * ∑ x : Fin X₀,
              |(sign (timeBit win grp slot π A t (x, z, y)) : ℝ) *
                (sign (timeBit win grp slot π B t (x, z, y)) : ℝ)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = (X₀ : ℝ)⁻¹ * ∑ _x : Fin X₀, (1 : ℝ) := by
        congr 1
        refine sum_congr rfl fun x _ => ?_
        cases timeBit win grp slot π A t (x, z, y) <;>
          cases timeBit win grp slot π B t (x, z, y) <;> simp [sign]
      _ = 1 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hX₀_ne]
  have hdiff_good : ∀ zy : Fin M₀ × Fin M₁, zy ∉ badSlotPairs grp slot t S lbl a →
      |diffX zy.1 zy.2| ≤ δ := by
    intro zy hnotbad
    have hgt : a < (slotHits grp slot t S lbl zy.1 zy.2).card := by
      simpa [badSlotPairs] using hnotbad
    have hsub_ne : (slotHits grp slot t S lbl zy.1 zy.2 \ droppedSlotsAt π t).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : slotHits grp slot t S lbl zy.1 zy.2 ⊆ droppedSlotsAt π t :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := (Finset.card_le_card hsub).trans hdrop
      omega
    obtain ⟨s, hs⟩ := hsub_ne
    obtain ⟨hs_hit, hs_notdrop⟩ := mem_sdiff.mp hs
    have hhit : ¬ columnPass S lbl (grp t zy.1 s) (slot t zy.1 zy.2 s) :=
      (mem_filter.mp hs_hit).2
    have hfirst : isFirstSlot π t s = true := by
      have hrep : blockRep π (finProdFinEquiv (t, s)) = finProdFinEquiv (t, s) := by
        by_contra hne
        exact hs_notdrop (mem_filter.mpr ⟨mem_univ _, hne⟩)
      simp [isFirstSlot, hrep]
    have hmemS : (grp t zy.1 s, (slot t zy.1 zy.2 s).1) ∈ S := by
      by_contra hnot
      exact hhit (by simp [columnPass, hnot])
    have hsign_ne : columnSign (lbl ⟨(grp t zy.1 s, (slot t zy.1 zy.2 s).1), hmemS⟩).val
        (slot t zy.1 zy.2 s).2 ≠ 1 := by
      simpa [columnPass, hmemS] using hhit
    have hpar_ne := hlbl ⟨(grp t zy.1 s, (slot t zy.1 zy.2 s).1), hmemS⟩
      (slot t zy.1 zy.2 s).2 hsign_ne
    let vDiff : Fin (G * ρ) → Bool := fun j =>
      timeRowVec grp slot π A t zy.1 zy.2 j ^^ timeRowVec grp slot π B t zy.1 zy.2 j
    have hvDiff_nz : ∃ j : Fin (G * ρ), vDiff j = true := by
      let gIdx : Fin G := ⟨s.val, lt_of_lt_of_le s.isLt hbG⟩
      let iRow : Fin ρ := rowIdx ⟨(grp t zy.1 s, (slot t zy.1 zy.2 s).1), hmemS⟩
      refine ⟨finProdFinEquiv (gIdx, iRow), ?_⟩
      have hlt : gIdx.val < b := s.isLt
      have hs_eq : (⟨gIdx.val, hlt⟩ : Fin b) = s := Fin.ext rfl
      dsimp only [vDiff, timeRowVec]
      simp only [Equiv.symm_apply_apply, hlt, ↓reduceDIte, hs_eq, hfirst, ↓reduceIte]
      revert hpar_ne
      change (columnParity (A (grp t zy.1 s, (slot t zy.1 zy.2 s).1) iRow)
          (slot t zy.1 zy.2 s).2 ≠
        columnParity (B (grp t zy.1 s, (slot t zy.1 zy.2 s).1) iRow)
          (slot t zy.1 zy.2 s).2) → _
      generalize columnParity (A (grp t zy.1 s, (slot t zy.1 zy.2 s).1) iRow)
          (slot t zy.1 zy.2 s).2 = u
      generalize columnParity (B (grp t zy.1 s, (slot t zy.1 zy.2 s).1) iRow)
          (slot t zy.1 zy.2 s).2 = v
      cases u <;> cases v <;> decide
    have hdiff_eq :
        diffX zy.1 zy.2 = (X₀ : ℝ)⁻¹ * ∑ x : Fin X₀, (sign (windowParity win vDiff x) : ℝ) := by
      dsimp only [diffX, timeBit]
      congr 1
      refine sum_congr rfl fun x _ => sign_mul_windowParity win _ _ x
    rw [hdiff_eq]
    exact hwin vDiff hvDiff_nz
  let Bpairs := badSlotPairs grp slot t S lbl a
  calc
    ((M₀ : ℝ) * M₁)⁻¹ * |∑ zy : Fin M₀ × Fin M₁, sel zy.1 * diffX zy.1 zy.2|
        ≤ ((M₀ : ℝ) * M₁)⁻¹ * ∑ zy : Fin M₀ × Fin M₁, |sel zy.1 * diffX zy.1 zy.2| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((M₀ : ℝ) * M₁)⁻¹ * ∑ zy : Fin M₀ × Fin M₁, |diffX zy.1 zy.2| := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun zy _ => ?_) (by positivity)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hsel zy.1) (abs_nonneg _)).trans_eq (one_mul _)
    _ = ((M₀ : ℝ) * M₁)⁻¹ *
          ((∑ zy ∈ Bpairs, |diffX zy.1 zy.2|) + (∑ zy ∈ Bpairsᶜ, |diffX zy.1 zy.2|)) := by
      rw [sum_add_sum_compl]
    _ ≤ ((M₀ : ℝ) * M₁)⁻¹ * ((Bpairs.card : ℝ) * 1 + (Bpairsᶜ.card : ℝ) * δ) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · calc
          ∑ zy ∈ Bpairs, |diffX zy.1 zy.2| ≤ ∑ _zy ∈ Bpairs, (1 : ℝ) :=
            sum_le_sum fun zy _ => hdiff_le_one zy.1 zy.2
          _ = (Bpairs.card : ℝ) * 1 := by rw [sum_const, nsmul_eq_mul]
      · calc
          ∑ zy ∈ Bpairsᶜ, |diffX zy.1 zy.2| ≤ ∑ _zy ∈ Bpairsᶜ, δ :=
            sum_le_sum fun zy hzy => hdiff_good zy (mem_compl.mp hzy)
          _ = (Bpairsᶜ.card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((M₀ : ℝ) * M₁)⁻¹ * (δ * M₀ * M₁ + (M₀ * M₁ : ℝ) * δ) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · simpa [mul_one] using hslot_t
      · have hle : (Bpairsᶜ.card : ℝ) ≤ (M₀ : ℝ) * M₁ := by
          have hc : Bpairsᶜ.card ≤ (univ : Finset (Fin M₀ × Fin M₁)).card :=
            Finset.card_le_card (subset_univ _)
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hc
          exact_mod_cast hc
        exact mul_le_mul_of_nonneg_right hle hδ0
    _ = 2 * δ := by
      field_simp [hM₀_ne, hM₁_ne]
      ring

/-! ### Section 4: Binary encoding of `Fin G` and main Lemma 3a correlation bound -/

/-- One-hot binary encoding `Fin G → (Fin G → Bool)` (injective for every `G : ℕ`). -/
def groupEnc {G : ℕ} (g : Fin G) : Fin G → Bool :=
  fun k => decide (k = g)

lemma groupEnc_injective {G : ℕ} : Function.Injective (groupEnc (G := G)) := by
  intro g₁ g₂ hEq
  have h := congrFun hEq g₁
  simpa [groupEnc] using h

lemma kerPartition_comp_groupEnc {n₀ G : ℕ} (g : Fin n₀ → Fin G) :
    kerPartition (fun i => groupEnc (g i)) = kerPartition g := by
  have hset : Setoid.ker (fun i => groupEnc (g i)) = Setoid.ker g := by
    ext i j
    change groupEnc (g i) = groupEnc (g j) ↔ g i = g j
    exact groupEnc_injective.eq_iff
  unfold kerPartition
  rw [hset]

/-- Helper converting the integer bias bound from `WindowBias.exists_window_bias` into the
real `δ`-bias hypothesis used by `lemma3a_correlation_bound`. -/
lemma window_bias_of_int {X₀ R q : ℕ} {δ : ℝ} (hX₀ : 0 < X₀) (hq : 0 < q)
    (hqδ : (q : ℝ)⁻¹ ≤ δ) (win : Fin (X₀ + R) → Bool)
    (hbias : ∀ v : Fin R → Bool, (∃ i, v i = true) →
      (q : ℤ) * |∑ x : Fin X₀, sign (windowParity win v x)| ≤ X₀) :
    ∀ v : Fin R → Bool, (∃ i, v i = true) →
      |(X₀ : ℝ)⁻¹ * ∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ δ := by
  intro v hv
  have h1 : (q : ℝ) * |∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ (X₀ : ℝ) := by
    have hcast : ((q : ℤ) * |∑ x : Fin X₀, sign (windowParity win v x)| : ℝ) ≤ (X₀ : ℝ) := by
      exact_mod_cast hbias v hv
    simpa [Int.cast_sum] using hcast
  have hXpos : (0 : ℝ) < (X₀ : ℝ) := Nat.cast_pos.mpr hX₀
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h2 : (X₀ : ℝ)⁻¹ * |∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ (q : ℝ)⁻¹ := by
    rw [inv_mul_le_iff₀ hXpos]
    have h3 : |∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ (X₀ : ℝ) / (q : ℝ) :=
      (le_div_iff₀' hqpos).mpr h1
    simpa [div_eq_mul_inv, mul_comm] using h3
  exact h2.trans hqδ

/-- **Lemma 3a finite pairwise correlation bound** for the repeated-query-removed walk table. -/
theorem lemma3a_correlation_bound
    {w r b G L ρ h X₀ M₀ M₁ d a : ℕ} {P G_aux K : Type}
    [Fintype P] [Nonempty P] [Fintype G_aux] [AddCommGroup G_aux]
    [Fintype K] [Nonempty K] {δ : ℝ}
    (hr : 0 < r) (hdvd : r ∣ w) (ha : 0 < a) (hbG : b ≤ G)
    (hX₀ : 0 < X₀) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (grp : GroupSchedule w M₀ b G)
    (hgrp_rank : ∀ zs : Fin w → Fin M₀, rank (kerPartition (walkGroups grp zs)) < 2 * w)
    (slot : SlotSchedule w M₀ M₁ b L h)
    (hslot : ∀ t : Fin w, ∀ S : ColumnMarks G L, S.card = d → ∀ lbl : S → ColumnLabel h,
      ((badSlotPairs grp slot t S lbl a).card : ℝ) ≤ δ * M₀ * M₁)
    (win : Fin (X₀ + G * ρ) → Bool)
    (hwin : ∀ v : Fin (G * ρ) → Bool, (∃ i, v i = true) →
      |(X₀ : ℝ)⁻¹ * ∑ x : Fin X₀, (sign (windowParity win v x) : ℝ)| ≤ δ)
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P))
    (shiftTbl : K → (Fin r → G_aux))
    (hA : OpNormLe (avgPermOp walkPerm - unifOp) (δ ^ 2))
    (hB : OpNormLe (shiftOp (X := OuterSpace X₀ M₀ M₁ P) (shiftDist shiftTbl) - projH) δ)
    (A B : ColumnPayload G L ρ h) (hsep : d ≤ (blockDiff A B).card) :
    |corr (walkTable win grp slot walkPerm hr shiftTbl A)
          (walkTable win grp slot walkPerm hr shiftTbl B)| ≤
      (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) *
        (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - 2 * w / a) := by
  have : Nonempty (OuterSpace X₀ M₀ M₁ P) :=
    ⟨((⟨0, hX₀⟩, ⟨0, hM₀⟩, ⟨0, hM₁⟩), Classical.arbitrary P)⟩
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr hsep
  obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
  obtain ⟨rowIdx, lbl, hlbl⟩ := exists_marking_of_blockDiff A B S hSsub
  let lowRank : Finset (SlotPartition (w * b)) := univ.filter fun π => rank π < 2 * w
  let coarsen (π : SlotPartition (w * b)) : Finset (SlotPartition (w * b)) :=
    univ.filter fun σ => π ≤ σ ∧ rank σ < 2 * w
  let fTerm (π σ : SlotPartition (w * b)) (χ : Fin (w * b) → Fin G → Bool)
      (t : Fin w) (u : OuterSpace X₀ M₀ M₁ P) : ℝ :=
    (sign (timeBit win grp slot π A t u.1) : ℝ) *
      (sign (timeBit win grp slot π B t u.1) : ℝ) *
      (∏ s : Fin b, slotSign σ χ (finProdFinEquiv (t, s)) (groupEnc (grp t u.1.2.1 s)))
  -- Pointwise decomposition of the sign product over `π ∈ lowRank`, `σ ∈ coarsen π`, and `χ`.
  have hpoint : ∀ addr : WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w,
      (sign (walkTable win grp slot walkPerm hr shiftTbl A addr) : ℝ) *
        (sign (walkTable win grp slot walkPerm hr shiftTbl B addr) : ℝ) =
      ∑ π ∈ lowRank, ∑ σ ∈ coarsen π,
        (mobius π σ : ℝ) * (((2 : ℝ) ^ (w * b * G))⁻¹ *
          ∑ χ : Fin (w * b) → Fin G → Bool,
            ∏ t : Fin w, fTerm π σ χ t
              (walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2) t)) := by
    intro addr
    let zs := walkZ walkPerm hr shiftTbl addr
    let g := walkGroups grp zs
    let π₀ := kerPartition g
    have hπ₀_rank : rank π₀ < 2 * w := hgrp_rank zs
    have hπ₀_mem : π₀ ∈ lowRank := mem_filter.mpr ⟨mem_univ _, hπ₀_rank⟩
    have hsum_pi :
        (sign (walkTable win grp slot walkPerm hr shiftTbl A addr) : ℝ) *
          (sign (walkTable win grp slot walkPerm hr shiftTbl B addr) : ℝ) =
        ∑ π ∈ lowRank,
          (if π₀ = π then (1 : ℝ) else 0) *
            ((sign (fixedWalkTable win grp slot walkPerm hr shiftTbl π A addr) : ℝ) *
              (sign (fixedWalkTable win grp slot walkPerm hr shiftTbl π B addr) : ℝ)) := by
      rw [Finset.sum_eq_single π₀]
      · simp [walkTable, π₀, g, zs]
      · intro π _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd hπ₀_mem hnot
    rw [hsum_pi]
    refine sum_congr rfl fun π _ => ?_
    have hker_enc : kerPartition (fun i => groupEnc (g i)) = π₀ :=
      kerPartition_comp_groupEnc g
    have hrank_enc : rank (kerPartition (fun i => groupEnc (g i))) < 2 * w := by
      rw [hker_enc]; exact hπ₀_rank
    have hexp := kerPartition_indicator_expansion (n₀ := w * b) (m := G) (K := 2 * w)
      π (fun i => groupEnc (g i)) hrank_enc
    rw [hker_enc] at hexp
    rw [hexp, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, mul_assoc, sum_mul]
    congr 2
    refine sum_congr rfl fun χ _ => ?_
    rw [sign_fixedWalkTable, sign_fixedWalkTable, ← prod_mul_distrib]
    have hslot_prod :
        (∏ j : Fin (w * b), slotSign σ χ j (groupEnc (g j))) =
        ∏ t : Fin w, ∏ s : Fin b,
          slotSign σ χ (finProdFinEquiv (t, s))
            (groupEnc (grp t (walkVertex walkPerm hr addr.1 addr.2.1 (shiftTbl ∘ addr.2.2) t).1.2.1 s)) := by
      rw [← Equiv.prod_comp finProdFinEquiv (fun j : Fin (w * b) => slotSign σ χ j (groupEnc (g j))),
        Fintype.prod_prod_type]
      refine prod_congr rfl fun t _ => prod_congr rfl fun s _ => ?_
      simp [g, walkGroups, zs, walkZ]
    rw [hslot_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => by dsimp only [fTerm]; ring
  -- Average over walk addresses and rewrite each `(π, σ, χ)` term via `walk_avg_prod_eq_walkOp`.
  have hcorr_eq :
      corr (walkTable win grp slot walkPerm hr shiftTbl A)
           (walkTable win grp slot walkPerm hr shiftTbl B) =
      ∑ π ∈ lowRank, ∑ σ ∈ coarsen π,
        (mobius π σ : ℝ) * (((2 : ℝ) ^ (w * b * G))⁻¹ *
          ∑ χ : Fin (w * b) → Fin G → Bool,
            uInner (fun _ => 1)
              (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1))) := by
    unfold corr
    simp_rw [hpoint]
    rw [Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp_rw [← mul_sum, mul_left_comm ((Fintype.card (WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) : ℝ)⁻¹)]
    congr 2
    rw [Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    exact walk_avg_prod_eq_walkOp walkPerm shiftTbl hr (fTerm π σ χ)
  -- Bound each `(π, σ, χ)` expectation using `WalkBound.walk_expectation_bound`.
  let walkBnd : ℝ := (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - 2 * w / a)
  have hterm_bnd : ∀ π ∈ lowRank, ∀ σ : SlotPartition (w * b), ∀ χ : Fin (w * b) → Fin G → Bool,
      |uInner (fun _ => 1)
        (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1))| ≤ walkBnd := by
    intro π hπ σ χ
    have hπ_rank : rank π < 2 * w := (mem_filter.mp hπ).2
    refine walk_expectation_bound walkPerm (shiftDist shiftTbl)
      (shiftDist_nonneg shiftTbl) (shiftDist_sum_eq_one shiftTbl)
      hr hδ0 hδ1 hA hB hdvd (fTerm π σ χ) ?_ ?_
    · intro t u
      dsimp only [fTerm]
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have h1 : |(sign (timeBit win grp slot π A t u.1) : ℝ)| = 1 := by
        cases timeBit win grp slot π A t u.1 <;> simp [sign]
      have h2 : |(sign (timeBit win grp slot π B t u.1) : ℝ)| = 1 := by
        cases timeBit win grp slot π B t u.1 <;> simp [sign]
      have h3 : ∏ s : Fin b,
          |slotSign σ χ (finProdFinEquiv (t, s)) (groupEnc (grp t u.1.2.1 s))| = 1 :=
        prod_eq_one fun s _ => abs_slotSign σ χ _ _
      rw [h1, h2, h3]
      norm_num
    · refine le_trans (card_le_card ?_) (card_badTimes_le π ha hπ_rank)
      intro t ht
      rw [mem_filter] at ht ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hle
      push Not at hle
      have hsel_le : ∀ z : Fin M₀,
          |∏ s : Fin b, slotSign σ χ (finProdFinEquiv (t, s)) (groupEnc (grp t z s))| ≤ 1 := by
        intro z
        rw [Finset.abs_prod]
        exact le_of_eq (prod_eq_one fun s _ => abs_slotSign σ χ _ _)
      have hm := abs_mean_timeFactor_le (P := P) hbG hX₀ hM₀ hM₁ hδ0 win hwin grp slot π A B
        S rowIdx lbl hlbl t (hslot t S hScard lbl) hle _ hsel_le
      linarith [ht.2]
  -- Sum the triangle-inequality bounds over `π`, `σ`, and `χ`.
  have hlow_card : (lowRank.card : ℝ) ≤ (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) := by
    have h := card_rank_lt_bound (w * b) (2 * w)
    exact_mod_cast h
  have hcoarsen_card : ∀ π : SlotPartition (w * b),
      ((coarsen π).card : ℝ) ≤ (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) := by
    intro π
    have hsub : coarsen π ⊆ lowRank := fun σ hσ =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hlow_card
  rw [hcorr_eq]
  calc
    |∑ π ∈ lowRank, ∑ σ ∈ coarsen π,
        (mobius π σ : ℝ) * (((2 : ℝ) ^ (w * b * G))⁻¹ *
          ∑ χ : Fin (w * b) → Fin G → Bool,
            uInner (fun _ => 1)
              (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1)))|
        ≤ ∑ π ∈ lowRank, |∑ σ ∈ coarsen π,
            (mobius π σ : ℝ) * (((2 : ℝ) ^ (w * b * G))⁻¹ *
              ∑ χ : Fin (w * b) → Fin G → Bool,
                uInner (fun _ => 1)
                  (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1)))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ π ∈ lowRank, ∑ σ ∈ coarsen π,
          |(mobius π σ : ℝ) * (((2 : ℝ) ^ (w * b * G))⁻¹ *
            ∑ χ : Fin (w * b) → Fin G → Bool,
              uInner (fun _ => 1)
                (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1)))| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ π ∈ lowRank, ∑ _σ ∈ coarsen π, (((2 * w).factorial : ℝ) * walkBnd) := by
      refine sum_le_sum fun π hπ => sum_le_sum fun σ hσ => ?_
      rw [abs_mul, abs_mul]
      have hmob : |(mobius π σ : ℝ)| ≤ ((2 * w).factorial : ℝ) :=
        abs_mobius_le_factorial (le_of_lt (mem_filter.mp hσ).2.2)
      have hchi :
          |((2 : ℝ) ^ (w * b * G))⁻¹| *
              |∑ χ : Fin (w * b) → Fin G → Bool,
                uInner (fun _ => 1)
                  (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1))| ≤
            walkBnd := by
        calc
          |((2 : ℝ) ^ (w * b * G))⁻¹| *
              |∑ χ : Fin (w * b) → Fin G → Bool,
                uInner (fun _ => 1)
                  (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1))|
              ≤ |((2 : ℝ) ^ (w * b * G))⁻¹| *
                  ∑ χ : Fin (w * b) → Fin G → Bool,
                    |uInner (fun _ => 1)
                      (walkOp walkPerm (shiftDist shiftTbl) hr w (fTerm π σ χ) (fun _ => 1))| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ |((2 : ℝ) ^ (w * b * G))⁻¹| * ∑ _χ : Fin (w * b) → Fin G → Bool, walkBnd :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hterm_bnd π hπ σ χ) (abs_nonneg _)
          _ = (∑ _χ : Fin (w * b) → Fin G → Bool, |((2 : ℝ) ^ (w * b * G))⁻¹|) * walkBnd := by
            rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
          _ = walkBnd := by
            rw [sum_abs_isConstOn_binChar_coeff (w * b) G, one_mul]
      exact mul_le_mul hmob hchi (by positivity) (by positivity)
    _ = ∑ π ∈ lowRank, ((coarsen π).card : ℝ) * (((2 * w).factorial : ℝ) * walkBnd) := by
      refine sum_congr rfl fun π _ => ?_
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _π ∈ lowRank,
          ((1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) * (((2 * w).factorial : ℝ) * walkBnd)) := by
      refine sum_le_sum fun π _ => ?_
      exact mul_le_mul_of_nonneg_right (hcoarsen_card π) (by positivity)
    _ = (lowRank.card : ℝ) *
          ((1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) * (((2 * w).factorial : ℝ) * walkBnd)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) *
          ((1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (2 * w) * (((2 * w).factorial : ℝ) * walkBnd)) :=
      mul_le_mul_of_nonneg_right hlow_card (by positivity)
    _ = (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) *
          (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - 2 * w / a) := by
      dsimp only [walkBnd]
      have h4w : 4 * w = 2 * w + 2 * w := by omega
      rw [h4w, pow_add]
      ring

#check lemma3a_correlation_bound
#print axioms lemma3a_correlation_bound

end
end AdaptiveMCSP
