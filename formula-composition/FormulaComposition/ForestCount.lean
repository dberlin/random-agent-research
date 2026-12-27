module

public import FormulaComposition.Atoms
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Finset

variable {α : Type}

/-- No constant leaves. -/
inductive Pure : Formula α → Prop where
  | lit (v : α) (p : Bool) : Pure (.lit v p)
  | fork (b : Bool) {l r : Formula α} (hl : Pure l) (hr : Pure r) : Pure (.gate b l r)

theorem Pure.pos {f : Formula α} (h : Pure f) : 1 ≤ f.leaves := by
  induction h with
  | lit => exact le_rfl
  | fork b hl hr il ir => rw [Formula.leaves_gate]; omega

private def Reduced (f : Formula α) : Prop := Pure f ∨ ∃ b, f = .const b

private theorem reduceGate (b : Bool) (l r : Formula α) (hl : Reduced l) (hr : Reduced r) :
    ∃ g, Reduced g ∧ g.leaves ≤ l.leaves + r.leaves ∧
      ∀ x, g.eval x = (Formula.gate b l r).eval x := by
  rcases hl with h | ⟨c, rfl⟩
  · rcases hr with k | ⟨c, rfl⟩
    · exact ⟨.gate b l r, .inl (.fork b h k), by simp, fun _ => rfl⟩
    · by_cases e : b = c
      · exact ⟨l, .inl h, Nat.le_add_right _ _, by subst c; cases b <;>
          simp [Formula.gate, Formula.eval]⟩
      · exact ⟨.const c, .inr ⟨c, rfl⟩, Nat.zero_le _, by cases b <;> cases c <;>
          simp_all [Formula.gate, Formula.eval]⟩
  · by_cases e : b = c
    · exact ⟨r, hr, Nat.le_add_left _ _, by subst c; cases b <;>
        simp [Formula.gate, Formula.eval]⟩
    · exact ⟨.const c, .inr ⟨c, rfl⟩, Nat.zero_le _, by cases b <;> cases c <;>
        simp_all [Formula.gate, Formula.eval]⟩

private theorem reduce (f : Formula α) :
    ∃ g, Reduced g ∧ g.leaves ≤ f.leaves ∧ ∀ x, g.eval x = f.eval x := by
  induction f with
  | const b => exact ⟨_, .inr ⟨b, rfl⟩, le_rfl, fun _ => rfl⟩
  | lit v p => exact ⟨_, .inl (.lit v p), le_rfl, fun _ => rfl⟩
  | and l r il ir | or l r il ir =>
    obtain ⟨u, hu, lu, eu⟩ := il
    obtain ⟨v, hv, lv, ev⟩ := ir
    have step (b : Bool) : ∃ g, Reduced g ∧ g.leaves ≤ (Formula.gate b l r).leaves ∧
        ∀ x, g.eval x = (Formula.gate b l r).eval x := by
      obtain ⟨g, hg, lg, eg⟩ := reduceGate b u v hu hv
      refine ⟨g, hg, by rw [Formula.leaves_gate]; exact lg.trans (Nat.add_le_add lu lv), ?_⟩
      intro x; rw [eg]; cases b <;> simp [Formula.gate, Formula.eval, eu, ev]
    first | exact step true | exact step false

variable [DecidableEq α] [Fintype α]

/-- Height-bounded pure formulas, without quotienting by semantic equivalence. -/
def pureTrees (α : Type) [DecidableEq α] [Fintype α] : ℕ → Finset (Formula α)
  | 0 => ∅
  | n + 1 =>
    let t := pureTrees α n
    univ.image (fun p : α × Bool => Formula.lit p.1 p.2) ∪
      (univ ×ˢ (t ×ˢ t)).image (fun p : Bool × Formula α × Formula α =>
        Formula.gate p.1 p.2.1 p.2.2)

theorem Pure.mem {f : Formula α} (h : Pure f) (s : ℕ) (hs : f.leaves ≤ s) :
    f ∈ pureTrees α s := by
  induction h generalizing s with
  | lit v p =>
    cases s with
    | zero => simp [Formula.leaves] at hs
    | succ n => exact mem_union_left _ (mem_image.mpr ⟨(v, p), mem_univ _, rfl⟩)
  | @fork b l r hl hr il ir =>
    rw [Formula.leaves_gate] at hs
    have pl := hl.pos
    have pr := hr.pos
    cases s with
    | zero => omega
    | succ n =>
      exact mem_union_right _ (mem_image.mpr ⟨(b, l, r), mem_product.mpr
        ⟨mem_univ _, mem_product.mpr ⟨il n (by omega), ir n (by omega)⟩⟩, rfl⟩)

/-- Kraft-style counting: literals use mass 1/8, the two gates use at most
2·(1/4)². This avoids both a parser and an asymptotic Catalan estimate. -/
theorem pure_mass (n : ℕ) (q : ℝ) (hq : 0 < q) (hα : (Fintype.card α : ℝ) ≤ q) :
    ∑ f ∈ pureTrees α n, (1 / (16 * q)) ^ f.leaves ≤ 1 / 4 := by
  let w : Formula α → ℝ := fun f => (1 / (16 * q)) ^ f.leaves
  have hw : ∀ f, 0 ≤ w f := fun f => by unfold w; positivity
  induction n with
  | zero => norm_num [pureTrees]
  | succ n ih =>
    let t := pureTrees α n
    let l : α × Bool → Formula α := fun p => .lit p.1 p.2
    let g : Bool × Formula α × Formula α → Formula α := fun p => .gate p.1 p.2.1 p.2.2
    have hl : ∑ f ∈ univ.image l, w f ≤ 1 / 8 := by
      calc
        _ ≤ ∑ p : α × Bool, w (l p) := sum_image_le_of_nonneg (fun _ _ => hw _)
        _ = (Fintype.card α : ℝ) * 2 * (1 / (16 * q)) := by simp [w, l, Formula.leaves]
        _ ≤ _ := by field_simp; linarith
    have hg : ∑ f ∈ (univ ×ˢ (t ×ˢ t)).image g, w f ≤ 1 / 8 := by
      have hn := sum_nonneg (s := t) (fun f _ => hw f)
      change ∑ f ∈ t, w f ≤ 1 / 4 at ih
      calc
        _ ≤ ∑ p ∈ univ ×ˢ (t ×ˢ t), w (g p) := sum_image_le_of_nonneg (fun _ _ => hw _)
        _ = 2 * ((∑ f ∈ t, w f) * ∑ f ∈ t, w f) := by
          simp only [sum_product, w, g, Formula.leaves_gate, pow_add, ← Finset.mul_sum,
            ← Finset.sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
          ring
        _ ≤ _ := by nlinarith
    have hi := sum_union_inter (s₁ := univ.image l) (s₂ := (univ ×ˢ (t ×ˢ t)).image g) (f := w)
    have hn := sum_nonneg (s := univ.image l ∩ (univ ×ˢ (t ×ˢ t)).image g) (fun f _ => hw f)
    change ∑ f ∈ univ.image l ∪ (univ ×ˢ (t ×ˢ t)).image g, w f ≤ 1 / 4
    linarith

/-- All atoms are covered even if the original tree contained arbitrarily
many free constants. Only formulas at or below the leaf budget are retained. -/
def atomCover (α : Type) [DecidableEq α] [Fintype α] (s : ℕ) : Finset (Formula α) :=
  insert (.const false) (insert (.const true) ((pureTrees α s).filter fun f => f.leaves ≤ s))

theorem atomCover_complete {s : ℕ} (a : Atom α s) :
    ∃ f ∈ atomCover α s, ∀ x, f.eval x = a.val.eval x := by
  obtain ⟨f, hf, hl, he⟩ := reduce a.val
  refine ⟨f, ?_, he⟩
  rcases hf with h | ⟨b, rfl⟩
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨h.mem s (hl.trans a.property), hl.trans a.property⟩))
  · cases b <;> simp [atomCover]

theorem atomCover_card {s : ℕ} (hs : 1 ≤ s) (q : ℝ) (hq : 1 ≤ q)
    (hα : (Fintype.card α : ℝ) ≤ q) :
    ((atomCover α s).card : ℝ) ≤ (16 * q) ^ s := by
  have hq0 : 0 < q := by linarith
  let t := (pureTrees α s).filter (fun f => f.leaves ≤ s)
  have hp : 1 ≤ 16 * q := by linarith
  have ht : (t.card : ℝ) * (1 / (16 * q)) ^ s ≤ 1 / 4 := by
    calc
      _ = ∑ _f ∈ t, (1 / (16 * q)) ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ t, (1 / (16 * q)) ^ f.leaves := sum_le_sum fun f hf =>
        pow_le_pow_of_le_one (by positivity) (one_div_le_one_div_of_le (by norm_num) hp |>.trans
          (by norm_num)) (mem_filter.mp hf).2
      _ ≤ ∑ f ∈ pureTrees α s, (1 / (16 * q)) ^ f.leaves :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := pure_mass s q (by linarith) hα
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at ht
  have hbig : 16 * q ≤ (16 * q) ^ s := by
    simpa using pow_le_pow_right₀ hp hs
  have hcard : (atomCover α s).card ≤ t.card + 1 + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  have hreal : ((atomCover α s).card : ℝ) ≤ (t.card : ℝ) + 1 + 1 := by exact_mod_cast hcard
  linarith

/-- Ordered, padded forests. Repetition is allowed, so a product may use the
same atom more than once. This is useful for amplified approximants. -/
def forestCover (α : Type) [DecidableEq α] [Fintype α] (s : ℕ) : ℕ → Finset (List (Formula α))
  | 0 => {[]}
  | d + 1 => (atomCover α s ×ˢ forestCover α s d).image (fun p => p.1 :: p.2)

omit [DecidableEq α] [Fintype α] in
def wordSign (w : List (Formula α)) (x : α → Bool) : ℝ :=
  (w.map fun f => boolSign (f.eval x)).prod

omit [DecidableEq α] [Fintype α] in
@[simp] theorem abs_wordSign (w : List (Formula α)) (x : α → Bool) : |wordSign w x| = 1 := by
  induction w with
  | nil => simp [wordSign]
  | cons f w ih =>
    change |boolSign (f.eval x) * wordSign w x| = 1
    rw [abs_mul, abs_boolSign, ih, one_mul]

theorem forestCover_complete {s d : ℕ} (L : Forest α s) (hl : L.length ≤ d) :
    ∃ w ∈ forestCover α s d, ∀ x, wordSign w x = forestSign L x := by
  induction d generalizing L with
  | zero =>
    have h : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L; exact ⟨[], mem_singleton_self _, fun _ => rfl⟩
  | succ d ih =>
    cases L with
    | nil =>
      obtain ⟨w, hw, ew⟩ := ih [] (Nat.zero_le _)
      refine ⟨.const false :: w, mem_image.mpr ⟨(.const false, w),
        mem_product.mpr ⟨mem_insert_self _ _, hw⟩, rfl⟩, fun x => ?_⟩
      change (1 : ℝ) * wordSign w x = _
      rw [one_mul, ew]
    | cons a L =>
      obtain ⟨w, hw, ew⟩ := ih L (Nat.le_of_succ_le_succ hl)
      obtain ⟨f, hf, ef⟩ := atomCover_complete a
      refine ⟨f :: w, mem_image.mpr ⟨(f, w), mem_product.mpr ⟨hf, hw⟩, rfl⟩, fun x => ?_⟩
      change boolSign (f.eval x) * wordSign w x = _
      rw [ef, ew, forestSign_cons]

theorem forestCover_card {s : ℕ} (hs : 1 ≤ s) (q : ℝ) (hq : 1 ≤ q)
    (hα : (Fintype.card α : ℝ) ≤ q) (d : ℕ) :
    ((forestCover α s d).card : ℝ) ≤ (16 * q) ^ (s * d) := by
  induction d with
  | zero => simp [forestCover]
  | succ d ih =>
    rw [forestCover]
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product, Nat.cast_mul, Nat.mul_succ, pow_add, mul_comm]
    exact mul_le_mul ih (atomCover_card hs q hq hα) (Nat.cast_nonneg _) (by positivity)

end FormulaComposition
