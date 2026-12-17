import SquareBoxes

/-!
Each count returns a rational estimate and an explicit natural-number charge.
The search only runs the cheaper branch at each level. The charge also counts
one unit per compression pass and per leaf point, not operations on rationals.
-/
namespace SquareSearch
open Moment

variable {α : Type}

def Near (e x y : Rat) := x ≤ y + e ∧ y ≤ x + e

theorem Near.symm {e x y : Rat} (h : Near e x y) : Near e y x := ⟨h.2, h.1⟩

theorem Near.trans {e f x y z : Rat} (h : Near e x y) (g : Near f y z) :
    Near (e + f) x z := by unfold Near at *; grind

theorem Law.const {s : Dist α} (h : Law s) (c : Rat) : avg s (fun _ => c) = c := by
  have := avg_scale s c unitRow
  rw [h.mass] at this
  simpa only [unitRow, Rat.mul_one] using this

theorem avg_mono {s : Dist α} (h : Nonneg s) {f g : α → Rat}
    (hf : ∀ x ∈ support s, f x ≤ g x) : avg s f ≤ avg s g := by
  induction s with
  | nil => exact Rat.le_refl
  | cons a s ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have hb := Rat.mul_le_mul_of_nonneg_left (hf a.1 (by simp [support])) (h a (by simp))
    rw [avg_cons, avg_cons]; grind

theorem Law.near {s : Dist α} (h : Law s) {e : Rat} {f g : α → Rat}
    (hf : ∀ x ∈ support s, Near e (f x) (g x)) : Near e (avg s f) (avg s g) := by
  have h₁ := avg_mono h.weights (f := f) (g := fun x => g x + e) (fun x hx => (hf x hx).1)
  have h₂ := avg_mono h.weights (f := g) (g := fun x => f x + e) (fun x hx => (hf x hx).2)
  rw [avg_add, h.const] at h₁ h₂
  exact ⟨h₁, h₂⟩

abbrev Counter := Nat → Point → Rat × Nat

structure Row where
  value : Point → Rat
  narrow : Counter
  wide : Counter

def Row.query (r : Row) (X k : Nat) : Point → Rat × Nat :=
  if 2^k ≤ X / 2^k then r.narrow k else r.wide k

structure Field where
  A : Nat
  d : Nat
  origin : Point
  rows : List Row

def Field.law (F : Field) := box F.A F.d F.origin

def Field.capacity (F : Field) := (F.rows.length + 1) * F.A

def Field.Valid (F : Field) (k : Nat) (x : Point) :=
  support (box F.A k x) ⊆ support F.law

/-- Assumptions are local to subboxes of this field, not all integer translates.
No accuracy or cost premise is required of the unused branch. -/
structure Certified (F : Field) (X K : Nat) (e : Rat) : Prop where
  positive : 0 < F.A
  tolerance : 0 ≤ e
  narrow : ∀ r ∈ F.rows, ∀ k < F.d, 2^k ≤ X / 2^k → ∀ x, F.Valid k x →
    (r.narrow k x).1 = avg (box F.A k x) r.value ∧ (r.narrow k x).2 ≤ K * (1 + 2^k)
  wide : ∀ r ∈ F.rows, ∀ k < F.d, X / 2^k < 2^k → ∀ x, F.Valid k x →
    Near e (r.wide k x).1 (avg (box F.A k x) r.value) ∧
      (r.wide k x).2 ≤ K * (1 + X / 2^k)

variable {F : Field} {X K k : Nat} {e : Rat}

private theorem Certified.query (h : Certified F X K e) {r : Row} (hr : r ∈ F.rows)
    (hk : k < F.d) {x : Point} (hx : F.Valid k x) :
    Near e (r.query X k x).1 (avg (box F.A k x) r.value) ∧
      (r.query X k x).2 ≤ K * (1 + scale X (2^k)) := by
  unfold Row.query scale
  split
  · rename_i hn
    obtain ⟨he, hc⟩ := h.narrow r hr k hk hn x hx
    rw [he, Nat.min_eq_left hn]
    have := h.tolerance
    exact ⟨by unfold Near; grind, hc⟩
  · rename_i hn
    rw [Nat.min_eq_right (by omega)]
    exact h.wide r hr k hk (by omega) x hx

/-- Materialize an entire row before Gaussian elimination. -/
private def tabulate (xs : List Point) (q : Point → Rat × Nat) : (Point → Rat) × Nat :=
  let table := xs.map fun x => (x, q x)
  (fun x => ((table.lookup x).getD (0, 0)).1, (table.map fun z => z.2.2).sum)

private theorem tabulate_at {xs : List Point} {x : Point} (hx : x ∈ xs) (q : Point → Rat × Nat) :
    (tabulate xs q).1 x = (q x).1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : x = a
    · simp [tabulate, he, List.lookup_cons]
    · have hb : (x == a) = false := by simp [he]
      simpa [tabulate, List.lookup_cons, hb] using ih ((List.mem_cons.mp hx).resolve_left he)

private theorem sum_bound (xs : List α) (c : α → Nat) (n : Nat) (hc : ∀ x ∈ xs, c x ≤ n) :
    (xs.map c).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := ih fun x hx => hc x (by simp [hx])
    have := hc a (by simp)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

private def tables (F : Field) (X k : Nat) (s : Dist Point) :=
  F.rows.map fun r => tabulate (support s) (r.query X k)

private def shrink (F : Field) (X k : Nat) (s : Dist Point) : Dist Point × Nat :=
  let t := tables F X k s
  (compress (t.map Prod.fst) s, (t.map Prod.snd).sum)

def Field.rate (F : Field) (K : Nat) := F.rows.length * ((F.rows.length + 1) * 4) * K

private theorem shrink_spec (h : Certified F X K e) (hk : k < F.d) {s : Dist Point}
    (hs : Law s) (hv : ∀ x ∈ support s, F.Valid k x) (hl : s.length ≤ (F.rows.length + 1) * 4) :
    let t := shrink F X k s
    Law t.1 ∧ support t.1 ⊆ support s ∧ t.1.length ≤ F.rows.length + 1 ∧
    t.2 ≤ F.rate K * (1 + scale X (2^k)) ∧
    ∀ r ∈ F.rows, Near (e+e) (avg (mix t.1 (box F.A k)) r.value)
      (avg (mix s (box F.A k)) r.value) := by
  let fs := (tables F X k s).map Prod.fst
  have cs := compress_spec fs s hs.weights
  have ht : Law (compress fs s) := ⟨cs.weights, (compress_mass fs s hs.weights).trans hs.mass⟩
  refine ⟨ht, cs.source, ?_, ?_, ?_⟩
  · simpa only [shrink, fs, tables, List.length_map, List.length_cons] using cs.size
  · let n := K * (1 + scale X (2^k))
    have hc (r : Row) (hr : r ∈ F.rows) : (tabulate (support s) (r.query X k)).2 ≤
        ((F.rows.length + 1) * 4) * n := by
      have hq := sum_bound (support s) (fun x => (r.query X k x).2) n
        (fun x hx => (h.query hr hk (hv x hx)).2)
      simp only [tabulate, support, List.map_map, List.length_map, Function.comp_def] at hq ⊢
      exact Nat.le_trans hq (Nat.mul_le_mul_right _ hl)
    simp only [shrink, tables, List.map_map, Function.comp_def, Field.rate, Nat.mul_assoc]
    simp only [n, Nat.mul_assoc] at hc
    exact sum_bound _ _ _ hc
  · intro r hr
    let g := (tabulate (support s) (r.query X k)).1
    have hg : g ∈ fs := List.mem_map_of_mem (List.mem_map_of_mem hr)
    have hq (x : Point) (hx : x ∈ support s) : Near e (g x) (avg (box F.A k x) r.value) := by
      rw [show g x = _ from tabulate_at hx (r.query X k)]
      exact (h.query hr hk (hv x hx)).1
    have ha := (ht.near (fun x hx => hq x (cs.source hx))).symm
    rw [cs.moments g (List.mem_cons_of_mem _ hg)] at ha
    rw [mix_avg, mix_avg]
    exact ha.trans (hs.near hq)

/-- No call to `box`: only children of retained origins are ever counted. -/
def descend (F : Field) (X : Nat) : Nat → Dist Point → Dist Point × Nat
  | 0, s => let t := mix s (leaves F.A); (t, t.length)
  | k+1, s =>
    let t := shrink F X k (mix s (split F.A k))
    let u := descend F X k t.1
    (u.1, u.2 + t.2 + 1)

def Field.run (F : Field) (X : Nat) := descend F X F.d (start F.origin)

def drift (k : Nat) (e : Rat) := (k : Rat) * (e + e)

private theorem descend_spec (h : Certified F X K e) (hk : k ≤ F.d) {s : Dist Point}
    (hs : Law s) (hv : ∀ x ∈ support s, F.Valid k x) (hl : s.length ≤ F.rows.length + 1) :
    let t := descend F X k s
    Law t.1 ∧ support t.1 ⊆ support (mix s (box F.A k)) ∧ t.1.length ≤ F.capacity ∧
    t.2 ≤ F.capacity + k + F.rate K * (k + schedule X k) ∧
    ∀ r ∈ F.rows, Near (drift k e) (avg t.1 r.value) (avg (mix s (box F.A k)) r.value) := by
  induction k generalizing s with
  | zero =>
    have hn : (mix s (leaves F.A)).length ≤ F.capacity := by
      rw [mix_length _ _ _ (leaves_length _)]
      exact Nat.mul_le_mul_right _ hl
    refine ⟨hs.mix (leaves_law h.positive), List.Subset.refl _, hn, ?_, ?_⟩
    · simpa [descend, schedule] using hn
    · intro r _; simp [descend, box, drift, Near, Rat.zero_mul, Rat.add_zero]
  | succ k ih =>
    let children := mix s (split F.A k)
    have hc : Law children := hs.mix (split_law _ _)
    have hcsize : children.length ≤ (F.rows.length + 1) * 4 := by
      rw [show children.length = s.length * 4 from mix_length _ _ 4 (fun _ => rfl)]
      exact Nat.mul_le_mul_right _ hl
    have hcvalid (x : Point) (hx : x ∈ support children) : F.Valid k x := by
      obtain ⟨o, ho, hx⟩ := mix_mem.mp hx
      exact fun _ hp => hv o ho (mix_mem.mpr ⟨x, hx, hp⟩)
    obtain ⟨ht, sub, sz, cost, moments⟩ := shrink_spec h hk hc hcvalid hcsize
    obtain ⟨hu, subu, szu, costu, momentsu⟩ := ih (by omega) ht (fun x hx => hcvalid x (sub hx)) sz
    refine ⟨hu, ?_, szu, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, hp⟩ := mix_mem.mp (subu hp)
      obtain ⟨o, ho, hx⟩ := mix_mem.mp (sub hx)
      exact mix_mem.mpr ⟨o, ho, mix_mem.mpr ⟨x, hx, hp⟩⟩
    · simp only [descend, schedule, Nat.mul_add, Nat.mul_one] at cost costu ⊢
      unfold children at cost costu
      omega
    · intro r hr
      have hm := (momentsu r hr).trans (moments r hr)
      have he : avg (mix children (box F.A k)) r.value = avg (mix s (box F.A (k+1))) r.value := by
        simp only [children, box, mix_avg]
      rw [he, show drift k e + (e + e) = drift (k+1) e by
        unfold drift; rw [Rat.natCast_add]; change _ = ((_ : Rat) + 1) * _; grind] at hm
      exact hm

def Field.budget (F : Field) (X K : Nat) :=
  F.capacity + F.d + F.rate K * (F.d + 4 * (X.sqrt + 1))

structure Sample (F : Field) (X K : Nat) (e : Rat) : Prop where
  law : Law (F.run X).1
  source : support (F.run X).1 ⊆ support F.law
  size : (F.run X).1.length ≤ F.capacity
  cost : (F.run X).2 ≤ F.budget X K
  moments : ∀ r ∈ F.rows, Near (drift F.d e) (avg (F.run X).1 r.value) (avg F.law r.value)

theorem sample_spec (h : Certified F X K e) : Sample F X K e := by
  have hv : ∀ x ∈ support (start F.origin), F.Valid F.d x := by
    intro x hx; simp [support, start] at hx; subst x; exact List.Subset.refl _
  obtain ⟨ht, sub, size, cost, moments⟩ := descend_spec h (Nat.le_refl _) (start_law _) hv
    (by simp [start])
  refine ⟨ht, ?_, size, Nat.le_trans cost (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (all_widths X F.d) _)) _), ?_⟩
  · intro p hp
    obtain ⟨x, hx, hm⟩ := mix_mem.mp (sub hp)
    simp [support, start] at hx; subst x; exact hm
  · intro r hr
    simpa only [Field.run, Field.law, mix_avg, start, avg_cons, avg_nil, Rat.one_mul,
      Rat.add_zero] using moments r hr

#print axioms sample_spec
end SquareSearch
