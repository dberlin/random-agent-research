import Std

/-!
Finite rational moment compression. `compress` scans a weighted list once,
maintaining at most one more atom than the number of prescribed moments.
The input need not be normalized and can contain repeated states or zero weights.
All algorithms below are executable; no operation-count or bit-cost model is assumed.
-/

namespace Moment

variable {α β : Type}

abbrev Atom (α : Type) := α × Rat
abbrev Dist (α : Type) := List (Atom α)
abbrev Rows (α : Type) := List (α → Rat)

def avg (s : Dist α) (f : α → Rat) : Rat :=
  s.foldr (fun a r => a.2 * f a.1 + r) 0

def Nonneg (s : Dist α) : Prop := ∀ a ∈ s, 0 ≤ a.2

def Matches (rows : Rows α) (s t : Dist α) : Prop :=
  ∀ f ∈ rows, avg s f = avg t f

@[simp] theorem avg_nil (f : α → Rat) : avg [] f = 0 := rfl
@[simp] theorem avg_cons (a : Atom α) (s : Dist α) (f : α → Rat) :
    avg (a :: s) f = a.2 * f a.1 + avg s f := rfl

theorem avg_append (s t : Dist α) (f : α → Rat) :
    avg (s ++ t) f = avg s f + avg t f := by
  induction s with
  | nil => simp [Rat.zero_add]
  | cons a s ih => simp only [List.cons_append, avg_cons, ih, Rat.add_assoc]

theorem avg_add (s : Dist α) (f g : α → Rat) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  induction s with
  | nil => simp [Rat.add_zero]
  | cons a s ih => simp only [avg_cons, ih]; grind

theorem avg_scale (s : Dist α) (c : Rat) (f : α → Rat) :
    avg s (fun x => c * f x) = c * avg s f := by
  induction s with
  | nil => simp [Rat.mul_zero]
  | cons a s ih => simp only [avg_cons, ih]; grind

theorem avg_right (s : Dist α) (f : α → Rat) (c : Rat) :
    avg s (fun x => f x * c) = avg s f * c := by
  rw [Rat.mul_comm (avg s f), ← avg_scale]
  exact congrArg (avg s) (funext fun x => Rat.mul_comm _ _)

theorem avg_nonpos {s : Dist α} (hs : Nonneg s) (f : α → Rat)
    (hf : ∀ a ∈ s, f a.1 ≤ 0) : avg s f ≤ 0 := by
  induction s with
  | nil => exact Rat.le_refl
  | cons a s ih =>
    have h := Rat.mul_le_mul_of_nonneg_left (hf a (by simp)) (hs a (by simp))
    have t := ih (fun b hb => hs b (by simp [hb])) (fun b hb => hf b (by simp [hb]))
    rw [avg_cons, Rat.mul_zero] at * <;> grind

private abbrev Marked (α : Type) := List (Atom α × Rat)
private def signed (d : Marked α) : Dist α := d.map fun z => (z.1.1, z.2)
private def base (d : Marked α) : Dist α := d.map Prod.fst

private theorem signed_zero (s : Dist α) (f : α → Rat) :
    avg (signed (s.map fun a => (a, 0))) f = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change 0 * f a.1 + avg (signed (s.map fun a => (a, 0))) f = 0
    rw [ih, Rat.zero_mul, Rat.add_zero]

private theorem retained {p : β → Bool} {r : List β} {f g : β}
    (h : r.find? p = some f) (hg : g ∈ r) : g = f ∨ g ∈ r.eraseP p := by
  obtain ⟨hp, a, b, rfl, hn⟩ := List.find?_eq_some_iff_append.mp h
  rw [List.eraseP_append_right _ (by simpa using hn), List.eraseP_cons_of_pos hp]
  simp only [List.mem_append, List.mem_cons] at hg ⊢
  grind

section Elimination
variable [DecidableEq α]

-- Materialize each projected row before the next pivot. Otherwise nested
-- closures can recompute the same entries exponentially often.
private def cache (s : Dist α) (f : α → Rat) : α → Rat :=
  let values := s.map fun a => (a.1, f a.1)
  fun x => (values.lookup x).getD 0

private theorem cache_at {s : Dist α} (f : α → Rat) {a : Atom α} (ha : a ∈ s) :
    cache s f a.1 = f a.1 := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    by_cases h : a.1 = b.1
    · simp [cache, h, List.lookup_cons]
    · have hab : a ≠ b := fun e => h (congrArg Prod.fst e)
      have ht := ih ((List.mem_cons.mp ha).resolve_left hab)
      have he : (a.1 == b.1) = false := by simp [h]
      simpa [cache, List.lookup_cons, he] using ht

private theorem projected (d : Marked α) (g f : α → Rat) (c : Rat) :
    avg (signed d) (cache (base d) (fun y => g y - c * f y)) =
      avg (signed d) g - c * avg (signed d) f := by
  have eq : avg (signed d) (cache (base d) (fun y => g y - c * f y)) =
      avg (signed d) (fun y => g y - c * f y) := by
    generalize he : base d = s
    have h : ∀ z ∈ d, z.1 ∈ s := by subst s; intro z hz; exact List.mem_map_of_mem hz
    clear he
    induction d with
    | nil => rfl
    | cons z d ih =>
      simp only [signed, List.map_cons, avg_cons] at ih ⊢
      rw [cache_at _ (h z (by simp)), ih (fun u hu => h u (by simp [hu]))]
  rw [eq]
  clear eq
  induction d with
  | nil => simp [signed, Rat.mul_zero, Rat.sub_self]
  | cons z d ih => simp only [signed, List.map_cons, avg_cons] at ih ⊢; grind

-- One free variable is set to +1. Back substitution never changes it.
private def direction (rows : Rows α) : Dist α → Marked α
  | [] => []
  | a :: s =>
    let nz := fun f : α → Rat => decide (f a.1 ≠ 0)
    match rows.find? nz with
    | none => (a, 1) :: s.map fun b => (b, 0)
    | some f =>
      let reduced := (rows.eraseP nz).map fun g =>
        cache s (fun y => g y - (g a.1 / f a.1) * f y)
      let d := direction reduced s
      (a, -(avg (signed d) f / f a.1)) :: d

private theorem direction_spec (s : Dist α) (rows : Rows α) (h : rows.length < s.length) :
    base (direction rows s) = s ∧
    (∃ z ∈ direction rows s, 0 < z.2) ∧
    ∀ g ∈ rows, avg (signed (direction rows s)) g = 0 := by
  induction s generalizing rows with
  | nil => simp at h
  | cons a s ih =>
    let nz := fun f : α → Rat => decide (f a.1 ≠ 0)
    rw [direction]
    dsimp only
    cases hp : rows.find? nz with
    | none =>
      dsimp only
      refine ⟨by simp [base, Function.comp_def], ⟨(a, 1), by simp, show (0 : Rat) < 1 by decide⟩, ?_⟩
      intro g hg
      have zero : g a.1 = 0 := by simpa [nz] using List.find?_eq_none.mp hp g hg
      change 1 * g a.1 + avg (signed (s.map fun b => (b, 0))) g = 0
      rw [zero, signed_zero, Rat.mul_zero, Rat.add_zero]
    | some f =>
      dsimp only
      let reduced := (rows.eraseP nz).map fun g =>
        cache s (fun y => g y - (g a.1 / f a.1) * f y)
      let d := direction reduced s
      have hf : f a.1 ≠ 0 := by simpa [nz] using List.find?_some hp
      have small : reduced.length < s.length := by
        have hm := List.mem_of_find?_eq_some hp
        have hn := List.length_pos_of_mem hm
        simp only [reduced, List.length_map, List.length_eraseP_of_mem hm (List.find?_some hp)]
        simp only [List.length_cons] at h
        omega
      obtain ⟨hb, ⟨z, hz, hpos⟩, hzro⟩ := ih reduced small
      change base d = s at hb
      change base ((a, -(avg (signed d) f / f a.1)) :: d) = a :: s ∧ _
      refine ⟨congrArg (List.cons a) hb, ⟨z, List.mem_cons_of_mem _ hz, hpos⟩, ?_⟩
      intro g hg
      change -(avg (signed d) f / f a.1) * g a.1 + avg (signed d) g = 0
      rcases retained hp hg with rfl | hmem
      · have hc := Rat.div_mul_cancel (a := avg (signed d) g) hf
        grind
      · have he : avg (signed d) (cache s (fun y => g y - (g a.1 / f a.1) * f y)) = 0 :=
          hzro _ (List.mem_map_of_mem hmem)
        rw [← hb, projected] at he
        simp only [Rat.div_def] at he ⊢
        grind

end Elimination

private def ratios (d : Marked α) : List Rat :=
  (d.filter (fun z => decide (0 < z.2))).map fun z => z.1.2 / z.2

private def stepSize (d : Marked α) : Rat := (ratios d).min?.getD 0

private theorem ratio_spec (d : Marked α) (h : ∃ z ∈ d, 0 < z.2) :
    (∃ z ∈ d, 0 < z.2 ∧ stepSize d * z.2 = z.1.2) ∧
    ∀ z ∈ d, 0 < z.2 → stepSize d * z.2 ≤ z.1.2 := by
  have mem (z : Atom α × Rat) (hz : z ∈ d) (hp : 0 < z.2) : z.1.2 / z.2 ∈ ratios d :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hz, decide_eq_true hp⟩)
  unfold stepSize
  cases he : (ratios d).min? with
  | none =>
    obtain ⟨z, hz, hp⟩ := h
    have := mem z hz hp
    rw [List.min?_eq_none_iff.mp he] at this
    contradiction
  | some t =>
    obtain ⟨ht, hm⟩ := List.min?_eq_some_iff.mp he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hz, hp⟩ := List.mem_filter.mp hz
    have hp' := of_decide_eq_true hp
    refine ⟨⟨z, hz, hp', Rat.div_mul_cancel (Rat.ne_of_gt hp')⟩, ?_⟩
    intro b hb hpos
    have hi := Rat.mul_le_mul_of_nonneg_right (hm _ (mem b hb hpos)) (Rat.le_of_lt hpos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hpos)] at hi
    exact hi

private def shift (t : Rat) (z : Atom α × Rat) : Atom α :=
  (z.1.1, z.1.2 - t * z.2)

private def move (d : Marked α) : Dist α :=
  (d.map (shift (stepSize d))).filter fun a => decide (a.2 ≠ 0)

private theorem move_shorter (d : Marked α) (hp : ∃ z ∈ d, 0 < z.2) :
    (move d).length < (base d).length := by
  obtain ⟨z, hz, _, he⟩ := (ratio_spec d hp).1
  let l := d.map (shift (stepSize d))
  let nz := fun a : Atom α => decide (a.2 ≠ 0)
  have h : (l.filter nz).length ≠ l.length := by
    intro h
    have ht := List.length_filter_eq_length_iff.mp h _ (List.mem_map_of_mem hz)
    simp [nz, shift, he, Rat.sub_self] at ht
  have hn := Nat.lt_of_le_of_ne (List.length_filter_le nz l) h
  simpa only [move, base, nz, l, List.length_map] using hn

private theorem move_nonneg (d : Marked α) (hp : ∃ z ∈ d, 0 < z.2)
    (hw : Nonneg (base d)) : Nonneg (move d) := by
  obtain ⟨⟨z, hz, hpos, he⟩, hm⟩ := ratio_spec d hp
  have hbase (u : Atom α × Rat) (hu : u ∈ d) : 0 ≤ u.1.2 := hw _ (List.mem_map_of_mem hu)
  have ht : 0 ≤ stepSize d := by
    by_cases h : 0 ≤ stepSize d
    · exact h
    · have neg := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp h) hpos
      have := hbase z hz
      grind
  intro a ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  apply (Rat.le_iff_sub_nonneg _ _).mp
  by_cases h : 0 < u.2
  · exact hm _ hu h
  · have hn := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp h) ht
    rw [Rat.mul_zero] at hn
    exact Rat.le_trans hn (hbase u hu)

private theorem move_source (d : Marked α) :
    (move d).map Prod.fst ⊆ (base d).map Prod.fst := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  exact List.mem_map.mpr ⟨z.1, List.mem_map_of_mem hz, rfl⟩

private theorem avg_filter (s : Dist α) (f : α → Rat) :
    avg (s.filter fun a => decide (a.2 ≠ 0)) f = avg s f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.filter_cons]
    split
    · rw [avg_cons, ih, avg_cons]
    · rename_i h
      have hw : a.2 = 0 := by simpa using h
      rw [ih, avg_cons, hw, Rat.zero_mul, Rat.zero_add]

private theorem avg_move (d : Marked α) (f : α → Rat) :
    avg (move d) f = avg (base d) f - stepSize d * avg (signed d) f := by
  unfold move
  rw [avg_filter]
  generalize stepSize d = t
  induction d with
  | nil => simp [base, signed, Rat.mul_zero, Rat.sub_self]
  | cons z d ih => simp only [base, signed, List.map_cons, avg_cons, shift] at ih ⊢; grind

structure Summary (rows : Rows α) (out src : Dist α) : Prop where
  size : out.length ≤ rows.length
  weights : Nonneg out
  source : out.map Prod.fst ⊆ src.map Prod.fst
  moments : Matches rows out src

section Scan
variable [DecidableEq α]

private def insertAtom (rows : Rows α) (s : Dist α) (a : Atom α) : Dist α :=
  if rows.length < (a :: s).length then move (direction rows (a :: s)) else a :: s

private theorem insert_spec (rows : Rows α) (s : Dist α) (a : Atom α)
    (hl : s.length ≤ rows.length) (hw : Nonneg (a :: s)) :
    Summary rows (insertAtom rows s a) (a :: s) := by
  unfold insertAtom
  split
  · rename_i h
    obtain ⟨hb, hp, he⟩ := direction_spec _ _ h
    have ht := move_shorter _ hp
    have hs := move_source (direction rows (a :: s))
    rw [hb] at ht hs
    refine ⟨by simp only [List.length_cons] at ht; omega,
      move_nonneg _ hp (hb.symm ▸ hw), hs, ?_⟩
    intro f hf
    rw [avg_move, hb, he f hf, Rat.mul_zero]
    grind
  · rename_i h
    exact ⟨Nat.le_of_not_lt h, hw, fun _ hx => hx, fun _ _ => rfl⟩

private theorem scan_spec (rows : Rows α) (s t : Dist α)
    (hl : t.length ≤ rows.length) (hw : Nonneg t) (hs : Nonneg s) :
    Summary rows (s.foldl (insertAtom rows) t) (t ++ s) := by
  induction s generalizing t with
  | nil =>
    rw [List.foldl_nil, List.append_nil]
    exact ⟨hl, hw, fun _ hx => hx, fun _ _ => rfl⟩
  | cons a s ih =>
    have ht : Nonneg (a :: t) := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hm
      · exact hs b (by simp)
      · exact hw b hm
    have hi := insert_spec rows t a hl ht
    have hr := ih _ hi.size hi.weights (fun b hb => hs b (by simp [hb]))
    refine ⟨hr.size, hr.weights, ?_, ?_⟩
    · intro x hx
      have hm := hr.source hx
      simp only [List.map_append, List.mem_append] at hm ⊢
      rcases hm with hn | hn
      · have h := hi.source hn
        simp only [List.map_cons, List.mem_cons] at h ⊢
        grind
      · exact Or.inr (List.mem_cons_of_mem _ hn)
    · intro f hf
      rw [List.foldl_cons, hr.moments f hf, avg_append, hi.moments f hf,
          avg_append, avg_cons, avg_cons]
      grind

def unitRow (_ : α) : Rat := 1

/-- Streaming positive quadrature, including the constant row to preserve mass. -/
def compress (features : Rows α) (s : Dist α) : Dist α :=
  s.foldl (insertAtom (unitRow :: features)) []

theorem compress_spec (features : Rows α) (s : Dist α) (hs : Nonneg s) :
    Summary (unitRow :: features) (compress features s) s :=
  scan_spec (unitRow :: features) s [] (Nat.zero_le _) (by simp [Nonneg]) hs

theorem compress_mass (features : Rows α) (s : Dist α) (hs : Nonneg s) :
    avg (compress features s) unitRow = avg s unitRow :=
  (compress_spec features s hs).moments unitRow (by simp)

end Scan

/-- Existence does not need an equality procedure on states. For a
    computable state type use `compress` with the supplied `DecidableEq`. -/
theorem finite_quadrature (features : Rows α) (s : Dist α) (hs : Nonneg s) :
    ∃ t : Dist α, t.length ≤ features.length + 1 ∧ Nonneg t ∧
      t.map Prod.fst ⊆ s.map Prod.fst ∧ avg t unitRow = avg s unitRow ∧ Matches features t s := by
  classical
  have h := compress_spec features s hs
  exact ⟨_, h.size, h.weights, h.source, compress_mass features s hs,
    fun f hf => h.moments f (List.mem_cons_of_mem _ hf)⟩

section Products
variable {γ : Type}

private def cross (s : List α) (t : List β) (op : α → β → γ) : List γ :=
  s.flatMap fun x => t.map (op x)

private theorem cross_size (s : List α) (t : List β) (op : α → β → γ) :
    (cross s t op).length = s.length * t.length := by
  induction s with
  | nil => simp [cross]
  | cons x s ih =>
    simp only [cross, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem cross_mem {s : List α} {t : List β} {op : α → β → γ} {x : α} {y : β}
    (hx : x ∈ s) (hy : y ∈ t) : op x y ∈ cross s t op :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hy⟩

/-- A word denotes a monomial in primitive features. Repetitions are allowed. -/
def word : Rows α → α → Rat
  | [] => unitRow
  | f :: fs => fun x => f x * word fs x

theorem word_append (fs gs : Rows α) (x : α) :
    word (fs ++ gs) x = word fs x * word gs x := by
  induction fs with
  | nil => simp [word, unitRow, Rat.one_mul]
  | cons f fs ih => simp only [List.cons_append, word, ih, Rat.mul_assoc]

/-- Enumerate all nonempty words of length at most k. The empty word is
    supplied separately by `compress`. -/
def lowRows (fs : Rows α) : Nat → Rows α
  | 0 => []
  | k+1 => cross fs (unitRow :: lowRows fs k) fun f g x => f x * g x

theorem lowRows_size (fs : Rows α) (k : Nat) :
    (unitRow :: lowRows fs k).length ≤ (fs.length + 1) ^ k := by
  induction k with
  | zero => simp [lowRows]
  | succ k ih =>
    rw [lowRows, List.length_cons, cross_size, Nat.pow_succ, Nat.mul_comm _ (fs.length + 1),
      Nat.succ_mul]
    have hm := Nat.mul_le_mul_left fs.length ih
    have hp : 0 < (fs.length + 1) ^ k := Nat.pow_pos (by omega)
    omega

theorem word_mem {fs ws : Rows α} (h : ws ⊆ fs) {k : Nat} (hl : ws.length ≤ k) :
    word ws ∈ unitRow :: lowRows fs k := by
  induction ws generalizing k with
  | nil => simp [word]
  | cons f ws ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hf : f ∈ fs := h (by simp)
      have hw : ws ⊆ fs := fun _ hm => h (List.mem_cons_of_mem _ hm)
      have ht := ih hw (Nat.le_of_succ_le_succ hl)
      rw [word, lowRows]
      exact List.mem_cons_of_mem _ (cross_mem (op := fun f g x => f x * g x) hf ht)

abbrev Test (α β : Type) := α → β → Rat

def joint (s : Dist α) (t : Dist β) (p : Test α β) : Rat :=
  avg s fun x => avg t (p x)

theorem joint_add (s : Dist α) (t : Dist β) (p q : Test α β) :
    joint s t (fun x y => p x y + q x y) = joint s t p + joint s t q := by
  simp only [joint, avg_add]

theorem joint_scale (s : Dist α) (t : Dist β) (c : Rat) (p : Test α β) :
    joint s t (fun x y => c * p x y) = c * joint s t p := by
  simp only [joint, avg_scale]

theorem joint_term (s : Dist α) (t : Dist β) (f : α → Rat) (g : β → Rat) :
    joint s t (fun x y => f x * g y) = avg s f * avg t g := by
  simp only [joint, avg_scale, avg_right]

/-- Rational linear combinations of products of independent-field monomials.
    The degree bound is per field, not a bound on their sum. -/
inductive Separable (fs : Rows α) (gs : Rows β) (k : Nat) : Test α β → Prop where
  | term (u : Rows α) (v : Rows β) (hu : u ⊆ fs) (hv : v ⊆ gs)
      (lu : u.length ≤ k) (lv : v.length ≤ k) :
      Separable fs gs k (fun x y => word u x * word v y)
  | add {p q} : Separable fs gs k p → Separable fs gs k q →
      Separable fs gs k (fun x y => p x y + q x y)
  | scale (c : Rat) {p} : Separable fs gs k p → Separable fs gs k (fun x y => c * p x y)

variable {fs : Rows α} {gs : Rows β} {k l : Nat} {p q : Test α β}

theorem Separable.const (fs : Rows α) (gs : Rows β) (k : Nat) (c : Rat) :
    Separable fs gs k (fun _ _ => c) := by
  simpa only [word, unitRow, Rat.mul_one] using
    (Separable.term (fs := fs) (gs := gs) (k := k) [] [] (by simp) (by simp)
      (Nat.zero_le _) (Nat.zero_le _)).scale c

theorem Separable.congr (hp : Separable fs gs k p) (he : ∀ x y, p x y = q x y) :
    Separable fs gs k q := by
  have h : p = q := funext fun x => funext (he x)
  exact h ▸ hp

theorem Separable.mul (hp : Separable fs gs k p) (hq : Separable fs gs l q) :
    Separable fs gs (k + l) (fun x y => p x y * q x y) := by
  induction hp with
  | term u v hu hv lu lv =>
    induction hq with
    | term u' v' hu' hv' lu' lv' =>
      have h := Separable.term (fs := fs) (gs := gs) (k := k+l) (u ++ u') (v ++ v')
        (by simp [hu, hu']) (by simp [hv, hv'])
        (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
      apply h.congr
      intro x y
      rw [word_append, word_append]
      grind
    | add _ _ ih₁ ih₂ =>
      simpa only [Rat.mul_add] using ih₁.add ih₂
    | scale c _ ih =>
      apply (ih.scale c).congr
      intro x y
      grind
  | add _ _ ih₁ ih₂ =>
    simpa only [Rat.add_mul] using ih₁.add ih₂
  | scale c _ ih =>
    simpa only [Rat.mul_assoc] using ih.scale c

theorem Separable.preserved (hp : Separable fs gs k p)
    {s s' : Dist α} {t t' : Dist β}
    (hs : Matches (unitRow :: lowRows fs k) s' s)
    (ht : Matches (unitRow :: lowRows gs k) t' t) :
    joint s' t' p = joint s t p := by
  induction hp with
  | term u v hu hv lu lv =>
    rw [joint_term, joint_term, hs _ (word_mem hu lu), ht _ (word_mem hv lv)]
  | add _ _ ih₁ ih₂ => rw [joint_add, joint_add, ih₁, ih₂]
  | scale _ _ ih => rw [joint_scale, joint_scale, ih]

/-- Candidate pairs are generated only after both independent folds. -/
def candidates [DecidableEq α] [DecidableEq β] (fs : Rows α) (gs : Rows β)
    (k : Nat) (s : Dist α) (t : Dist β) : List (α × β) :=
  cross (compress (lowRows fs k) s) (compress (lowRows gs k) t) fun a b => (a.1, b.1)

theorem candidate_bound [DecidableEq α] [DecidableEq β]
    (fs : Rows α) (gs : Rows β) (k : Nat) {s : Dist α} {t : Dist β}
    (hs : Nonneg s) (ht : Nonneg t) :
    (candidates fs gs k s t).length ≤ (fs.length + 1)^k * (gs.length + 1)^k := by
  rw [candidates, cross_size]
  exact Nat.mul_le_mul
    (Nat.le_trans (compress_spec _ s hs).size (lowRows_size fs k))
    (Nat.le_trans (compress_spec _ t ht).size (lowRows_size gs k))

/-- The score need not equal the acceptance indicator. It suffices that
    rejection forces a nonpositive score on actual input states. -/
theorem twoScan [DecidableEq α] [DecidableEq β]
    {s : Dist α} {t : Dist β} (hs : Nonneg s) (ht : Nonneg t)
    (accept : α × β → Bool) (hp : Separable fs gs k p)
    (lower : ∀ x ∈ s.map Prod.fst, ∀ y ∈ t.map Prod.fst, accept (x,y) = false → p x y ≤ 0)
    (positive : 0 < joint s t p) :
    ∃ z, (candidates fs gs k s t).find? accept = some z ∧ accept z = true ∧
      z.1 ∈ s.map Prod.fst ∧ z.2 ∈ t.map Prod.fst := by
  have cs := compress_spec (lowRows fs k) s hs
  have ct := compress_spec (lowRows gs k) t ht
  cases he : (candidates fs gs k s t).find? accept with
  | some z =>
    have hm := List.mem_of_find?_eq_some he
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hrow
    exact ⟨_, rfl, List.find?_some he, cs.source (List.mem_map_of_mem ha),
      ct.source (List.mem_map_of_mem hb)⟩
  | none =>
    rw [← hp.preserved cs.moments ct.moments] at positive
    apply False.elim
    apply (Rat.not_le.mpr positive)
    apply avg_nonpos cs.weights
    intro a ha
    apply avg_nonpos ct.weights
    intro b hb
    apply lower _ (cs.source (List.mem_map_of_mem ha)) _ (ct.source (List.mem_map_of_mem hb))
    have hm : (a.1, b.1) ∈ candidates fs gs k s t :=
      cross_mem (op := fun a b => (a.1, b.1)) ha hb
    simpa using List.find?_eq_none.mp he _ hm

/-- An individual centered Gram entry has the form of a weighted sum
    of joint relation indicators, with the centering folded into w. -/
def relationSum (indices : List γ) (w : γ → Rat)
    (u : γ → α → Rat) (v : γ → β → Rat) : Test α β :=
  fun x y => indices.foldr (fun i r => w i * (u i x * v i y) + r) 0

theorem relationSum_linear (indices : List γ) (w : γ → Rat)
    (u : γ → α → Rat) (v : γ → β → Rat)
    (hu : ∀ i ∈ indices, u i ∈ fs) (hv : ∀ i ∈ indices, v i ∈ gs) :
    Separable fs gs 1 (relationSum indices w u v) := by
  induction indices with
  | nil => exact Separable.const _ _ _ 0
  | cons i indices ih =>
    have h := Separable.term (fs := fs) (gs := gs) (k := 1) [u i] [v i]
      (by simpa using hu i (by simp)) (by simpa using hv i (by simp)) (by simp) (by simp)
    have ht := ih (fun j hj => hu j (by simp [hj])) (fun j hj => hv j (by simp [hj]))
    apply ((h.scale (w i)).add ht).congr
    intro x y
    simp only [word, unitRow, Rat.mul_one, relationSum, List.foldr_cons]

/-- The numerator of a restricted second moment uses at most four
    features per field: two local conditions and two relation indicators. -/
theorem restricted_square (indices : List γ) (w : γ → Rat)
    (u : γ → α → Rat) (v : γ → β → Rat)
    (hu : ∀ i ∈ indices, u i ∈ fs) (hv : ∀ i ∈ indices, v i ∈ gs)
    (r : Rows α) (s : Rows β) (hr : r ⊆ fs) (hs : s ⊆ gs)
    (lr : r.length ≤ 2) (ls : s.length ≤ 2) :
    Separable fs gs 4 (fun x y =>
      (word r x * word s y) * (relationSum indices w u v x y * relationSum indices w u v x y)) := by
  have h := relationSum_linear indices w u v hu hv
  exact (Separable.term r s hr hs lr ls).mul (h.mul h)

/-- Both the mass of the local event and the conditional second moment
    are preserved. The antecedent on event mass rules out conditioning on
    a null event (Lean assigns a total value even to division by zero). -/
theorem conditional_square [DecidableEq α] [DecidableEq β]
    {s : Dist α} {t : Dist β} (hs : Nonneg s) (ht : Nonneg t)
    (indices : List γ) (w : γ → Rat) (u : γ → α → Rat) (v : γ → β → Rat)
    (hu : ∀ i ∈ indices, u i ∈ fs) (hv : ∀ i ∈ indices, v i ∈ gs)
    (r : Rows α) (z : Rows β) (hr : r ⊆ fs) (hz : z ⊆ gs)
    (lr : r.length ≤ 2) (lz : z.length ≤ 2) :
    let event : Test α β := fun x y => word r x * word z y
    let entry := relationSum indices w u v
    let num : Test α β := fun x y => event x y * (entry x y * entry x y)
    let s' := compress (lowRows fs 4) s
    let t' := compress (lowRows gs 4) t
    0 < joint s t event →
      0 < joint s' t' event ∧ joint s' t' num / joint s' t' event = joint s t num / joint s t event := by
  have cs := (compress_spec (lowRows fs 4) s hs).moments
  have ct := (compress_spec (lowRows gs 4) t ht).moments
  have he := (Separable.term (k := 4) r z hr hz (by omega) (by omega)).preserved cs ct
  have hn := (restricted_square indices w u v hu hv r z hr hz lr lz).preserved cs ct
  dsimp only
  rw [he, hn]
  exact fun h => ⟨h, rfl⟩

end Products

section Counts

/-- Count stream visits and candidate pairs only, not rational arithmetic,
    initial feature construction, or the cost of an acceptance test. -/
def visits [DecidableEq α] [DecidableEq β] (fs : Rows α) (gs : Rows β)
    (k : Nat) (s : Dist α) (t : Dist β) : Nat :=
  s.length + t.length + (candidates fs gs k s t).length

theorem visits_bound [DecidableEq α] [DecidableEq β]
    {fs : Rows α} {gs : Rows β} {s : Dist α} {t : Dist β}
    {u a b k : Nat} (hs : Nonneg s) (ht : Nonneg t)
    (ns : s.length ≤ 2^(2*u+a)) (nt : t.length ≤ 2^(2*u+a))
    (nf : fs.length + 1 ≤ 2^b) (ng : gs.length + 1 ≤ 2^b) (hk : b*k ≤ u) :
    visits fs gs k s t ≤ 3 * 2^(2*u+a) := by
  have hb : (2^b)^k * (2^b)^k ≤ 2^(2*u+a) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.le_trans (candidate_bound fs gs k hs ht)
    (Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left nf k) (Nat.pow_le_pow_left ng k)) hb)
  unfold visits
  omega

theorem beats_quartic {u a : Nat} (h : a + 2 ≤ 2*u) :
    3 * 2^(2*u+a) < (2^u)^4 := by
  calc
    _ < 4 * 2^(2*u+a) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    _ = 2^(2 + (2*u+a)) := (Nat.pow_add 2 2 (2*u+a)).symm
    _ ≤ _ := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Integer grid for the proposed scaling. Put D = d², F = R*f,
    J = R²*f, L = R³*f. Then log₂ A = d⁵F and log₂ U = d⁶J.
    This does not identify the grid with rounded logarithms of a given N. -/
theorem scale_grid (d R f c k : Nat) (h : c*k ≤ d*R) (ha : 2 ≤ d^5*(R*f))
    (hd : 1 ≤ d*R) :
    let a := d^5*(R*f)
    let u := d^6*(R^2*f)
    (c*a)*k ≤ u ∧ a + 2 ≤ 2*u ∧ (R^2*f)^3 = (R^3*f)^2*f := by
  dsimp only
  have hu : d^6*(R^2*f) = (d*R)*(d^5*(R*f)) := by grind
  have h1 := Nat.mul_le_mul_right (d^5*(R*f)) h
  have h2 := Nat.mul_le_mul_right (d^5*(R*f)) hd
  rw [hu]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_right_comm]
    exact h1
  · omega
  · grind

/-- End-to-end finite search statement on the integer grid. The hypotheses
    that still require number theory are explicit: input/feature bounds,
    a positive low-degree score, and the score's implication for acceptance.
    The strict comparison counts visits, not bit operations. -/
theorem twoScan_grid [DecidableEq α] [DecidableEq β]
    {fs : Rows α} {gs : Rows β} {s : Dist α} {t : Dist β} {p : Test α β}
    (d R f c k : Nat) (h : c*k ≤ d*R) (ha : 2 ≤ d^5*(R*f)) (hd : 1 ≤ d*R)
    (hs : Nonneg s) (ht : Nonneg t) (accept : α × β → Bool)
    (hp : Separable fs gs k p)
    (lower : ∀ x ∈ s.map Prod.fst, ∀ y ∈ t.map Prod.fst, accept (x,y) = false → p x y ≤ 0)
    (positive : 0 < joint s t p) :
    let a := d^5*(R*f)
    let u := d^6*(R^2*f)
    s.length ≤ 2^(2*u+a) → t.length ≤ 2^(2*u+a) →
    fs.length + 1 ≤ 2^(c*a) → gs.length + 1 ≤ 2^(c*a) →
    visits fs gs k s t ≤ 3 * 2^(2*u+a) ∧ 3 * 2^(2*u+a) < (2^u)^4 ∧
      ∃ z, (candidates fs gs k s t).find? accept = some z ∧ accept z = true ∧
        z.1 ∈ s.map Prod.fst ∧ z.2 ∈ t.map Prod.fst := by
  obtain ⟨hk, hq, _⟩ := scale_grid d R f c k h ha hd
  intro a u ns nt nf ng
  exact ⟨visits_bound hs ht ns nt nf ng hk, beats_quartic hq,
    twoScan hs ht accept hp lower positive⟩

end Counts

#print axioms compress_spec
#print axioms compress_mass
#print axioms finite_quadrature
#print axioms Separable.preserved
#print axioms twoScan
#print axioms restricted_square
#print axioms conditional_square
#print axioms candidate_bound
#print axioms visits_bound
#print axioms beats_quartic
#print axioms scale_grid
#print axioms twoScan_grid

end Moment
