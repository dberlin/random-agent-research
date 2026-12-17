import Moment

/-!
Reference law of a translated dyadic coefficient box. `box` is a specification,
not an input to the search algorithm. `schedule` accounts for all child widths.
-/
namespace SquareSearch
open Moment

abbrev Point := Int × Int
abbrev support {α : Type} (s : Dist α) := s.map Prod.fst

structure Law {α : Type} (s : Dist α) : Prop where
  weights : Nonneg s
  mass : avg s unitRow = 1

variable {α β : Type}

def mix (s : Dist α) (k : α → Dist β) : Dist β :=
  s.flatMap fun a => (k a.1).map fun b => (b.1, a.2 * b.2)

theorem mix_avg (s : Dist α) (k : α → Dist β) (f : β → Rat) :
    avg (mix s k) f = avg s (fun x => avg (k x) f) := by
  have scale (t : Dist β) (c : Rat) :
      avg (t.map fun b => (b.1, c * b.2)) f = c * avg t f := by
    induction t with
    | nil => simp [Rat.mul_zero]
    | cons b t ih => simp only [List.map_cons, avg_cons, ih, Rat.mul_add, Rat.mul_assoc]
  induction s with
  | nil => rfl
  | cons a s ih => rw [mix, List.flatMap_cons, avg_append, scale, ← mix, ih, avg_cons]

theorem mix_mem {s : Dist α} {k : α → Dist β} {y : β} :
    y ∈ support (mix s k) ↔ ∃ x ∈ support s, y ∈ support (k x) := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, List.mem_map_of_mem hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  · rintro ⟨x, hx, hy⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨(b.1, a.2 * b.2),
      List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩, rfl⟩

theorem mix_length (s : Dist α) (k : α → Dist β) (n : Nat) (h : ∀ x, (k x).length = n) :
    (mix s k).length = s.length * n := by
  induction s with
  | nil => simp [mix]
  | cons a s ih =>
    rw [mix, List.flatMap_cons, List.length_append, List.length_map, h, ← mix, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem Law.mix {s : Dist α} {k : α → Dist β} (hs : Law s) (hk : ∀ x, Law (k x)) :
    Law (SquareSearch.mix s k) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact Rat.mul_nonneg (hs.weights _ hb) ((hk _).weights _ hc)
  · rw [mix_avg, show (fun x => avg (k x) unitRow) = unitRow from funext fun x => (hk x).mass]
    exact hs.mass

def start (o : Point) : Dist Point := [(o, 1)]

theorem start_law (o : Point) : Law (start o) := by
  constructor
  · intro a ha; simp [start] at ha; subst a; exact (show (0 : Rat) ≤ 1 by decide)
  · simp [start, unitRow, Rat.add_zero]

def leaves (A : Nat) (o : Point) : Dist Point :=
  (List.range A).map fun i : Nat => ((o.1 + (i : Int), o.2), (A : Rat)⁻¹)

theorem leaves_length (A : Nat) (o : Point) : (leaves A o).length = A := by simp [leaves]

private theorem constant_mass (l : List α) (f : α → β) (c : Rat) :
    avg (l.map fun x => (f x, c)) unitRow = (l.length : Rat) * c := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a l ih =>
    rw [List.map_cons, avg_cons, ih, List.length_cons, Rat.natCast_add]
    change c * 1 + _ = ((_ : Rat) + 1) * c
    grind

theorem leaves_law {A : Nat} (ha : 0 < A) (o : Point) : Law (leaves A o) := by
  have h : 0 < (A : Rat) := Rat.natCast_pos.mpr ha
  constructor
  · intro a hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · rw [leaves, constant_mass _ (fun i : Nat => (o.1 + (i : Int), o.2)), List.length_range]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt h)

def split (A k : Nat) (o : Point) : Dist Point :=
  let u : Int := ↑(A * 2^k)
  let v : Int := ↑(2^k : Nat)
  [(o, 1/4), ((o.1 + u, o.2), 1/4), ((o.1, o.2 + v), 1/4), ((o.1 + u, o.2 + v), 1/4)]

theorem split_law (A k : Nat) (o : Point) : Law (split A k o) := by
  constructor
  · intro a ha
    simp only [split, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact (show (0 : Rat) ≤ 1/4 by decide +kernel)
  · simp only [split, avg_cons, avg_nil, unitRow]; decide +kernel

def box (A : Nat) : Nat → Point → Dist Point
  | 0 => leaves A
  | k+1 => fun o => mix (split A k o) (box A k)

theorem box_law {A : Nat} (ha : 0 < A) (k : Nat) (o : Point) : Law (box A k o) := by
  induction k generalizing o with
  | zero => exact leaves_law ha o
  | succ k ih => exact (split_law A k o).mix ih

def InBox (A k : Nat) (o p : Point) : Prop :=
  o.1 ≤ p.1 ∧ p.1 < o.1 + ↑(A * 2^k) ∧ o.2 ≤ p.2 ∧ p.2 < o.2 + ↑(2^k : Nat)

instance (A k : Nat) (o p : Point) : Decidable (InBox A k o p) := by unfold InBox; infer_instance

private theorem halves (A k : Nat) (o p : Point) :
    InBox A (k+1) o p ↔ ∃ x ∈ support (split A k o), InBox A k x p := by
  simp only [support, split, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_and_right, exists_or, exists_eq_left, InBox, Nat.pow_succ, Nat.mul_add,
    Nat.mul_two, Int.natCast_add]
  omega

theorem box_mem (A k : Nat) (o p : Point) : p ∈ support (box A k o) ↔ InBox A k o p := by
  induction k generalizing o with
  | zero =>
    cases p
    simp only [box, support, leaves, List.map_map, Function.comp_def, List.mem_map,
      List.mem_range, Prod.mk.injEq, InBox, Nat.pow_zero, Nat.mul_one]
    constructor
    · rintro ⟨i, hi, h⟩; omega
    · rename_i px py
      intro h; exact ⟨(px-o.1).toNat, by omega, by omega⟩
  | succ k ih => simp only [box, mix_mem, ih, halves]

/-- Point mass, not just support: each coefficient pair has exactly the uniform weight. -/
theorem box_point (A k : Nat) (o p : Point) :
    avg (box A k o) (fun x => if x = p then 1 else 0) =
      if InBox A k o p then (A : Rat)⁻¹ * (1/4 : Rat)^k else 0 := by
  induction k generalizing o with
  | zero =>
    have hit (l : List Nat) (hl : l.Nodup) :
        avg (l.map fun i : Nat => ((o.1 + (i : Int), o.2), (A : Rat)⁻¹))
          (fun x => if x = p then 1 else 0) =
        if p ∈ l.map (fun i : Nat => (o.1 + (i : Int), o.2)) then (A : Rat)⁻¹ else 0 := by
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨hne, htl⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, avg_cons, ih htl, List.map_cons]
        by_cases he : (o.1 + (a : Int), o.2) = p
        · subst p
          have hn : (o.1 + (a : Int), o.2) ∉ l.map (fun i : Nat => (o.1 + (i : Int), o.2)) := by
            intro hm
            obtain ⟨i, hi, eq⟩ := List.mem_map.mp hm
            have : i = a := by simp only [Prod.mk.injEq] at eq; omega
            exact hne (this ▸ hi)
          simp [hn, Rat.mul_one, Rat.add_zero]
        · simp [he, Ne.symm he, Rat.mul_zero, Rat.zero_add]
    simp only [← box_mem, box, leaves, hit _ List.nodup_range, support, List.map_map,
      Function.comp_def, Rat.pow_zero, Rat.mul_one]
  | succ k ih =>
    rw [box, mix_avg]
    simp only [split, avg_cons, avg_nil, ih, Rat.pow_succ]
    simp only [InBox, Nat.pow_succ, Nat.mul_two, Nat.mul_add, Int.natCast_add]
    repeat' first | omega | split | grind

/-- Charge the smaller of the projection scan width and the DP scale.
The extra constant per invocation (even when W > X) is charged separately. -/
def scale (X W : Nat) := min W (X / W)

def schedule (X : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => schedule X k + scale X (2^k)

private theorem geometric {X S : Nat} (hs : X ≤ S*S) (k : Nat) :
    (2^k ≤ S → schedule X k < 2^k) ∧
    (S < 2^k → schedule X k + 2*(X/2^k) ≤ 4*S) := by
  induction k with
  | zero => simp only [schedule, Nat.pow_zero, Nat.div_one]; constructor <;> intro h <;> grind
  | succ k ih =>
    have hw : 0 < 2^k := Nat.pow_pos (by decide)
    have hn : scale X (2^k) ≤ 2^k := Nat.min_le_left _ _
    have hd : scale X (2^k) ≤ X / 2^k := Nat.min_le_right _ _
    rw [schedule, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    constructor
    · intro h; have := ih.1 (by omega); omega
    · intro h
      by_cases hsmall : 2^k ≤ S
      · have := ih.1 hsmall
        have hh : X / (2^k * 2) ≤ S := by
          apply (Nat.div_le_iff_le_mul (by omega)).mpr
          have := Nat.mul_le_mul_left S (Nat.le_of_lt h)
          omega
        rw [← Nat.div_div_eq_div_mul] at hh
        omega
      · have := ih.2 (by omega); omega

theorem all_widths (X d : Nat) : schedule X d ≤ 4 * (X.sqrt + 1) := by
  have h := geometric (Nat.le_of_lt (Nat.lt_succ_sqrt X)) d
  omega

#guard schedule 16 6 == 10
#print axioms box_point
#print axioms all_widths
end SquareSearch
