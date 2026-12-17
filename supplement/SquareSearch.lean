import SquareSampler

/-!
Search with a signed separable certificate. Bounds concern the explicit charge
in `search`, not a simulation of bit arithmetic. `search_factor` uses a
nontrivial congruence of squares; the construction of such a witness from the
number-field diagnostics is a separate, arithmetic obligation.
-/
namespace SquareSearch
open Moment

abbrev Pair := Point × Point
abbrev Score := Test Point Point
variable {F G : Field} {X K : Nat} {e f : Rat}

def Bounded (F : Field) (u : Point → Rat) := ∀ x ∈ support F.law, 0 ≤ u x ∧ u x ≤ 1

inductive Feature (F : Field) : (Point → Rat) → Prop where
  | one : Feature F unitRow
  | row (r : Row) (mem : r ∈ F.rows) (bound : Bounded F r.value) : Feature F r.value

/-- The index is an upper bound on the ℓ¹ mass of nonconstant coefficients.
A row can itself be a product of smoothness and congruence indicators. -/
inductive Expansion (F G : Field) : Score → Rat → Prop where
  | const (c : Rat) : Expansion F G (fun _ _ => c) 0
  | term {u v} : Feature F u → Feature G v → Expansion F G (fun x y => u x * v y) 1
  | add {p q a b} : Expansion F G p a → Expansion F G q b →
      Expansion F G (fun x y => p x y + q x y) (a+b)
  | scale (c : Rat) {p a} : Expansion F G p a → Expansion F G (fun x y => c * p x y) (c.abs * a)

private theorem mean_bounds {s : Dist Point} {u : Point → Rat} (hs : Law s)
    (h : ∀ x ∈ support s, 0 ≤ u x ∧ u x ≤ 1) : 0 ≤ avg s u ∧ avg s u ≤ 1 := by
  have lo := avg_mono hs.weights (f := fun _ => 0) (g := u) fun x hx => (h x hx).1
  have hi := avg_mono hs.weights (f := u) (g := fun _ => 1) fun x hx => (h x hx).2
  rw [hs.const] at lo hi
  exact ⟨lo, hi⟩

private theorem feature_spec (h : Certified F X K e) {u} (hu : Feature F u) :
    Near (drift F.d e) (avg (F.run X).1 u) (avg F.law u) ∧
    (0 ≤ avg (F.run X).1 u ∧ avg (F.run X).1 u ≤ 1) ∧
    (0 ≤ avg F.law u ∧ avg F.law u ≤ 1) := by
  have s := sample_spec h
  have l : Law F.law := box_law h.positive _ _
  cases hu with
  | one =>
    have he := h.tolerance
    have hd : 0 ≤ drift F.d e := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    rw [s.law.mass, l.mass]; unfold Near; grind
  | row r mem bound => exact ⟨s.moments r mem, mean_bounds s.law (fun x hx => bound x (s.source hx)),
      mean_bounds l bound⟩

theorem Near.scale {a x y : Rat} (h : Near a x y) (c : Rat) :
    Near (c.abs * a) (c*x) (c*y) := by
  unfold Near at *
  by_cases hc : 0 ≤ c
  · rw [Rat.abs_of_nonneg hc]
    have := Rat.mul_le_mul_of_nonneg_left h.1 hc
    have := Rat.mul_le_mul_of_nonneg_left h.2 hc
    grind
  · have hn : 0 ≤ -c := by grind
    rw [Rat.abs_of_nonpos (by grind)]
    have := Rat.mul_le_mul_of_nonneg_left h.1 hn
    have := Rat.mul_le_mul_of_nonneg_left h.2 hn
    grind

private theorem Near.product {a b x y u v : Rat} (ha : Near a x y) (hb : Near b u v)
    (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : Near (a+b) (x*u) (y*v) := by
  have h₁ := ha.scale u
  have h₂ := hb.scale y
  rw [Rat.abs_of_nonneg hu.1, Rat.mul_comm u x, Rat.mul_comm u y] at h₁
  rw [Rat.abs_of_nonneg hy.1] at h₂
  have ht := h₁.trans h₂
  have he : 0 ≤ a := by unfold Near at ha; grind
  have hf : 0 ≤ b := by unfold Near at hb; grind
  have := Rat.mul_le_mul_of_nonneg_right hu.2 he
  have := Rat.mul_le_mul_of_nonneg_right hy.2 hf
  unfold Near at ht ⊢; grind

variable {p : Score} {a : Rat}

theorem Expansion.transfer (hp : Expansion F G p a) (h : Certified F X K e)
    (g : Certified G X K f) :
    Near (a * (drift F.d e + drift G.d f)) (joint (F.run X).1 (G.run X).1 p)
      (joint F.law G.law p) := by
  induction hp with
  | const c =>
    have lc (s t : Dist Point) (hs : Law s) (ht : Law t) : joint s t (fun _ _ => c) = c := by
      simp only [joint, ht.const, hs.const]
    rw [lc _ _ (sample_spec h).law (sample_spec g).law,
      lc F.law G.law (box_law h.positive _ _) (box_law g.positive _ _)]
    unfold Near; grind
  | term hu hv =>
    obtain ⟨h₁, _, hy⟩ := feature_spec h hu
    obtain ⟨h₂, hu, _⟩ := feature_spec g hv
    rw [joint_term, joint_term, Rat.one_mul]
    exact h₁.product h₂ hu hy
  | add _ _ ih₁ ih₂ =>
    rw [joint_add, joint_add, Rat.add_mul]
    unfold Near at *; grind
  | scale c _ ih =>
    rw [joint_scale, joint_scale, Rat.mul_assoc]
    exact ih.scale c

def pairs (s t : Dist Point) : List Pair := (support s).flatMap fun x => (support t).map (x, ·)

private theorem pair_mem {s t : Dist Point} {z : Pair} :
    z ∈ pairs s t ↔ z.1 ∈ support s ∧ z.2 ∈ support t := by
  cases z; simp [pairs]

private theorem pair_size (s t : Dist Point) : (pairs s t).length = s.length * t.length := by
  induction s with
  | nil => simp [pairs, support]
  | cons a s ih =>
    simp only [pairs, support, List.map_cons, List.flatMap_cons, List.length_append,
      List.length_map, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

/-- Full candidate length is charged even if `find?` terminates early. -/
def search (F G : Field) (X C : Nat) (accept : Pair → Bool) : Option Pair × Nat :=
  let s := F.run X
  let t := G.run X
  let l := pairs s.1 t.1
  (l.find? accept, s.2 + t.2 + C * l.length)

def total (F G : Field) (X K C : Nat) :=
  F.budget X K + G.budget X K + C * (F.capacity * G.capacity)

theorem search_spec (h : Certified F X K e) (g : Certified G X K f)
    (hp : Expansion F G p a) (margin : a * (drift F.d e + drift G.d f) < joint F.law G.law p)
    (accept : Pair → Bool) (C : Nat)
    (good : ∀ x ∈ support F.law, ∀ y ∈ support G.law, 0 < p x y → accept (x,y) = true) :
    (search F G X C accept).2 ≤ total F G X K C ∧
    ∃ z, (search F G X C accept).1 = some z ∧ accept z = true ∧
      InBox F.A F.d F.origin z.1 ∧ InBox G.A G.d G.origin z.2 := by
  have s := sample_spec h
  have t := sample_spec g
  constructor
  · simp only [search, total, pair_size]
    exact Nat.add_le_add (Nat.add_le_add s.cost t.cost)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul s.size t.size))
  · simp only [search]
    cases he : (pairs (F.run X).1 (G.run X).1).find? accept with
    | some z =>
      obtain ⟨hx, hy⟩ := pair_mem.mp (List.mem_of_find?_eq_some he)
      exact ⟨z, rfl, List.find?_some he, (box_mem _ _ _ _).mp (s.source hx),
        (box_mem _ _ _ _).mp (t.source hy)⟩
    | none =>
      have hn : joint (F.run X).1 (G.run X).1 p ≤ 0 := by
        apply avg_nonpos s.law.weights
        intro x hx
        apply avg_nonpos t.law.weights
        intro y hy
        have hx' : x.1 ∈ support (F.run X).1 := List.mem_map_of_mem hx
        have hy' : y.1 ∈ support (G.run X).1 := List.mem_map_of_mem hy
        have hno := List.find?_eq_none.mp he (x.1, y.1) (pair_mem.mpr ⟨hx', hy'⟩)
        exact Rat.not_lt.mp fun pos => hno (good _ (s.source hx') _ (t.source hy') pos)
      have := (hp.transfer h g).2
      grind

/-- A pair of residues produced by subsequent algebraic processing. -/
def Squares (N : Nat) (z : Int × Int) :=
  (N : Int) ∣ z.1*z.1 - z.2*z.2 ∧ ¬ (N : Int) ∣ z.1-z.2 ∧ ¬ (N : Int) ∣ z.1+z.2

def divisor (N : Nat) (z : Int × Int) := Nat.gcd N (z.1-z.2).natAbs

def Proper (N d : Nat) := 1 < d ∧ d < N ∧ d ∣ N

instance (N d : Nat) : Decidable (Proper N d) := by unfold Proper; infer_instance

theorem gcd_split {N : Nat} (hn : 1 < N) {z : Int × Int} (hz : Squares N z) :
    Proper N (divisor N z) := by
  have hd (x : Int) : N ∣ x.natAbs ↔ (N : Int) ∣ x := by
    simpa using (Int.natAbs_dvd_natAbs (a := (N : Int)) (b := x))
  obtain ⟨he, h₁, h₂⟩ := hz
  rw [show z.1*z.1 - z.2*z.2 = (z.1-z.2)*(z.1+z.2) by grind, ← hd, Int.natAbs_mul] at he
  have ne : Nat.gcd N (z.1-z.2).natAbs ≠ 1 := by
    intro hc
    exact h₂ ((hd _).mp (Nat.Coprime.dvd_of_dvd_mul_left hc he))
  have lt : Nat.gcd N (z.1-z.2).natAbs ≠ N := fun eq =>
    h₁ ((hd _).mp (Nat.gcd_eq_left_iff_dvd.mp eq))
  have dvd := Nat.gcd_dvd_left N (z.1-z.2).natAbs
  have pos := Nat.gcd_pos_of_pos_left (z.1-z.2).natAbs (show 0 < N by omega)
  exact ⟨by unfold divisor; omega, Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) dvd) lt, dvd⟩

def factor (F G : Field) (X C N : Nat) (extract : Pair → Int × Int) : Option Nat × Nat :=
  let d := fun z => divisor N (extract z)
  let result := search F G X C (fun z => decide (Proper N (d z)))
  (result.1.map d, result.2 + C)

theorem search_factor (h : Certified F X K e) (g : Certified G X K f)
    (hp : Expansion F G p a) (margin : a * (drift F.d e + drift G.d f) < joint F.law G.law p)
    (C N : Nat) (hn : 1 < N) (extract : Pair → Int × Int)
    (witness : ∀ x ∈ support F.law, ∀ y ∈ support G.law, 0 < p x y → Squares N (extract (x,y))) :
    (factor F G X C N extract).2 ≤ total F G X K C + C ∧
      ∃ d, (factor F G X C N extract).1 = some d ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  obtain ⟨hc, z, hz, ha, _, _⟩ := search_spec h g hp margin
    (fun z => decide (Proper N (divisor N (extract z)))) C
    (fun x hx y hy pos => decide_eq_true (gcd_split hn (witness x hx y hy pos)))
  refine ⟨Nat.add_le_add_right hc _, divisor N (extract z), ?_, of_decide_eq_true ha⟩
  simp only [factor, hz, Option.map_some]

#print axioms Expansion.transfer
#print axioms search_spec
#print axioms gcd_split
#print axioms search_factor
end SquareSearch
