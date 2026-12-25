module

public import SpliceBound
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {X A V I : Type} [Fintype X] {f : A → X → Bool} {mask : I → A → Finset X}
    {q H : ℕ} {s : Finset A} {h : X → Bool} {c : Finset V}
    {w z : V → A} {i j : V → I}

/-- A role records both its donor and the occurrence copied from that donor.
The masks partition the full address space, not just the tested coordinates. -/
structure Assembly (f : A → X → Bool) (mask : I → A → Finset X) (s : Finset A)
    (q H : ℕ) (w : V → A) (i : V → I) (h : X → Bool) : Prop where
  values : ∀ v, w v ∈ s
  disjoint : Pairwise (fun v u => Disjoint (mask (i v) (w v)) (mask (i u) (w u)))
  cover : ∀ x, ∃ v, x ∈ mask (i v) (w v)
  agrees : ∀ v, ∀ x ∈ mask (i v) (w v), h x = f (w v) x
  large : ∀ v, 2 * H * Fintype.card X < q * (mask (i v) (w v)).card

def region (mask : I → A → Finset X) (c : Finset V) (w : V → A) (i : V → I) : Finset X :=
  c.biUnion fun v => mask (i v) (w v)

/-- One valid exchange suffices: the unchanged outside masks have the same complement. -/
theorem Assembly.region_eq (p : Assembly f mask s q H w i h)
    {h' : X → Bool} (r : Assembly f mask s q H z j h')
    (outside : ∀ v ∉ c, mask (i v) (w v) = mask (j v) (z v)) :
    region mask c w i = region mask c z j := by
  have iff_out {a : V → A} {b : V → I} {g : X → Bool}
      (t : Assembly f mask s q H a b g) (x : X) :
      x ∈ region mask c a b ↔ ∀ v ∉ c, x ∉ mask (b v) (a v) := by
    constructor
    · intro hx v hv
      obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (t.disjoint (show u ≠ v from fun eq => hv (eq ▸ hu))) hx
    · intro no
      obtain ⟨v,hv⟩ := t.cover x
      exact mem_biUnion.mpr ⟨v,by_contra fun hn => no v hn hv,hv⟩
  ext x
  rw [iff_out p, iff_out r]
  exact forall_congr' fun v => forall_congr' fun hv => by rw [outside v hv]

/-- Absolute correlations with *other* donors are small separately on every
original occurrence. Repeated copies of the queried donor contribute positively. -/
theorem Assembly.component_test (p : Assembly f mask s q H w i h)
    (hc : Clean f mask q s) (size : c.card ≤ H) {a : A} (ha : a ∈ s) :
    a ∈ c.image w ↔ (H : ℤ) * Fintype.card X <
      (q : ℤ) * dot (region mask c w i) h (f a) := by
  let N : ℤ := Fintype.card X
  let score (v : V) := (q : ℤ) * dot (mask (i v) (w v)) (f (w v)) (f a)
  have hd : (↑c : Set V).PairwiseDisjoint (fun v => mask (i v) (w v)) :=
    fun _ _ _ _ ne => p.disjoint ne
  have split : (q : ℤ) * dot (region mask c w i) h (f a) = ∑ v ∈ c, score v := by
    unfold dot region
    rw [sum_biUnion hd, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold score dot
    congr 1
    exact sum_congr rfl fun x hx => by rw [p.agrees v x hx]
  have miss (v : V) (ne : w v ≠ a) : -N ≤ score v ∧ score v ≤ N := by
    have b := hc _ (p.values v) _ ha ne (i v)
    rw [← abs_of_nonneg (Int.natCast_nonneg q), ← abs_mul] at b
    exact abs_le.mp b
  have hit (v : V) (eq : w v = a) : 2 * (H : ℤ) * N < score v := by
    have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
    have diag : dot (mask (i v) (w v)) (f (w v)) (f a) = (mask (i v) (w v)).card := by
      simp [dot, eq, hs]
    unfold score N
    rw [diag]
    exact_mod_cast p.large v
  have hn : 0 ≤ N := Int.natCast_nonneg _
  have le := mul_le_mul_of_nonneg_right (show (c.card : ℤ) ≤ H by exact_mod_cast size) hn
  rw [split]
  change _ ↔ (H : ℤ) * N < _
  constructor
  · intro mem
    obtain ⟨v,hv,eq⟩ := mem_image.mp mem
    have pos (u : V) (_ : u ∈ c) : 0 ≤ score u + N := by
      by_cases e : w u = a
      · linarith only [hit u e, mul_nonneg (Int.natCast_nonneg H) hn, hn]
      · exact neg_le_iff_add_nonneg.mp (miss u e).1
    have lo := single_le_sum pos hv
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at lo
    linarith only [lo, hit v eq, le, hn]
  · intro high
    by_contra absent
    have up : ∑ v ∈ c, score v ≤ ∑ _v ∈ c, N := sum_le_sum fun v hv =>
      (miss v fun e => absent (mem_image.mpr ⟨v,hv,e⟩)).2
    rw [sum_const, nsmul_eq_mul] at up
    exact high.not_ge (up.trans le)

theorem Assembly.component_eq (p : Assembly f mask s q H w i h)
    (r : Assembly f mask s q H z j h) (hc : Clean f mask q s) (size : c.card ≤ H)
    (same : region mask c w i = region mask c z j) : c.image w = c.image z := by
  ext a
  by_cases ha : a ∈ s
  · rw [p.component_test hc size ha, r.component_test hc size ha, same]
  · exact iff_of_false (fun hw => by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact ha (p.values v)) (fun hz => by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact ha (r.values v))

#check Assembly.component_eq
#print axioms Assembly.component_eq
#print axioms Assembly.region_eq
end
end AdaptiveMCSP
