module

public import ChargedWitness
public import BoxBound

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-- A `p`-box on domain `D` with part index `V` is a partition of `D` into
`V`-indexed parts together with a set of partial tables on each part. -/
structure Box (D V : Type) [Fintype D] [Fintype V] where
  part : V → Finset D
  disj : Pairwise (fun i j => Disjoint (part i) (part j))
  cover : univ.biUnion part = univ
  side : V → Set (D → Bool)

namespace Box
variable {D V : Type} [Fintype D] [Fintype V]

/-- A truth table belongs to a box if on every part it agrees with some table
from that part's side set. -/
def mem (B : Box D V) (f : D → Bool) : Prop :=
  ∀ v, ∃ g ∈ B.side v, ∀ x ∈ B.part v, f x = g x

/-- The unique part of `B` containing `x`. -/
def partOf (B : Box D V) (x : D) : V :=
  (mem_biUnion.mp (B.cover ▸ mem_univ x)).choose

theorem mem_partOf (B : Box D V) (x : D) : x ∈ B.part (B.partOf x) :=
  (mem_biUnion.mp (B.cover ▸ mem_univ x)).choose_spec.2

theorem partOf_eq (B : Box D V) {v : V} {x : D} (hx : x ∈ B.part v) : B.partOf x = v := by
  by_contra ne
  exact disjoint_left.mp (B.disj ne) (B.mem_partOf x) hx

/-- Splice a `V`-indexed tuple of tables along the partition of `B`. -/
def splice (B : Box D V) (w : V → D → Bool) : D → Bool :=
  fun x => w (B.partOf x) x

theorem splice_eq (B : Box D V) (w : V → D → Bool) (v : V) {x : D} (hx : x ∈ B.part v) :
    B.splice w x = w v x := by
  simp only [splice, B.partOf_eq hx]

/-- Every Cartesian product box is closed under splicing along its partition. -/
theorem mem_splice (B : Box D V) (w : V → D → Bool) (hw : ∀ v, B.mem (w v)) :
    B.mem (B.splice w) := by
  intro v
  obtain ⟨g, hg, agree⟩ := hw v v
  exact ⟨g, hg, fun x hx => (B.splice_eq w v hx).trans (agree x hx)⟩

end Box

variable {g L r h X Y d Q w u t : ℕ}

private theorem address_nonempty (P : Type) [Nonempty P] (H : Budget g L r h X Y d Q) :
    Nonempty (Address X Y P) := by
  have hQ : 0 < Q := H.positive
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simpa [e] using H.marks
  have hl : 0 < L := H.columns
  have hx : 0 < X := lt_of_lt_of_le (by positivity) H.windows
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) H.seeds
  exact ⟨((⟨0, hx⟩, ⟨0, hy⟩), Classical.arbitrary P)⟩

/-- End-to-end finite Theorem 2 lower bound: any family of `p`-boxes inside
`allowed` that covers all `witnessCost`-computable functions from
`addressBank X Y w u P` must satisfy the explicit cardinality lower bound on
`Fintype.card G`. No unproved coherence hypothesis remains. -/
theorem box_lower_charged (P V G : Type) [Fintype P] [Nonempty P]
    [Fintype V] [Fintype G]
    (H : Budget g L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t)
    (hv : 2 ≤ Fintype.card V)
    (allowed : Finset (Address X Y P → Bool))
    (boxes : G → Box (Address X Y P) V)
    (large : ∀ b v, (2 * Fintype.card V + 2) * Fintype.card (Address X Y P) <
      Q * ((boxes b).part v).card)
    (sound : ∀ b f, (boxes b).mem f → f ∈ allowed)
    (covers : ∀ f, Cost (addressBank X Y w u P) (witnessCost g L r h X Y w u t) {f} →
      ∃ b, (boxes b).mem f) :
    2 ^ (h * r * (g * L) * Fintype.card V) ≤
      (2 * (Fintype.card V * (2 * Q ^ 2)) + 1) ^ Fintype.card V *
      Fintype.card G ^ (Fintype.card V - 1) *
      allowed.card *
      Fintype.card V ^ Fintype.card V *
      2 ^ ((g * L + h * r * d) * Fintype.card V) := by
  let _ : Nonempty (Address X Y P) := address_nonempty P H
  obtain ⟨Z, zcard, zcost, zcoh⟩ := charged_witness P H hx hy hl
  have hZpos : 0 < Z.card := by
    by_contra hz
    have h0 : Z.card = 0 := Nat.eq_zero_of_not_pos hz
    rw [h0, zero_mul] at zcard
    exact absurd zcard (not_le_of_gt (Nat.two_pow_pos _))
  obtain ⟨f₀, hf₀⟩ := card_pos.mp hZpos
  obtain ⟨b₀, _⟩ := covers f₀ (zcost f₀ hf₀)
  let lab : (Address X Y P → Bool) → G := fun f =>
    if hf : ∃ b, (boxes b).mem f then hf.choose else b₀
  have lab_mem : ∀ f ∈ Z, (boxes (lab f)).mem f := by
    intro f hf
    have hex : ∃ b, (boxes b).mem f := covers f (zcost f hf)
    simpa only [lab, dite_eq_left hex] using hex.choose_spec
  have hbox := box_bound (A := Address X Y P → Bool) (X := Address X Y P) (V := V) (G := G)
    (q := Q) lab (fun b => (boxes b).part) id Z allowed hv H.positive zcoh
    (fun b => (boxes b).disj) (fun b => (boxes b).cover) large
    (fun b seq hseq => by
      have hmem : ∀ v, (boxes b).mem (seq v) := fun v => by
        have := lab_mem (seq v) (hseq v).1
        rwa [(hseq v).2] at this
      exact ⟨(boxes b).splice seq, sound b _ ((boxes b).mem_splice seq hmem),
        fun v x hx => (boxes b).splice_eq seq v hx⟩)
  calc
    2 ^ (h * r * (g * L) * Fintype.card V)
      = (2 ^ (h * r * (g * L))) ^ Fintype.card V := by rw [pow_mul]
    _ ≤ (Z.card * 2 ^ (g * L + h * r * d)) ^ Fintype.card V :=
        Nat.pow_le_pow_left zcard _
    _ = Z.card ^ Fintype.card V * 2 ^ ((g * L + h * r * d) * Fintype.card V) := by
        rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hbox

/-- Balanced-box specialization matching Paper.typ Theorem 2: each part has size
at least `N / (2p)` and `Q > 2p(2p + 2)` (for example `Q = 16p²` with `p ≥ 2`). -/
theorem box_lower_charged_balanced (P V G : Type) [Fintype P] [Nonempty P]
    [Fintype V] [Fintype G]
    (H : Budget g L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t)
    (hv : 2 ≤ Fintype.card V)
    (hQ : 2 * Fintype.card V * (2 * Fintype.card V + 2) < Q)
    (allowed : Finset (Address X Y P → Bool))
    (boxes : G → Box (Address X Y P) V)
    (balanced : ∀ b v, Fintype.card (Address X Y P) ≤
      2 * Fintype.card V * ((boxes b).part v).card)
    (sound : ∀ b f, (boxes b).mem f → f ∈ allowed)
    (covers : ∀ f, Cost (addressBank X Y w u P) (witnessCost g L r h X Y w u t) {f} →
      ∃ b, (boxes b).mem f) :
    2 ^ (h * r * (g * L) * Fintype.card V) ≤
      (2 * (Fintype.card V * (2 * Q ^ 2)) + 1) ^ Fintype.card V *
      Fintype.card G ^ (Fintype.card V - 1) *
      allowed.card *
      Fintype.card V ^ Fintype.card V *
      2 ^ ((g * L + h * r * d) * Fintype.card V) := by
  let _ : Nonempty (Address X Y P) := address_nonempty P H
  refine box_lower_charged P V G H hx hy hl hv allowed boxes ?_ sound covers
  intro b v
  have hN : 0 < Fintype.card (Address X Y P) := Fintype.card_pos
  have hc : 0 < ((boxes b).part v).card := by
    by_contra h0
    have hz : ((boxes b).part v).card = 0 := Nat.eq_zero_of_not_pos h0
    have hbal := balanced b v
    rw [hz, mul_zero] at hbal
    omega
  calc
    (2 * Fintype.card V + 2) * Fintype.card (Address X Y P)
      ≤ (2 * Fintype.card V + 2) * (2 * Fintype.card V * ((boxes b).part v).card) :=
        Nat.mul_le_mul_left _ (balanced b v)
    _ = 2 * Fintype.card V * (2 * Fintype.card V + 2) * ((boxes b).part v).card := by
        rw [← mul_assoc, mul_comm (2 * Fintype.card V + 2)]
    _ < Q * ((boxes b).part v).card :=
        Nat.mul_lt_mul_of_pos_right hQ hc

#check box_lower_charged
#check box_lower_charged_balanced
#print axioms box_lower_charged
#print axioms box_lower_charged_balanced
end
end AdaptiveMCSP
