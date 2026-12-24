module

public import ActiveOrder

@[expose] public section
namespace GeodesicConsensus.Reference.ActiveOrder
open Finset Switch
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {S : Word I} {k i m : ℕ}
  (O : ActiveOrder S k)

/-- Even positions are upper turns. Odd positions only occur between pairs. -/
def turnAt (hi : i < k) (z : ℕ) : Switch S :=
  if h : i + z/2 < k then
    if z%2 = 0 then O.upper (i+z/2) h
    else if h' : i+z/2+1 < k then O.lower (i+z/2) h' else O.upper i hi
  else O.upper i hi

lemma even_turn (hi : i < k) (a : ℕ) (ha : i+a < k) :
    O.turnAt hi (2*a) = O.upper (i+a) ha := by
  simp [turnAt,ha]

lemma odd_turn (hi : i < k) (a : ℕ) (ha : i+a+1 < k) :
    O.turnAt hi (2*a+1) = O.lower (i+a) ha := by
  simp [turnAt,show (2*a+1)/2 = a by omega,show (2*a+1)%2 = 1 by omega,
    show i+a < k by omega,ha]

lemma adjacent (hi : i < k) (endAt : i+m < k) (z : ℕ) (hz : z < 2*m) :
    (O.turnAt hi z).Next (O.turnAt hi (z+1)) := by
  let a := z/2
  have enough : i+a+1 < k := by unfold a; omega
  rcases show z = 2*a ∨ z = 2*a+1 by unfold a; omega with e|e
  · rw [e,O.even_turn hi a (by omega),O.odd_turn hi a enough]
    exact ⟨rfl,O.step (i+a) (by omega)⟩
  · rw [e,show 2*a+1+1 = 2*(a+1) by omega,O.odd_turn hi a enough,
      O.even_turn hi (a+1) (by omega)]
    exact ⟨rfl,rfl⟩

variable (D : Menu I A) (rev : ∀ x j, D.event (flip x j) j = D.event x j)

/-- A packet starting at pair i with m+1 pairs and 2m+1 internal turns. -/
def packet (endAt : i+m < k) (reverseEdge : ∀ x j, D.event (flip x j) j = D.event x j) :
    Packet S D (2*m) where
  turn := O.turnAt (i := i) (by omega)
  agree z hz := (O.adjacent (i := i) (by omega) endAt z hz).agree reverseEdge

lemma chain (endAt : i+m < k) : (O.packet D endAt rev).Chain := by
  refine ⟨?_,O.adjacent (i := i) (by omega) endAt⟩
  intro z hz
  have hi : i < k := by omega
  change (O.turnAt hi z).Oriented
  let a := z/2
  have enough : i+a < k := by unfold a; omega
  rcases show z = 2*a ∨ z = 2*a+1 by unfold a; omega with e|e
  · rw [e,O.even_turn hi a enough]
    let t := O.upper (i+a) enough
    exact ⟨fun eq => Bool.false_ne_true (t.hi.symm.trans (eq.trans (O.insertAt _ enough).2)).symm,
      t.hj.trans (O.deleteAt _ enough).2.symm⟩
  · have h : i+a+1 < k := by omega
    rw [e,O.odd_turn hi a h]
    let t := O.lower (i+a) h
    exact ⟨fun eq => Bool.false_ne_true (t.hi.symm.trans (eq.trans (O.deleteAt _ enough).2)),
      t.hj.trans (O.insertAt _ h).2.symm⟩

lemma first (endAt : i+m < k) : (O.packet D endAt rev).first = O.x i := by
  have hi : i < k := by omega
  unfold Packet.first
  change flip (O.turnAt hi (2*0)).Y (O.turnAt hi (2*0)).i = _
  rw [O.even_turn hi 0 hi]
  exact flip_twice _ _

lemma last (endAt : i+m < k) : (O.packet D endAt rev).last = O.x (i+m+1) := by
  have hi : i < k := by omega
  unfold Packet.last
  change flip (O.turnAt hi (2*m)).Y (O.turnAt hi (2*m)).j = _
  rw [O.even_turn hi m endAt]
  exact O.step _ endAt

/-- Cumulative upper and lower prices, including the lower boundary turn. -/
def potential (S : Word I) (i : ℕ) :=
  splitSum (ones S) i + ∑ a ∈ range i, splitCost (Fintype.card (Sites S false)) (a+1)

omit [DecidableEq I] in
lemma potential_succ (S : Word I) (i : ℕ) : potential S (i+1) = potential S i +
    splitCost (ones S+1) (i+1) + splitCost (Fintype.card (Sites S false)) (i+1) := by
  unfold potential
  rw [splitSum_succ,sum_range_succ]; ring

/-- The missing turn at the right boundary is exactly the lower split price.
This identity also applies to a packet of one pair. -/
theorem packet_price (endAt : i+m < k) :
    potential S i + (∑ z ∈ range (2*m+1), ((O.packet D endAt rev).turn z).scale⁻¹) +
      splitCost (Fintype.card (Sites S false)) (i+m+1) = potential S (i+m+1) := by
  have hi : i < k := by omega
  change potential S i + (∑ z ∈ range (2*m+1), (O.turnAt hi z).scale⁻¹) + _ = _
  induction m with
  | zero =>
    rw [sum_range_one,O.even_turn hi 0 hi,O.upper_price]
    exact (potential_succ S i).symm
  | succ m ih =>
    have bound : i+m+1 < k := endAt
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,
      show 2*m+1+1 = 2*(m+1) by omega,O.even_turn hi (m+1) endAt,O.odd_turn hi m bound,
      O.upper_price,O.lower_price,potential_succ S (i+(m+1)),← Nat.add_assoc i m 1,← ih (by omega)]
    ring

end
end GeodesicConsensus.Reference.ActiveOrder
