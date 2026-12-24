module

public import PacketReplay
public import TwoLayers

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I} {k : ℕ}

/-- The lower vertices of a sequence of fresh insertion-deletion pairs.
The two populations can be unequal; unused sites need not be exhausted. -/
structure ActiveOrder (S : Word I) (k : ℕ) where
  x : ℕ → Word I
  add : ℕ → I
  del : ℕ → I
  start : x 0 = S
  low : ∀ i ≤ k, ones (x i) = ones S
  absent : ∀ i ≤ k, (unused S (x i) false).card + i = Fintype.card (Sites S false)
  insertAt : ∀ i < k, x i (add i) = false ∧ S (add i) = false
  deleteAt : ∀ i < k, flip (x i) (add i) (del i) = true ∧ S (del i) = true
  present : ∀ i < k, (unused S (flip (x i) (add i)) true).card + i = ones S
  step : ∀ i < k, flip (flip (x i) (add i)) (del i) = x (i+1)

namespace ActiveOrder

private theorem build (d : I) (zeros : k ≤ Fintype.card (Sites S false)) (onesEnough : k ≤ ones S) :
    ∃ (x : ℕ → Word I) (a b : ℕ → I), x 0 = S ∧
      (∀ i ≤ k, ones (x i) = ones S ∧
        (unused S (x i) false).card + i = Fintype.card (Sites S false) ∧
        (unused S (x i) true).card + i = ones S) ∧
      ∀ i < k, (x i (a i) = false ∧ S (a i) = false) ∧
        (flip (x i) (a i) (b i) = true ∧ S (b i) = true) ∧
        (unused S (flip (x i) (a i)) true).card + i = ones S ∧
        flip (flip (x i) (a i)) (b i) = x (i+1) := by
  induction k with
  | zero =>
    refine ⟨fun _ => S,fun _ => d,fun _ => d,rfl,?_,by simp⟩
    intro i hi; have : i = 0 := by omega
    simp [this,initial,(site_counts S).1]
  | succ k ih =>
    obtain ⟨x,a,b,start,counts,steps⟩ := ih (by omega) (by omega)
    obtain ⟨low,z,o⟩ := counts k le_rfl
    obtain ⟨u,hu,su,uz,uo⟩ := pick (S := S) (x := x k) (b := false)
      (n := Fintype.card (Sites S false) - (k+1)) (by omega)
    change unused S (flip (x k) u) true = unused S (x k) true at uo
    obtain ⟨v,hv,sv,vo,vz⟩ := pick (S := S) (x := flip (x k) u) (b := true)
      (n := ones S - (k+1)) (by rw [uo]; omega)
    let y := flip (flip (x k) u) v
    have wt : ones y = ones S := by
      have e := ones_flip (x k) u
      have f := ones_flip (flip (x k) u) v
      simp only [hu,hv,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at e f
      unfold y; omega
    refine ⟨Function.update x (k+1) y,Function.update a k u,Function.update b k v,
      by simpa using start,?_,?_⟩
    · intro i hi
      by_cases eq : i = k+1
      · subst i; rw [Function.update_self]
        change unused S y false = unused S (flip (x k) u) false at vz
        refine ⟨wt,by rw [vz,uz]; omega,?_⟩
        unfold y; rw [vo]; omega
      rw [Function.update_of_ne eq]; exact counts i (by omega)
    · intro i hi
      by_cases eq : i = k
      · subst i; simp only [Function.update_self,Function.update_of_ne (show k ≠ k+1 by omega)]
        exact ⟨⟨hu,su⟩,⟨hv,sv⟩,by rw [uo]; exact o,rfl⟩
      simp only [Function.update_of_ne eq,Function.update_of_ne (show i ≠ k+1 by omega),
        Function.update_of_ne (show i+1 ≠ k+1 by omega)]
      exact steps i (by omega)

theorem exists_order (pos : 0 < k) (zeros : k ≤ Fintype.card (Sites S false)) (one : k ≤ ones S) :
    Nonempty (ActiveOrder S k) := by
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le pos zeros)
  obtain ⟨x,a,b,start,counts,steps⟩ := build d.val zeros one
  exact ⟨⟨x,a,b,start,fun i hi => (counts i hi).1,fun i hi => (counts i hi).2.1,
    fun i hi => (steps i hi).1,fun i hi => (steps i hi).2.1,
    fun i hi => (steps i hi).2.2.1,fun i hi => (steps i hi).2.2.2⟩⟩

variable (O : ActiveOrder S k)

def top (i : ℕ) := flip (O.x i) (O.add i)

def upper (i : ℕ) (hi : i < k) : Switch S :=
  nextSwitch (fun _ => false) (O.top i) true (O.add i) (O.del i)
    (by simp [top,flip,(O.insertAt i hi).1]) (O.deleteAt i hi).1
    (by simp [(O.insertAt i hi).2,(O.deleteAt i hi).2])

def lower (i : ℕ) (hi : i+1 < k) : Switch S :=
  nextSwitch (fun _ => false) (O.x (i+1)) false (O.del i) (O.add (i+1))
    (by
      rw [← O.step i (by omega),flip,ite_eq_left rfl,(O.deleteAt i (by omega)).1]
      rfl)
    (O.insertAt (i+1) hi).1 (by simp [(O.deleteAt i (by omega)).2,(O.insertAt (i+1) hi).2])

theorem upper_price (i : ℕ) (hi : i < k) :
    (O.upper i hi).scale⁻¹ = splitCost (ones S+1) (i+1) := by
  change turnWeight S (O.top i) true = _
  have size : ones (O.top i) = ones S+1 := by
    have e := ones_flip (O.x i) (O.add i)
    simpa [(O.insertAt i hi).1,O.low i hi.le,top] using e
  rw [turn_price,(site_counts _).1,size]
  have h : (unused S (O.top i) true).card + i = ones S := O.present i hi
  unfold splitCost
  rw [show ones S+1-(unused S (O.top i) true).card = i+1 by omega,min_comm,
    show ones S+1-(i+1) = (unused S (O.top i) true).card by omega]

theorem lower_price (i : ℕ) (hi : i+1 < k) :
    (O.lower i hi).scale⁻¹ = splitCost (Fintype.card (Sites S false)) (i+1) := by
  change turnWeight S (O.x (i+1)) false = _
  have same : Fintype.card (Sites (O.x (i+1)) false) = Fintype.card (Sites S false) := by
    have e := (site_counts (O.x (i+1))).2
    rw [O.low _ hi.le] at e
    have h := (site_counts S).2
    omega
  have h := O.absent (i+1) hi.le
  rw [turn_price,same]
  unfold splitCost
  rw [show Fintype.card (Sites S false) - (unused S (O.x (i+1)) false).card = i+1 by omega,
    min_comm,show Fintype.card (Sites S false) - (i+1) = (unused S (O.x (i+1)) false).card by omega]

end ActiveOrder
end
end GeodesicConsensus.Reference
