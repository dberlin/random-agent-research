module

public import AngularRootStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
open ChartGaussian.Moments.Mass.Taylor

def containsBall (outer inner : JetBall) : Bool :=
  decide ((inner.mid - outer.mid).natAbs + inner.err ≤ outer.err)

/-- Compare the two prefixes in one pass. When either runs out, its
constant tail still has to cover or be covered by the remaining entries. -/
def containsPrefix (x y : JetBall) : List JetBall → List JetBall → Bool
  | [], bs => bs.all (containsBall x)
  | a::as, [] => (a::as).all (fun u => containsBall u y)
  | a::as, b::bs => containsBall a b && containsPrefix x y as bs

def contains (outer inner : Stream) : Bool :=
  containsBall outer.tail inner.tail && containsPrefix outer.tail inner.tail outer.data inner.data

private lemma containsBall_has {a b : JetBall} {v : ℝ} (h : containsBall a b = true)
    (hb : b.Has v) : a.Has v := by
  have e : ((b.mid-a.mid).natAbs:ℝ) + b.err ≤ a.err := by
    exact_mod_cast of_decide_eq_true h
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at e
  have ht := abs_add_le ((b.mid:ℝ)-a.mid) ((JetBall.scale:ℝ)*v-b.mid)
  rw [sub_add_sub_cancel'] at ht
  exact ht.trans ((add_le_add le_rfl hb).trans e)

private lemma prefix_get {x y : JetBall} (ht : containsBall x y = true)
    (as bs : List JetBall) (hp : containsPrefix x y as bs = true) (i : ℕ) :
    containsBall (as[i]?.getD x) (bs[i]?.getD y) = true := by
  induction as generalizing bs i with
  | nil =>
    simp only [containsPrefix,List.all_eq_true] at hp
    cases h : bs[i]? with
    | none => exact ht
    | some b => exact hp b (List.mem_of_getElem? h)
  | cons a as ih =>
    cases bs with
    | nil =>
      rw [containsPrefix,List.all_eq_true] at hp
      cases h : (a::as)[i]? with
      | none => exact ht
      | some b => exact hp b (List.mem_of_getElem? h)
    | cons b bs =>
      rw [containsPrefix,Bool.and_eq_true] at hp
      cases i with
      | zero => exact hp.1
      | succ i => exact ih bs hp.2 i

theorem contains_has {outer inner : Stream} {p : Column}
    (h : outer.contains inner = true) (hp : inner.Has p) : outer.Has p := by
  rw [contains,Bool.and_eq_true] at h
  intro i
  exact containsBall_has (prefix_get h.1 _ _ h.2 i) (hp i)

/-- Checkpoint centers use denominator `2^bits` and a common radius
`2^(-radBits)` in the 2304-bit jet scale, also for the omitted tail. -/
def dyadic (bits radBits : ℕ) (a : List ℤ) : Stream :=
  let unit : ℤ := 2^(2304-bits)
  let radius : ℕ := 2^(2304-radBits)
  ⟨a.map (fun x => ⟨x*unit,radius⟩),⟨0,radius⟩⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
