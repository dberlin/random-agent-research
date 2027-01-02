module

public import AngularFamilyMoments

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Moments
open ChartGaussian.Moments.Mass.Taylor
open Dot (Samples)

/-! A block of radial rows needs only a bounded window of each moment.
Start with the two parities at the left edge and advance each once, rather
than recomputing the prefix at every query. -/

def collect (d j : ℕ) : ℕ → ℕ → JetBall → JetBall → List JetBall
  | 0, _, _, _ => []
  | n+1, l, x, y => x :: collect d j n (l+1) y (advance d j l x)

def window (lo hi d j : ℕ) (p : ℕ → JetBall) : ℕ → JetBall :=
  let values := collect d j (hi-lo) lo (p lo) (p (lo+1))
  fun l => values[l-lo]?.getD JetBall.zero

private lemma collect_eq {d j : ℕ} {p : ℕ → JetBall}
    (step : ∀ l, p (l+2) = advance d j l (p l)) (n lo i : ℕ) (hi : i < n) :
    (collect d j n lo (p lo) (p (lo+1)))[i]? = some (p (lo+i)) := by
  induction n generalizing lo i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [collect,List.getElem?_cons_succ,← step,show lo+i.succ = lo+1+i by omega]
      exact ih (lo+1) i (by omega)

private lemma window_eq {d j lo hi l : ℕ} {p : ℕ → JetBall}
    (step : ∀ k, p (k+2) = advance d j k (p k)) (hl : lo ≤ l) (hh : l < hi) :
    window lo hi d j p l = p l := by
  unfold window
  rw [collect_eq step _ _ _ (by omega),Nat.add_sub_of_le hl]
  rfl

def block (b start count : ℕ) : Samples :=
  let lo := start-31
  let hi := start+count+1
  let g := window lo hi 0 0 guideAt
  let m := fun a j => window lo hi (a-j) j (momentAt a j)
  ⟨fun i => quantize b ((g (i+1)).times (i+1)),
   fun a j => let f := m a j; fun l => quantize b (f l),
   fun a j => let f := m a j; fun l => quantize b ((f (l+1)).times (l+1))⟩

theorem block_valid {b start count i : ℕ} (hb : b ≤ 2304) (hi : start ≤ i)
    (hi' : i < start+count) : (block b start count).Valid b i := by
  have base := valid hb i
  have gstep (l : ℕ) : guideAt (l+2) = advance 0 0 l (guideAt l) := by
    unfold guideAt; rw [seriesAt]
  have mstep (m j l : ℕ) : momentAt m j (l+2) = advance (m-j) j l (momentAt m j l) := by
    unfold momentAt; rw [seriesAt]
  constructor
  · intro h
    simp only [block,window_eq gstep (by omega : start-31 ≤ i+1) (by omega : i+1 < start+count+1)]
    exact base.G h
  · intro m hm j hj l hl hs ht
    simp only [block,window_eq (mstep m j) (by omega : start-31 ≤ l) (by omega : l < start+count+1)]
    exact base.M m hm j hj l hl hs ht
  intro m hm j hj l hl hs ht
  simp only [block,window_eq (mstep m j) (by omega : start-31 ≤ l+1) (by omega : l+1 < start+count+1)]
  exact base.X m hm j hj l hl hs ht

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Moments
