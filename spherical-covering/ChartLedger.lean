module

public import ChartTaylor

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Moments
open Mass.Taylor TestData

/-- A panel can certify many dimensions of the same parity at one argument.
`n` is the dimension of the mass requested by a boundary recurrence, not
necessarily the dimension of the original chart. -/
structure Entry where
  N : ℕ
  n : ℕ
  j : Bool
  m : ℝ
  a : ℝ
  P : Panel
  t : ℝ
  I : Enclosure

structure Entry.Valid (d : Entry) : Prop where
  chain : Chain d.N d.P
  active : Active d.N d.n
  inside : |d.t| < 1
  diagonal : 0 < d.m+d.a
  coordinate : d.a/(d.m+d.a) = d.P.c+d.P.r*d.t
  endpoints : d.P.MassCheck d.n d.j d.t (d.m+d.a) d.I

def Entry.Matches (d : Entry) (f : Base) : Prop := d.I.Contains (f d.m d.a d.n d.j)

theorem Entry.Valid.mem {d : Entry} (h : d.Valid) : d.Matches mass :=
  h.chain.mass_mem h.active h.inside h.diagonal h.coordinate h.endpoints

/-- Interval calculations must hold for every assignment consistent with
these finite records. No unevaluated Gaussian integral occurs in the test. -/
def Certified (check : Base → Prop) : Prop :=
  ∃ entries : List Entry, (∀ d ∈ entries, d.Valid) ∧
    ∀ f : Base, (∀ d ∈ entries, d.Matches f) → check f

theorem Certified.sound {check : Base → Prop} (h : Certified check) : check mass := by
  obtain ⟨entries,hvalid,hcheck⟩ := h
  exact hcheck mass (fun d hd => (hvalid d hd).mem)

end SphericalCovering.ChartGaussian.Moments
