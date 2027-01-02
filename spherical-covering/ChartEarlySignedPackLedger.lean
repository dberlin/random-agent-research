module

public import ChartEarlySignedPackPower
public import ChartEarlySignedRaised
import all ChartEarlySignedMixed
import all ChartEarlySignedRaised

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Pack
open ChartGaussian ChartGaussian.Moments ChartGaussian.TestData ChartGaussian.Inversion
open ChartMiddle ChartMiddle.Cost Finset
open Raised (partialSum AtZero quotient quotient_mem)
open scoped Classical

variable {r : Pack} {u : ℝ} {Z : Pattern → Box} {den : Box}

def nodeBox (r : Pack) (Z : Pattern → Box) (p : Pattern) (j : ℕ) :=
  if j = 0 then Z p else if j ≤ 19 then r.bank j 41 p else RaisedPanel.terminal r.K p

def mixed (r : Pack) (Z : Pattern → Box) (p : Pattern) := partialSum (r.nodeBox Z p) 24

noncomputable section

def grid (r : Pack) := RaisedPanel.openGrid r.K

private lemma mixed_at {F : Base} {v : Fin 41 → ℕ} {p : Pattern}
    (h0 : AtZero u Z den F) (ht : r.Fixed F)
    (hs : p.SortedGE) (hp : ∀ i ∈ p, 0 < i) (hd : p.sum = 8)
    (he : (List.ofFn v).Perm (p ++ List.replicate (41-p.length) 0)) :
    Regular.At (r.mixed Z p) (Moments.Grid.mixedValue (r.grid u) F v) := by
  have hv := Regular.shape_of_perm hp he
  refine Raised.sum_at (X := r.nodeBox Z p) (x := fun j =>
    Moments.positive F ((RaisedPanel.openGrid r.K u).m j) ((RaisedPanel.openGrid r.K u).a j) v) ?_ 24 le_rfl
  intro j hj
  unfold nodeBox
  split
  · next h =>
    subst j
    obtain ⟨hm,ha⟩ := Prod.mk.inj (RaisedPanel.pair_zero (K := r.K) u)
    rw [hm,ha]
    exact h0.2 v p hv hs hd
  · next h =>
    obtain ⟨hm,ha⟩ := Prod.mk.inj (RaisedPanel.pair_knot (K := r.K) u (show 1 ≤ j by omega))
    rw [hm,ha]
    split
    · next hu => exact ht j (by omega) hu v p hv hs hd
    · next hu => exact RaisedPanel.terminal_at (zero_lt_one.trans r.lower) (by omega) hj hv hd

def numerators (r : Pack) (Z : Pattern → Box) (σ : Setoid (Slot 4)) : Enclosure :=
  if h : ∃ a : Label 4 41, Setoid.ker a = σ then
    (r.mixed Z (Regular.to_pattern (powers h.choose)).choose).real
  else ⟨0,0⟩

lemma compatible (r : Pack) (Z : Pattern → Box) : Compatible 41 (r.numerators Z) (fun p => (r.mixed Z p).real) := by
  intro a p hs hp he
  have hk : ∃ b : Label 4 41, Setoid.ker b = Setoid.ker a := ⟨a,rfl⟩
  rw [numerators,dite_eq_left hk]
  let q := (Regular.to_pattern (powers hk.choose)).choose
  have hq := (Regular.to_pattern (powers hk.choose)).choose_spec
  have hh : (q ++ List.replicate (41-q.length) 0).Perm (p ++ List.replicate (41-p.length) 0) :=
    hq.2.2.symm.trans ((powers_perm hk.choose_spec).trans he)
  have strip (t : Pattern) (ht : ∀ i ∈ t, 0 < i) :
      (t ++ List.replicate (41-t.length) 0).filter (fun i => decide (0 < i)) = t := by
    have h₁ : t.filter (fun i => decide (0 < i)) = t := List.filter_eq_self.mpr
      fun i hi => decide_eq_true (ht i hi)
    simp [h₁]
  have eq := hh.filter (fun i => decide (0 < i))
  rw [strip _ hq.2.1,strip _ hp] at eq
  have hqp := eq.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁) hq.1.pairwise hs.pairwise
  exact congrArg (fun t => (r.mixed Z t).real) hqp

def fourth (r : Pack) (Z : Pattern → Box) (den : Box) (τ : Setoid (Slot 4)) :=
  quotient (Envelope.coefficient (r.numerators Z) τ) den

def inputs (r : Pack) (u : ℝ) (d : TestData 41) (Z : Pattern → Box) (den : Box) : Direct.Inputs 41 :=
  ⟨r.grid u,d,r.fourth Z den⟩

private lemma block_at {F : Base} (hz : AtZero u Z den F) (hf : r.Fixed F) (σ : Setoid (Slot 4)) :
    (r.numerators Z σ).Contains (block (n := 41) (Moments.Grid.mixedValue (r.grid u) F) σ) := by
  unfold numerators block
  split
  · next h =>
    obtain ⟨hs,hp,he⟩ := (Regular.to_pattern (powers h.choose)).choose_spec
    exact mixed_at hz hf hs hp (Raised.eight he) he
  · exact ⟨le_rfl,le_rfl⟩

private lemma divide (r : Pack) (F : Base) (τ : Setoid (Slot 4)) :
    gamma (block (n := 41) (Moments.Grid.moment (r.grid u) F u)) τ =
      gamma (block (n := 41) (Moments.Grid.mixedValue (r.grid u) F)) τ /
        F (1-off 41 u) (off 41 u) 41 false := by
  rw [Inversion.gamma,Inversion.gamma,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold block
  split
  · rw [Moments.Grid.moment,div_mul_eq_mul_div]
  · simp

/-- The regular knot and the fixed knots are certified by independent
finite ledgers. Concatenation preserves a single common base function. -/
theorem ledger (h : Raised.Trunk19) (ok : r.Verified) (hz : Certified (AtZero u Z den)) (hd : 0 < den.lo) (d : TestData 41) :
    Certified (fun F => RaisedChecks F (r.inputs u d Z den) u) := by
  obtain ⟨l,hl,hl'⟩ := hz
  obtain ⟨l₂,hr,hr'⟩ := fixed h ok
  refine ⟨l ++ l₂,?_,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hl c) (hr c)
  intro F hf τ
  have h₀ := hl' F (fun e he => hf e (List.mem_append_left _ he))
  have h₁ := hr' F (fun e he => hf e (List.mem_append_right _ he))
  change (r.fourth Z den τ).Contains (gamma (block (n := 41) (Moments.Grid.moment (r.grid u) F u)) τ)
  rw [divide]
  exact quotient_mem hd h₀.1 (Envelope.coefficient_mem (block_at h₀ h₁) τ)

end
end SphericalCovering.ChartEarly.Signed.Pack
