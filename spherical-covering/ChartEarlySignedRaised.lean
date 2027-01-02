module

public import ChartEarlySignedMixed
public import ChartEarlySignedBankChecks

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Signed.Raised
open ChartGaussian ChartGaussian.Moments ChartGaussian.TestData ChartGaussian.Inversion
open ChartMiddle ChartMiddle.Cost Finset
open ChartEarly.Sharp (openGrid)
open scoped Classical

variable {u : ℝ} {Z : Pattern → Box} {den : Box}

/-- Index the unnormalized law by sorted nonzero multiplicities. The zero
fallback is the same one used by `Moments.block` for an unrealizable kernel. -/
def numerators (Z : Pattern → Box) (σ : Setoid (Slot 4)) : Enclosure :=
  if h : ∃ a : Label 4 41, Setoid.ker a = σ then
    (mixed Z (Regular.to_pattern (powers h.choose)).choose).real
  else ⟨0,0⟩

lemma compatible (Z : Pattern → Box) : Compatible 41 (numerators Z) (fun p => (mixed Z p).real) := by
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
  exact congrArg (fun t => (mixed Z t).real) hqp

/-- Divide only *after* signed contraction, avoiding independent charges for
one and the same uncertain regular mass in each Möbius summand. -/
def quotient (I : Enclosure) (d : Box) : Enclosure :=
  ⟨min (I.lo/d.real.lo) (I.lo/d.real.hi),max (I.hi/d.real.lo) (I.hi/d.real.hi)⟩

lemma quotient_mem {I : Enclosure} {x y : ℝ} (hd : 0 < den.lo) (hy : Regular.At den y)
    (hx : I.Contains x) : (quotient I den).Contains (x/y) := by
  have hl : 0 < den.real.lo := Rat.cast_pos.mpr hd
  have hp := hl.trans_le hy.1
  have he := (Regular.At.inv hy hd)
  have h₁ := Envelope.endpoint_mem he I.lo
  have h₂ := Envelope.endpoint_mem he I.hi
  have h₃ : min (I.lo/den.real.lo) (I.lo/den.real.hi) ≤ I.lo/y := by
    simpa only [Regular.inv,Envelope.endpoint,Box.real,Rat.cast_inv,div_eq_mul_inv,
      mul_comm _ I.lo,min_comm] using h₁.1
  have h₄ : I.hi/y ≤ max (I.hi/den.real.lo) (I.hi/den.real.hi) := by
    simpa only [Regular.inv,Envelope.endpoint,Box.real,Rat.cast_inv,div_eq_mul_inv,
      mul_comm _ I.hi,max_comm] using h₂.2
  exact ⟨h₃.trans (div_le_div_of_nonneg_right hx.1 hp.le),
    (div_le_div_of_nonneg_right hx.2 hp.le).trans h₄⟩

def fourth (Z : Pattern → Box) (den : Box) (τ : Setoid (Slot 4)) :=
  quotient (Envelope.coefficient (numerators Z) τ) den

def inputs (u : ℝ) (d : TestData 41) (Z : Pattern → Box) (den : Box) : Direct.Inputs 41 :=
  ⟨openGrid u,d,fourth Z den⟩

private lemma eight {n : ℕ} {a : Label 4 n} {p : Pattern}
    (h : (List.ofFn (powers a)).Perm (p ++ List.replicate (n-p.length) 0)) : p.sum = 8 := by
  simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using h.sum_eq.symm

private lemma block_at {F : Base} (hz : AtZero u Z den F) (hf : Fixed F) (σ : Setoid (Slot 4)) :
    (numerators Z σ).Contains (block (n := 41) (Moments.Grid.mixedValue (openGrid u) F) σ) := by
  unfold numerators block
  split
  · next h =>
    obtain ⟨hs,hp,he⟩ := (Regular.to_pattern (powers h.choose)).choose_spec
    exact mixed_at hz hf hs hp (eight he) he
  · exact ⟨le_rfl,le_rfl⟩

private lemma divide (F : Base) (τ : Setoid (Slot 4)) :
    gamma (block (n := 41) (Moments.Grid.moment (openGrid u) F u)) τ =
      gamma (block (n := 41) (Moments.Grid.mixedValue (openGrid u) F)) τ /
        F (1-off 41 u) (off 41 u) 41 false := by
  rw [Inversion.gamma,Inversion.gamma,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold block
  split
  · rw [Moments.Grid.moment,div_mul_eq_mul_div]
  · simp

/-- The regular knot and the fixed knots are certified by independent
finite ledgers. Concatenation preserves a single common base function. -/
theorem ledger (h : Trunk19) (hz : Certified (AtZero u Z den)) (hd : 0 < den.lo) (d : TestData 41) :
    Certified (fun F => RaisedChecks F (inputs u d Z den) u) := by
  obtain ⟨l,hl,hl'⟩ := hz
  obtain ⟨r,hr,hr'⟩ := fixed h
  refine ⟨l ++ r,?_,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hl c) (hr c)
  intro F hf τ
  have h₀ := hl' F (fun e he => hf e (List.mem_append_left _ he))
  have h₁ := hr' F (fun e he => hf e (List.mem_append_right _ he))
  change (fourth Z den τ).Contains (gamma (block (n := 41) (Moments.Grid.moment (openGrid u) F u)) τ)
  rw [divide]
  exact quotient_mem hd h₀.1 (Envelope.coefficient_mem (block_at h₀ h₁) τ)

end SphericalCovering.ChartEarly.Signed.Raised
