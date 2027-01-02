module

public import ExteriorRowTransfer

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.JetAssembly
open Real Finset Slope

/-! Collect each signed contraction before charging the shifted Chebyshev modes.
The second contraction is the transverse partial, not the diagonal derivative. -/

namespace Pair

private def weighted (k : ℕ) (c : ℕ → ℝ) (u : ℕ → Pair) : Pair :=
  ⟨fun z => ∑ i ∈ range k, c i * (u i).p z, fun z => ∑ i ∈ range k, c i * (u i).q z⟩

variable {k : ℕ} {c : ℕ → ℝ} {u : ℕ → Pair}

private lemma weighted_zero : weighted 0 c u = C 0 := by simp [weighted,C]

private lemma weighted_succ :
    weighted (k+1) c u = weighted k c u + C (c k) * u k := by
  change _ = Pair.mk (fun z => (weighted k c u).p z + c k * (u k).p z)
    (fun z => (weighted k c u).q z + (0 * (u k).p z + c k * (u k).q z))
  simp [weighted,sum_range_succ]

private lemma smooth_weighted (hu : ∀ i, (u i).Smooth) : (weighted k c u).Smooth := by
  induction k with
  | zero => rw [weighted_zero]; exact smooth_C _
  | succ k ih => rw [weighted_succ]; exact ih.add ((smooth_C _).mul (hu k))

private lemma jet_weighted (hu : ∀ i, (u i).Smooth) (z : ℝ) :
    (weighted k c u).jet z = ∑ i ∈ range k, Jet5.C (c i) * (u i).jet z := by
  induction k with
  | zero => rw [weighted_zero,jet_C,range_zero,sum_empty]; rfl
  | succ k ih =>
    rw [weighted_succ,jet_add (smooth_weighted hu) ((smooth_C _).mul (hu k)),
      jet_mul (smooth_C _) (hu k),jet_C,ih,sum_range_succ]

private lemma add_p (u v : Pair) (z : ℝ) : (u+v).p z = u.p z + v.p z := rfl
private lemma add_q (u v : Pair) (z : ℝ) : (u+v).q z = u.q z + v.q z := rfl
private lemma sub_p (u v : Pair) (z : ℝ) : (u-v).p z = u.p z - v.p z := rfl
private lemma sub_q (u v : Pair) (z : ℝ) : (u-v).q z = u.q z - v.q z := rfl
private lemma mul_p (u v : Pair) (z : ℝ) : (u*v).p z = u.p z * v.p z := rfl
private lemma mul_q (u v : Pair) (z : ℝ) : (u*v).q z = u.q z * v.p z + u.p z * v.q z := rfl

end Pair

namespace Approx
variable (a : Approx) (s : Strip) (n : ℕ) (K z : ℝ)

def F :=
  L s n K * a.G.p z - (∑ i ∈ range (degree s + 1), H s n K i *
    (z * (a.Q (i+1)).p z - (1-1/(n:ℝ))*√K * (a.Y (i+1)).p z)) -
    a.M.p z * guide s bias z

def J :=
  L s n K * a.G.q z - (∑ i ∈ range (degree s + 1), H s n K i *
    (z * (a.Q (i+1)).q z - (1-1/(n:ℝ))*√K * (a.Y (i+1)).q z)) -
    √K * (∑ i ∈ range (degree s + 1), C s n K i * (a.Q (i+1)).p z) -
    a.M.q z * guide s bias z

def Bstar :=
  √K * (∑ i ∈ range (degree s + 1), C s n K i * (a.Y (i+1)).p z) -
    ∑ i ∈ range (degree s + 1), B s n K i * (a.P (√K) (1/n) i).p z

local notation "𝒞" => Pair.C

private def firstPair :=
  𝒞 (L s n K) * a.G -
    Pair.weighted (degree s + 1) (H s n K) (fun i =>
      Pair.T * a.Q (i+1) - 𝒞 ((1-1/(n:ℝ))*√K) * a.Y (i+1)) -
    𝒞 (√K) * Pair.X 0 * Pair.weighted (degree s + 1) (C s n K) (fun i => a.Q (i+1)) -
    a.M * (𝒞 1 + 𝒞 bias * ((Pair.T - 𝒞 (row s).ζ) * (Pair.T - 𝒞 (row s).ζ)))

private def thirdPair :=
  𝒞 (√K) * Pair.weighted (degree s + 1) (C s n K) (fun i => a.Y (i+1)) -
    Pair.weighted (degree s + 1) (B s n K) (a.P (√K) (1/n))

private lemma firstPair_eq : a.firstPair s n K = ⟨a.F s n K,a.J s n K⟩ := by
  apply congrArg₂ Pair.mk <;> funext x <;>
    simp [F,J,Pair.weighted,Pair.add_p,Pair.sub_p,Pair.mul_p,
      Pair.add_q,Pair.sub_q,Pair.mul_q,Pair.C,Pair.X,Pair.T,guide,sq]

private lemma jet_delta : Jet5.X 0 z = Jet5.δ := by simp [Jet5.X,Jet5.δ]

variable {a}

local macro "transfer_charge" h:ident : tactic => `(tactic| (
  simp (disch := solve_by_elim (maxDepth := 60) only [Pair.Smooth.add, Pair.Smooth.sub,
    Pair.Smooth.mul, Pair.smooth_T, Pair.smooth_C, Pair.smooth_X,
    Pair.smooth_weighted, Smooth.P $h, Smooth.M $h, Smooth.G $h, Smooth.Q $h, Smooth.Y $h])
    only [Pair.jet_add, Pair.jet_sub, Pair.jet_mul, Pair.jet_C, Pair.jet_X,
      Pair.jet_T, Pair.jet_weighted, jet_P $h, jet_delta]
  <;> rfl))

/-- The transverse slot receives the value of the C contraction, since the
correction carries one factor of the transverse coordinate. -/
theorem jet_FJ (ha : a.Smooth) :
    Seed.jet (a.F s n K) (a.J s n K) z = a.fj s n K z := by
  change (Pair.mk (a.F s n K) (a.J s n K)).jet z = _
  rw [← firstPair_eq]
  unfold firstPair fj guideJet
  rw [sq]
  transfer_charge ha

theorem jet_Bstar (ha : a.Smooth) :
    a.Bstar s n K z = (a.b s n K z).val ∧ deriv (a.Bstar s n K) z = (a.b s n K z).dT := by
  have h : (a.thirdPair s n K).jet z = a.b s n K z := by
    unfold thirdPair
    transfer_charge ha
  rw [← h]
  exact ⟨rfl,rfl⟩

end Approx

/-- Half the strip allowance leaves room for the proved jet error in every slot. -/
structure HalfCharges (s : Strip) (m : ℕ) (A D E : ℕ → ℝ) : Prop where
  first : Series.mass m A ≤ (row s).n₁*pico/2
  dFirst : Series.slope m A ≤ (row s).d₁*pico/2
  ddFirst : Series.curvature m A ≤ (row s).dd₁*pico/2
  second : Series.mass m D ≤ (row s).n₂*pico/2
  dSecond : Series.slope m D ≤ (row s).d₂*pico/2
  third : Series.mass m E ≤ (row s).n₃*pico/2
  dThird : Series.slope m E ≤ (row s).d₃*pico/2

variable {s : Strip} {n m : ℕ} {K z : ℝ} {a : Approx} {A D E : ℕ → ℝ}

private lemma allowance {x y b e : ℝ} (hx : |x| ≤ y) (hy : y ≤ b/2) (he : e ≤ b/2) :
    |x| + e ≤ b := by linarith only [hx,hy,he]

theorem HalfCharges.transfer {f j b : ℝ → ℝ} {v : Jet5} (h : HalfCharges s m A D E)
    (hf : Series.Represents m A f) (hj : Series.Represents m D j) (hb : Series.Represents m E b)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : b z = v.val) (hd : deriv b z = v.dT) :
    Charges s (Seed.jet f j z) v := by
  refine ⟨allowance (hf.val hz) h.first ?_, allowance (hf.dT hz) h.dFirst ?_,
    allowance (hf.dTT hz) h.ddFirst ?_, allowance (hj.val hz) h.second ?_,
    allowance (hj.dT hz) h.dSecond ?_, allowance (hv ▸ hb.val hz) h.third ?_,
    allowance (hd ▸ hb.dT hz) h.dThird ?_⟩
  all_goals cases s <;> norm_num [row,pico]

theorem charges (ha : a.Smooth) (hf : Series.Represents m A (a.F s n K))
    (hj : Series.Represents m D (a.J s n K)) (hb : Series.Represents m E (a.Bstar s n K))
    (h : HalfCharges s m A D E) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Charges s (a.fj s n K z) (a.b s n K z) := by
  rw [← Approx.jet_FJ s n K z ha]
  obtain ⟨hv,hd⟩ := Approx.jet_Bstar s n K z ha
  exact h.transfer hf hj hb hz hv hd

end SphericalCovering.AngularLoss.Exterior.C16.JetAssembly
