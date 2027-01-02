module

public import AngularFamilyMiddleScan
public import AngularFamilyMiddleScalar
import all AngularRootTensor

/-! Recover the actual signed values by tensor averaging. The uniform D and
E approximation allowances are paid inside the packed tests, leaving the
small correction budget of the family assembly unchanged. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
open Finset IntegerMatrix Exterior BernsteinCone AngularBands
open Set (Icc)
open Exterior.C16.Cone (diffAt)

variable {dr dx : ℕ} {d e : Powers} {n pos neg : List ℤ} {K u y : ℝ} {b : Chart}

private lemma mean_signed (p : Powers) (z : ℝ) (hu : u ∈ Icc (0:ℝ) b.top)
    (hy : y ∈ Icc ((b.lo:ℝ)/4) ((b.hi:ℝ)/4)) :
    (Transform.weights dr dx b.top_pos b.width hu hy).mean (signed dr dx b p z) =
      eval dr dx p z u y := by
  let w := Transform.weights dr dx b.top_pos b.width hu hy
  have h (l : ℕ) := congrArg (z^l * ·) (Transform.on_box dr dx
    (coeff₂ (2^64) (p[l]?.getD [])) b.top_pos b.width hu hy)
  change w.mean _ = _
  rw [eval]
  simp only [Weights.mean,signed,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← h l,← Weights.mean_mul]
  rfl

def Tested (dr dx : ℕ) (d e : Powers) (n pos neg : List ℤ) : Prop :=
  ∀ b : Chart, Slice dr dx d e n pos neg b 0 (dr+1)

/-- The moving axis is only used to select a point in the radial interval;
there is no replacement of the moving exclusion by a fixed one. -/
theorem controls (hf : Fits dr dx d e) (hs : scalars dx n pos neg)
    (hc : Tested dr dx d e n pos neg) (hk : K ∈ Icc (6:ℝ) 7) : MiddleControls K := by
  intro T ht x hx _ hp hne
  have hx' := Set.Ioo_subset_Icc_self hx
  obtain ⟨b,hu,hy,hside⟩ := Chart.cover hk ht hx' hp
  let r := axis 46 K T
  let z := 2*K-13
  let u := r/2.33
  let y := x/3.5
  let ε := diffAt r (family.rawV 46 K r) x - eval dr dx e z u y
  have hz : |z| ≤ 1 := abs_le.mpr (by unfold z; constructor <;> linarith only [hk.1,hk.2])
  obtain ⟨hd,he⟩ := hf K hk r (Family.axis_initial (covers hk) ht) x hx' hne
  obtain ⟨hv,hn⟩ := scalars_sound hs dr u hx' hside
  let w := Transform.weights dr dx b.top_pos b.width hu hy
  let f := (Fintype.equivFin (Index dr dx)).symm
  let v := if b = .positive then pos else neg
  have hmean (p : Powers) :
      (Tables.flat w f).mean (fun i => signed dr dx b p z (f i)) = eval dr dx p z u y := by
    rw [Tables.mean_flat]
    exact mean_signed p z hu hy
  have hconst (p : List ℤ) :
      (Tables.flat w f).mean (fun i => ctrl dr dx b [p] (f i)) =
        Transform.eval dr dx (coeff₁ (2^64) p) u y := by
    rw [Tables.mean_flat]
    exact Transform.on_box dr dx (coeff₁ (2^64) p) b.top_pos b.width hu hy
  refine ⟨⟨_,Tables.flat w f,fun i => signed dr dx b d z (f i) - 0.025,
    fun i => signed dr dx b e z (f i) + ε,fun i => ctrl dr dx b [v] (f i),
    fun i => ctrl dr dx b [n] (f i),?_,?_,?_,?_,?_⟩⟩
  · rw [Weights.mean_sub,Weights.mean_const,hmean]
    change |diffAt r (diffAt r (family.rawU 46 K r)) x - eval dr dx d z u y| ≤ _ at hd
    linarith only [(abs_le.mp hd).1]
  · rw [Weights.mean_add,Weights.mean_const,hmean]
    change |diffAt r (family.rawV 46 K r) x - (eval dr dx e z u y + ε)| ≤ _
    rw [show eval dr dx e z u y + ε = diffAt r (family.rawV 46 K r) x by unfold ε; ring]
    norm_num
  · rw [hconst]; exact hv
  · rw [hconst]; exact hn
  exact fun i => hc b (f i) (Nat.zero_le _) (by simpa only [zero_add] using (f i).1.isLt) z ε hz he

theorem middle (hf : Fits dr dx d e) (hs : scalars dx n pos neg)
    (hc : Tested dr dx d e n pos neg) (hk : K ∈ Icc (6:ℝ) 7)
    (hb : (family.data 46 K).Budgets 46 K) : Middle K :=
  (controls hf hs hc hk).middle hk hb

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
