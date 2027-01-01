module

public import FaceFGBalance

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Real Metric
open scoped RealInnerProductSpace

variable {K : Set Plane}

lemma balanced_closed {X : Type*} [TopologicalSpace X] (hk : IsCompact K) (f : Test)
    {p q r : X → Law} {a : X → ℝ} {z n : X → Plane}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (sp : ∀ x, p x ∈ family K) (sq : ∀ x, q x ∈ family K) (sr : ∀ x, r x ∈ family K)
    (ha : Continuous a) (hz : Continuous z) (hn : Continuous n) :
    IsClosed {x | Balanced f (p x) (q x) (r x) (z x) (n x) (a x)} := by
  let g := fun x => project (z x) (n x)
  let d := fun x => deviation (z x) (n x)
  have hg : Continuous (fun y : X × Plane => g y.1 y.2) :=
    (hn.comp continuous_fst).inner (continuous_snd.sub (hz.comp continuous_fst))
  have hd : Continuous (fun y : X × Plane => d y.1 y.2) := hg.abs
  have c (t : Test) := (continuous_apply t).comp hp
  have l (t : Test) := ha.mul ((continuous_apply t).comp hq)
  have hc : Continuous (fun x => 1-a x) := continuous_const.sub ha
  have v (t : Test) := hc.mul ((continuous_apply t).comp hr)
  have hi : IsClosed {x | ∀ t, a x*q x t+(1-a x)*r x t = p x t} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq ((l t).add (v t)) (c t)
  exact hi.inter ((isClosed_eq (l f) (v f)).inter
    ((isClosed_eq (continuous_test hk hp sp g hg) continuous_const).inter
      (isClosed_eq (continuous_test hk hp sp d hd) ((ha.mul (continuous_test hk hq sq g hg)).sub
        (hc.mul (continuous_test hk hr sr g hg))))))

abbrev Data (K : Set Plane) := ↥(family K) × ↥(family K) × ↥(family K) × ↥K ×
  ↥(sphere (0 : Plane) 1) × ↥(Icc (0:ℝ) 1)

theorem balanced_limit (hk : IsCompact K) (f : Test) {p : Law} (hp : p ∈ family K) :
    ∃ q ∈ family K, ∃ r ∈ family K, ∃ z ∈ K, ∃ n ∈ sphere (0 : Plane) 1,
      ∃ a ∈ Icc (0:ℝ) 1, Balanced f p q r z n a := by
  have _ := isCompact_iff_compactSpace.mp hk
  have _ := isCompact_iff_compactSpace.mp (family_compact hk)
  have _ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  let P := fun w : Data K => w.1.val
  let Q := fun w : Data K => w.2.1.val
  let R := fun w : Data K => w.2.2.1.val
  let Z := fun w : Data K => w.2.2.2.1.val
  let N := fun w : Data K => w.2.2.2.2.1.val
  let A := fun w : Data K => w.2.2.2.2.2.val
  let D := {w : Data K | Balanced f (P w) (Q w) (R w) (Z w) (N w) (A w)}
  have pc : Continuous P := by unfold P; fun_prop
  have hh : IsClosed D := balanced_closed hk f (p := P) (q := Q) (r := R) (a := A) (z := Z) (n := N)
    pc (by unfold Q; fun_prop) (by unfold R; fun_prop) (fun w => w.1.property) (fun w => w.2.1.property)
    (fun w => w.2.2.1.property) (by unfold A; fun_prop) (by unfold Z; fun_prop) (by unfold N; fun_prop)
  have hs : range (Body.law (K := K)) ⊆ P '' D := by
    rintro _ ⟨B,rfl⟩
    obtain ⟨q,hq,r,hr,z,hz,n,hn,a,ha,h⟩ := B.balanced f
    exact ⟨(⟨_,B.mem⟩,⟨_,hq⟩,⟨_,hr⟩,⟨_,hz⟩,⟨_,hn⟩,⟨_,ha⟩),h,rfl⟩
  obtain ⟨w,hw,rfl⟩ := closure_minimal hs (hh.isCompact.image pc).isClosed hp
  exact ⟨_,w.2.1.property,_,w.2.2.1.property,_,w.2.2.2.1.property,_,w.2.2.2.2.1.property,
    _,w.2.2.2.2.2.property,hw⟩

end PachSelection.Orthant.NeedleSelection
