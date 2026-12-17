import TreeBounds
import TreeOwners
import TreeShapes
import TreeSelection
import TreeMerge

/-! From the original information budget to a maximizing complement.
Only the first B scales require a bound on the conditional cost of the labels. -/
noncomputable section
namespace RestrictionEnvelope.Tree
open Finset Real
variable {Ω ι κ α : Type} [Fintype Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)

/-- Normalized budget at a single scale. -/
def Budget (p U : ℝ) : Prop :=
  ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
    sample p univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F))) /
      (p * Fintype.card ι) ≤ U

/-- The tuple is maximal among all complements, not just among those reached
by a particular binary tree. -/
def Winner (u a δ : ℝ) (D B N : ℕ) : Prop :=
  ∃ i, B ≤ i ∧ i < B+N ∧ ∃ W : Finset κ, (univ \ W).card ≤ D ∧
    let p := 2^i*u
    (∀ V : Finset κ, (univ \ V).card ≤ D → fraction (residualEntropy w X (labelTuple L V)) p ≤
      fraction (residualEntropy w X (labelTuple L W)) p) ∧
    a ≤ fraction (residualEntropy w X (labelTuple L W)) p ∧
    liveCorrelation w X (labelTuple L W) p ≤ δ * fraction (residualEntropy w X (labelTuple L W)) p

/-- Theorem 3 with arbitrary admissible burn-in and search lengths. -/
theorem tree_complement {u U δ : ℝ} {B N : ℕ}
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hl : ∀ i x y, X x = X y → L i x = L i y) (hr : 2 ≤ Fintype.card κ)
    (hu : 0 < u) (hU : 1 ≤ U) (hd : 0 < δ) (room : 2^(B+N)*u ≤ 1)
    (budget : ∀ i < B, Budget w X L (2^i*u) U) :
    let h := treeHeight (Fintype.card κ)
    let R := nodeLimit h U
    6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R) < B →
    1 < treeLambda R * (1+δ/2)^N →
    Winner w X L u (treeLambda R) δ (leafLimit U) B N := by
  intro h R burn long
  let _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have ha := treeLambda_pos R
  have hhalf := treeLambda_le_half R
  have hpos : 0 < treeA R*treeGamma R*treeEta R := by unfold treeLambda at ha; linarith
  have ht : 3*((h:ℝ)+1)*U < B*treeLambda R := by
    rw [div_lt_iff₀ hpos] at burn
    unfold treeLambda
    linarith only [burn]
  have hB : 0 < B := by
    by_contra! hn
    rw [show B = 0 from Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at ht
    have : 0 < U := by linarith
    exact (not_lt_of_ge (by positivity)) ht
  have bu : Budget w X L u U := by simpa using budget 0 hB
  by_cases all : Fintype.card κ ≤ leafLimit U
  · exact selection_empty w X L (h := h) hw hs hU hu hd ha room long ht bu all hhalf
  obtain ⟨T,pool,hsize,hpieces,hcover⟩ := shapes (κ := κ) h (leafLimit U) R (treeHeight_bounds hr).1
  refine selection w X L T hw hs hU hu hd ha room long ht bu ?_
  intro i hi p
  have hp : 0 < p := by unfold p; positivity
  have hp2 : 2*p ≤ 1 := by
    unfold p
    rw [← mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : i+1 ≤ B+N)) hu.le).trans room
  have he : treeEta R ≤ 1/16 := by
    unfold treeEta
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨C,hc,hv⟩ := owners w X L T pool hw hs hsize hcover hp (by linarith) hU
    (budget i hi) ((div_le_iff₀ gap_pos).mp (leafLimit_bounds hU).1)
    ((div_le_iff₀ gap_pos).mp (nodeLimit_bounds h hU).1) (η := treeEta R) (by simp [treeEta])
  obtain ⟨hC,hk,hD⟩ := hpieces C hc
  have hne : C.Nonempty := by
    by_contra! hempty
    simp [hempty] at hD
    exact all hD
  refine ⟨C.biUnion id,hD,?_⟩
  rw [show 2*treeLambda R = treeA R * treeGamma R * treeEta R by unfold treeLambda; ring]
  exact merge w X L T C hw hs hl hne hC hk hp hp2 (treeEta_pos R) he
    (A := treeA R) (γ := treeGamma R) rfl rfl hv

/-- A single absolute constant controls the number of doublings for all
finite label alphabets, distributions and starting scales. -/
theorem tree_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω ι κ α : Type} [Fintype Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
      [Fintype κ] [DecidableEq κ] (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)
      (U u : ℝ), 1 ≤ U → 0 < u → 2 ≤ Fintype.card κ →
      (∀ x, 0 ≤ w x) → (∑ x, w x = 1) → (∀ i x y, X x = X y → L i x = L i y) →
      let r := Fintype.card κ
      let h := treeHeight r
      let R := nodeLimit h U
      let B := treeB h U
      let N := treeN R
      (leafLimit U:ℝ) ≤ (8/gap+1)*U ∧ ((B+N:ℕ):ℝ) ≤ exp (C*U^2*log (2*r)^2) ∧
      (2^(B+N)*u ≤ 1 → (∀ i < B, Budget w X L (2^i*u) U) →
        Winner w X L u (treeLambda R) (treeDelta R) (leafLimit U) B N) := by
  obtain ⟨C,hc,bounds⟩ := tree_scale_bound
  refine ⟨C,hc,?_⟩
  intro Ω ι κ α _ _ _ _ _ _ w X L U u hU hu hr hw hs hl r h R B N
  obtain ⟨_,_,_,hd,_,_,_,hb,hn,hsize⟩ := bounds r U hr hU
  exact ⟨(leafLimit_bounds hU).2,hsize,fun room budget =>
    tree_complement w X L hw hs hl hr hu hU hd room budget hb hn⟩

#print axioms tree_complement
#print axioms tree_asymptotic
end RestrictionEnvelope.Tree
