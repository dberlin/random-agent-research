module

public import DenseHCExit

@[expose] public section

namespace DenseHC.Factor.Phase
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] {d : Phase V I} {Q : DGraph V} {C κ L : ℝ}
  {p : I} {r : ℕ} {S : I → Prop}

theorem inside_upper (u : Flow.Uniform d.W C) (light : Flow.Light d.W d.child κ)
    (hc : 0 ≤ C) (hk : κ ≤ 1) (hn : 0 < Nat.card V) (loops : ∀ i, ¬ 0 < d.W i i)
    (partialQ : Partial Q) (closed : ∀ v, d.Reach Q p (r + 2) v → S v)
    {B : Finset V} (sub : d.frozen ⊆ B)
    (init : ∀ i, i ∉ B → S (d.child.row i) → ¬ d.Ready Q p r i → d.Out Q S i) :
    d.inside S ≤ B.card + (C * (2 * arcCount Q) * (2 * arcCount Q) / Nat.card V +
      (C * (d.frozen.card + (2 : ℝ) * r) +
       ((1 - κ) * (size (d.Out Q S) - d.exposed Q p S r) +
        (1 - κ) * d.exposed Q p S (r + 2)))) := by
  obtain ⟨Z,zsmall,rer⟩ := exception_lists S closed loops
  let X := fun i => d.Out Q S i ∧ ¬ d.Ready Q p r i
  let T := fun i => d.Out Q S i ∧ d.Ready Q p (r + 2) i
  let Y := fun j => ∃ i, T i ∧ Q i j
  let A := fun i => ¬ Isolate Q i
  let Bad := fun i j => j ∈ d.frozen ∪ Z i
  have bad : ∀ i, size (Bad i) ≤ d.frozen.card + (2 : ℝ) * r := by
    intro i
    unfold Bad
    rw [size_mem]
    exact_mod_cast (card_union_le d.frozen (Z i)).trans (Nat.add_le_add_left (zsmall i) _)
  have smallA : size A ≤ 2 * arcCount Q := by
    have h : size A ≤ size (fun i => ¬ EndRow Q i) + size (fun i => ¬ StartCol Q i) := by
      apply size_union_le
      intro i hi
      exact or_iff_not_imp_left.mpr fun e c => hi ⟨Classical.byContradiction e,c⟩
    linarith [occupied_rows Q,occupied_cols Q]
  have square : C * size A * size A / Nat.card V ≤
      C * (2 * arcCount Q) * (2 * arcCount Q) / Nat.card V := by
    have nn := size_nonneg A
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left smallA hc)
      smallA nn (mul_nonneg hc (nn.trans smallA))) (Nat.cast_nonneg _)
  have ex : size X = size (d.Out Q S) - d.exposed Q p S r := by
    have e := size_partition (d.Out Q S) (d.Ready Q p r)
    exact eq_sub_of_add_eq' e
  have ey : size Y ≤ d.exposed Q p S (r + 2) := partialQ.image_bound T
  have bound := add_le_add (le_refl (C * (d.frozen.card + (2 : ℝ) * r)))
    (add_le_add (mul_le_mul_of_nonneg_left ex.le (sub_nonneg.mpr hk))
      (mul_le_mul_of_nonneg_left ey (sub_nonneg.mpr hk)))
  refine le_trans ?_ (add_le_add (size_mem B).le (add_le_add square bound))
  apply u.charge_loss light hn hc _ _ _ Bad X Y bad
  intro i j hij pos
  obtain ⟨si,sj,eq⟩ := hij
  by_cases bi : i ∈ B
  · exact Or.inl bi
  by_cases aa : A i ∧ A j
  · exact Or.inr (Or.inl aa)
  by_cases bj : Bad i j
  · exact Or.inr (Or.inr (Or.inl bj))
  have diff : d.child.row i ≠ d.child.col j := fun e => sj (e ▸ si)
  refine Or.inr (Or.inr (Or.inr ⟨?_,diff⟩))
  by_cases ready : d.Ready Q p r i
  · have ok : Isolate Q i ∨ Isolate Q j :=
      or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' => aa ⟨h,h'⟩
    simp only [Bad,mem_union,not_or] at bj
    exact Or.inr (rer i j ready ⟨fun h => bi (sub h),bj.1,pos,eq,diff⟩ sj bj.2 ok)
  · exact Or.inl ⟨init _ bi si ready,ready⟩

variable [Fintype I]

/-- This is a numerical condition on an actual phase, not a graph oracle.
The reserve is charged twice, once for row access and once for reverse arcs. -/
noncomputable def loss (d : Phase V I) (Q : DGraph V) (C : ℝ) (R : ℕ) :=
  2 * (d.frozen.card + (Fintype.card I : ℝ) * (2 * R)) +
    Flow.crossing d.W (d.child.map d.parent) +
    C * (2 * arcCount Q) * (2 * arcCount Q) / Nat.card V + C * (d.frozen.card + (2 : ℝ) * R)

structure Room (d : Phase V I) (Q : DGraph V) (C κ L : ℝ) (R : ℕ) : Prop where
  unif : Flow.Uniform d.W C
  light : Flow.Light d.W d.child κ
  none : ∀ i, ¬ 0 < d.W i i
  card : 0 < Nat.card V
  cap : 0 ≤ C
  pos : 0 < κ
  upper : κ ≤ 1
  large : 0 < L
  small : d.loss Q C R ≤ κ * L / 2
  split : ∀ S, 0 < deficit d.child Q S → L ≤ d.outgoing S ∨ L ≤ d.incoming S

variable {R a : ℕ}

theorem Room.growth (h : d.Room Q C κ L R) (hq : Partial Q)
    (hd : 0 < deficit d.child Q S) (reached : ∀ v, S v → d.Reach Q p r v)
    (closed : ∀ v, d.Reach Q p (r + 1 + 2 * a) v → S v) (lim : r + 1 + 2 * a ≤ R)
    (t : ℕ) (ht : t < a) :
    d.exposed Q p S (r + 1 + 2 * t) + κ * max (size (d.Out Q S)) L / 2 ≤
      d.exposed Q p S (r + 1 + 2 * (t + 1)) := by
  obtain ⟨B,sub,bsize,rev,init⟩ := initial S reached (fun v hv => closed v (hv.mono (by omega)))
  have lower := inside_lower h.unif hq hd (h.split S hd) rev
  let m := r + 1 + 2 * t
  have hm : m + 2 ≤ r + 1 + 2 * a := by unfold m; omega
  have up := inside_upper h.unif h.light h.cap h.upper h.card h.none hq
    (fun v hv => closed v (Reach.mono (r := m + 2) hv hm)) sub
    (fun i hi si miss => ⟨si,init i hi si fun ready => miss (ready.mono (by unfold m; omega))⟩)
  have b : (B.card : ℝ) ≤ d.frozen.card + (Fintype.card I : ℝ) * (2 * R) := by
    exact_mod_cast bsize.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (show r ≤ R by omega))) _)
  have cm := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ R by exact_mod_cast (show m ≤ R by omega)) h.cap
  have small := h.small
  unfold loss at small
  have mono : d.exposed Q p S m ≤ d.exposed Q p S (m + 2) :=
    size_mono fun _ e => ⟨e.1,e.2.mono (by omega)⟩
  have le₁ := le_max_left (size (d.Out Q S)) L
  have le₂ := le_max_right (size (d.Out Q S)) L
  rw [show r + 1 + 2 * (t + 1) = m + 2 by unfold m; omega]
  change d.exposed Q p S m + _ ≤ _
  linarith only [lower,up,b,cm,small,
    mul_le_mul_of_nonneg_left mono h.pos.le,mul_le_mul_of_nonneg_left le₁ (sub_nonneg.mpr h.upper),
    mul_le_mul_of_nonneg_left le₂ h.pos.le]

end DenseHC.Factor.Phase
