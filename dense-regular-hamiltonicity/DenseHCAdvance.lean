module

public import DenseHCSplitParent

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] [Fintype I] {W : Flow V} {p : Labels V I}
  {Q F G : DGraph V} {Z : Finset V} {C κ L M v u : ℝ} {a K R s : ℕ} {g q : I → I}

/-- An explicit numerical sufficient condition. B bounds the vertices frozen
for the phase, M the committed forest size, X all inter-parent mass. -/
def Fits (C κ L B M X n : ℝ) (K R : ℕ) : Prop :=
  2 * (B + (K : ℝ) * (2 * R)) + X + C * (2 * M) * (2 * M) / n + C * (B + 2 * R) ≤ κ * L / 2

namespace Phase
variable {d : Phase V I}

theorem loss_bound (hc : 0 ≤ C) (hk : Fintype.card I ≤ K) {B X : ℝ}
    (sz : (d.frozen.card : ℝ) ≤ B) (maxQ : arcCount Q ≤ M)
    (mass : Flow.crossing d.W (d.child.map d.parent) ≤ X)
    (fits : Fits C κ L B M X (Nat.card V) K R) : d.loss Q C R ≤ κ * L / 2 := by
  apply le_trans _ fits
  have sq : C * (2 * arcCount Q) * (2 * arcCount Q) / Nat.card V ≤
      C * (2 * M) * (2 * M) / Nat.card V := by
    have le := mul_le_mul_of_nonneg_left maxQ (by norm_num : (0 : ℝ) ≤ 2)
    have nn : 0 ≤ 2 * arcCount Q := mul_nonneg (by norm_num) (size_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left le hc)
      le nn (mul_nonneg hc (nn.trans le))) (Nat.cast_nonneg _)
  have rk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (Fintype.card I : ℝ) ≤ K)
    (show (0 : ℝ) ≤ 2 * R from mul_nonneg (by norm_num) (Nat.cast_nonneg R))
  unfold loss
  linarith [mul_le_mul_of_nonneg_left sz hc]

end Phase

/-- Complete one level change, touching no frozen incidences. The initial
forest can use arbitrary actual arcs, not just positive-weight positions. -/
theorem advance {B : ℝ} (uniform : Flow.Uniform W C) (light : Flow.Light W p κ)
    (loops : ∀ i, ¬ 0 < W i i) (allowed : ∀ i j, 0 < W i j → G i j)
    (hn : 0 < Nat.card V) (hc : 0 ≤ C) (kpos : 0 < κ) (kup : κ ≤ 1)
    (hk : Fintype.card I ≤ K) (hs : Fintype.card (I × I) ≤ s) (ha : 2 < a * κ)
    (lim : K * (1 + 2 * a) ≤ R) (pv : 0 < v) (le : v ≤ u) (pl : 0 < L)
    (par : Components (Flow.above W p v) g) (ch : Components (Flow.above W p u) q)
    (gap : ∀ t, v < Flow.weight W p t → L ≤ Flow.weight W p t)
    (hf : Forest F) (actual : Contains G F) (bal : Balanced (p.map g) F)
    (held : support F ⊆ Z) (sz : (Z.card : ℝ) ≤ B)
    (limit : arcCount F + (R : ℝ) * (s * u + arcCount F) ≤ M)
    (fits : Fits C κ L B M (s * v) (Nat.card V) K R) :
    ∃ Q, Forest Q ∧ Contains G Q ∧ Balanced (p.map q) Q ∧ arcCount Q ≤ M ∧ Frozen F Q Z := by
  let d : Phase V I := ⟨p.map q,g,W,F,Z,fun i j he =>
    ⟨held (mem_filter.mpr ⟨mem_univ _,fun h => h.1 j he⟩),
     held (mem_filter.mpr ⟨mem_univ _,fun h => h.2 i he⟩)⟩⟩
  have start : d.Valid F := ⟨hf,fun _ _ e => e,fun _ _ e => Or.inl e⟩
  have refines := par.refines ch (fun _ _ e => le.trans_lt e)
  have eq : d.child.map d.parent = p.map g := Labels.map_comp p refines
  have init : Balanced (d.child.map d.parent) d.base := by rw [eq]; exact bal
  have cross : Flow.crossing d.W (d.child.map d.parent) ≤ s * v := by
    rw [eq]
    exact (Flow.group_crossing par pv.le).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) pv.le)
  have mass : Flow.crossing W d.child ≤ s * u :=
    (Flow.group_crossing ch (pv.le.trans le)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (pv.le.trans le))
  have cost : arcCount F + (R : ℝ) * surplus d.child F ≤ M := by
    rw [surplus_cut]
    have h := (deficit_le_cross uniform hf.toPartial d.child
      (fun v => 0 < charge d.child F v)).trans (add_le_add mass le_rfl)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R))).trans limit
  have room : ∀ Q, d.Valid Q → arcCount Q ≤ M → d.Room Q C κ L R := by
    intro Q hq bq
    refine ⟨uniform,light.map uniform.nonneg q,loops,hn,hc,kpos,kup,pl,
      Phase.loss_bound hc hk sz bq cross fits,?_⟩
    intro S pos
    have b := hq.balance hf init
    rw [eq] at b
    exact Phase.split_parent (q := q) uniform par gap b pos
  obtain ⟨Q,hq,bq,mq⟩ := Phase.finish start cost
    (fun Q valid b i hi => (room Q valid b).unit valid hi ha hk lim)
  refine ⟨Q,hq.forest,?_,bq,mq,hq.freeze⟩
  intro i j he
  exact (hq.allowed i j he).elim (actual i j) fun e => allowed _ _ e.2.2.1

end DenseHC.Factor
