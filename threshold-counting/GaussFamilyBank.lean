module
public import GaussFamilyScan

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ} {X n : ℕ}

/-- Fetch the comparison order, term orders and polynomial family once per
    family. Every subsequent table computation uses this same built grid. -/
def bank (g : Grid n) :=
  Clear.build (β:=fun i => ∀ k, J i k → RationalTable (fun _ : I => Fin n) (degree f))
    (fun _ _ _ => emptyTable) (fun i => do
      tick (3*fo.items.length)
      ctabs g io (ko i) (js i) (f i) (degree_le f i)) fo.items

omit [Fintype I] in
lemma bank_val (g : Grid n) : (bank io fo ko js f g).val = tablesOn f g := by
  simp only [bank,Clear.build_val,bind_val,ctabs_val]
  rfl

variable {io ko js f a}

private lemma charge {X : ℕ} (big : 2 ≤ X) : X*(3*X+X^128+2) ≤ X^140 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  exact Pw.bound1 X _ big (by decide)

omit [DecidableEq F] in
lemma Room.one (b : Room io ko js f a ε X) (he : 0 < ε)
    (ha : radius (precision f ε) ≤ X) (hm : mS (radius (precision f ε)) ^ degree f ≤ X) (i : F) :
    let g := commonGrid f he
    (ctabs g io (ko i) (js i) (f i) (degree_le f i)).cost ≤ X^128 ∧
    tableInputSize g.weights (fun _ => Roster.indices g.size_pos) io (ko i) (js i)
      (tablesOn f g i) (a i) (ε/2) ≤ X^64 := by
  let A := radius (precision f ε)
  have pos : 0 < A := radius_pos (tolerance_pos _ _ _ he)
  let g := commonGrid f he
  have big : 2 ≤ X := by have := b.big; omega
  obtain ⟨_,_,t,r⟩ := gauss_poly X (gaussInputSize io (ko i) (js i) (f i) (a i) ε)
    A (degree f) (mS A ^ degree f) io.items.length (count K) (scalarBits ε) (ko i).items.length
    big (b.family i) ha b.d hm (io.length.trans_le b.v) b.k b.eps
      ((ko i).length.trans_le ((count_le (K:=K) i).trans b.k))
  exact ⟨(ctabs_cost g io (ko i) (js i) (f i) (degree_le f i) (S:=midS A)
    (L:=gaussInputSize io (ko i) (js i) (f i) (a i) ε) (fits_point pos)
    (fun k j => by have := gis_mono io (ko i) (js i) (f i) (a i) ε k j; omega)
    (fun k j => by have := gis_mono io (ko i) (js i) (f i) (a i) ε k j; omega)
    (gis_js io (ko i) (js i) (f i) (a i) ε)).trans t,
    (tis_grid_le pos io (ko i) (js i) (f i) (degree_le f i) (a i) ε).trans r⟩

lemma Room.tables (b : Room io ko js f a ε X) (he : 0 < ε)
    (ha : radius (precision f ε) ≤ X) (hm : mS (radius (precision f ε)) ^ degree f ≤ X) :
    (bank io fo ko js f (commonGrid f he)).cost ≤ X^140 := by
  have H := fo.length.trans_le b.h
  unfold bank
  refine (Clear.build_cost _ _ _ (c:=3*X+X^128) (fun i => ?_)).trans
    ((Nat.mul_le_mul_right _ H).trans (charge (by have := b.big; omega)))
  rw [bind_cost,tick_cost]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ H) (b.one he ha hm i).1

private lemma phase_width {T X : ℕ} (big : 3 ≤ X) (h : T ≤ X^64) : 2*T+2 ≤ X^65 := by
  have a : X ≤ X^64 := Nat.le_self_pow (by decide) _
  rw [pow_succ X 64]
  exact (show 2*T+2 ≤ X^64*3 by omega).trans (Nat.mul_le_mul_left _ big)

omit [DecidableEq F] in
lemma Room.maxima (b : Room io ko js f a ε X) (he : 0 < ε)
    (ha : radius (precision f ε) ≤ X) (hm : mS (radius (precision f ε)) ^ degree f ≤ X) :
    let g := commonGrid f he
    Close45.maxInput g.weights (fun _ => Roster.indices g.size_pos) io ko js (tablesOn f g) a (ε/2) ≤ X^64 ∧
    Close45.maxWidth (tablesOn f g) a ≤ (X^65)^(count K) := by
  let g := commonGrid f he
  refine ⟨Finset.sup_le fun i _ => (b.one he ha hm i).2,Finset.sup_le fun i _ => ?_⟩
  have hx := b.big
  exact (size_le_pow_widths g.weights (fun _ => Roster.indices g.size_pos) io (ko i) (js i)
    (tablesOn f g i) (a i) (ε/2)).trans ((Nat.pow_le_pow_left (phase_width hx
      (b.one he ha hm i).2) _).trans (Nat.pow_le_pow_right (by positivity) (count_le i)))

end
end ThresholdCounting.Normal.Family
