module

public import DenseHCScale

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {F G : DGraph V} {Z : Finset V}
  {W : Flow V} {p : Labels V I} {C κ H B σ η v : ℝ} {K R s a : ℕ} {g : I → I}

/-- One persistent reserve suffices. Refreeze the current forest at the start
of a level, but only the initial reserve must remain protected across levels. -/
def Keep (p : Labels V I) (F : DGraph V) (Z : Finset V) :=
  ∀ Q, Forest Q → Frozen F Q Z → Wired p Q

omit [Fintype V] [Fintype I] in
theorem Keep.next {Q : DGraph V} {D : Finset V} (keep : Keep p F Z) (sup : Z ⊆ D)
    (fixed : Frozen F Q D) : Keep p Q Z := by
  have sub : Frozen F Q Z := fun i j e => fixed i j (e.imp (fun h => sup h) (fun h => sup h))
  exact fun _ hf fr => keep _ hf (sub.trans fr (Subset.refl _))

omit [Fintype I] in
theorem support_real (F : DGraph V) : ((support F).card : ℝ) ≤ 2 * arcCount F := by
  have h : size (fun i => ¬ Isolate F i) ≤ size (fun i => ¬ EndRow F i) +
      size (fun i => ¬ StartCol F i) := by
    apply size_union_le
    intro i hi
    by_cases he : EndRow F i
    · exact Or.inr fun hs => hi ⟨he,hs⟩
    · exact Or.inl he
  rw [← size_mem]
  have eq : (fun i => i ∈ support F) = (fun i => ¬ Isolate F i) := by
    funext i; simp [support]
  rw [eq]
  linarith [occupied_rows F,occupied_cols F]

omit [Fintype I] in
theorem terminal (par : Components (Flow.above W p v) g)
    (stop : ¬ ∃ t, v < Flow.weight W p t) : p.map g = p := by
  have eq : g = id := by
    funext i
    exact (par.least (fun j => j = i) (fun a b h => (stop ⟨(a,b),h⟩).elim)
      i (g i) (par.idem i).symm).mp rfl
  rw [eq]
  rfl

/-- Induct on the number of remaining directed links, not a real threshold.
The capacity bound for the final order is independent of the gap found. -/
theorem levels (uniform : Flow.Uniform W C) (light : Flow.Light W p κ)
    (loops : ∀ i, ¬ 0 < W i i) (allowed : ∀ i j, 0 < W i j → G i j)
    (hn : 0 < Nat.card V) (kup : κ ≤ 1)
    (hk : Fintype.card I ≤ K) (hs : Fintype.card (I × I) ≤ s) (ha : 2 < a * κ)
    (lim : K * (1 + 2 * a) ≤ R) (hb : 0 ≤ B)
    (sep : Separation (coeff B s R s) C κ H σ s K R)
    (goal : coeff B s R s * σ ≤ η) (off : Flow.crossing W p ≤ σ * Nat.card V)
    (remaining t : ℕ) (count : (univ.filter fun x => v < Flow.weight W p x).card ≤ remaining)
    (fuel : t + remaining ≤ s) (pv : 1 ≤ v) (cap : v ≤ σ * Nat.card V)
    (gap : ∀ x, v < Flow.weight W p x → H * v ≤ Flow.weight W p x)
    (par : Components (Flow.above W p v) g) (hf : Forest F) (actual : Contains G F)
    (bal : Balanced (p.map g) F) (keep : Keep p F Z)
    (maxF : arcCount F ≤ coeff B s R t * v) (sz : (Z.card : ℝ) ≤ coeff B s R s * v) :
    ∃ Q, Forest Q ∧ Contains G Q ∧ Balanced p Q ∧ Wired p Q ∧ arcCount Q ≤ η * Nat.card V := by
  induction remaining generalizing t v g F with
  | zero =>
    have stop : ¬ ∃ x, v < Flow.weight W p x := by
      rintro ⟨x,hx⟩
      have pos := card_pos.mpr (show (univ.filter fun i => v < Flow.weight W p i).Nonempty from
        ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
      omega
    rw [terminal par stop] at bal
    refine ⟨F,hf,actual,bal,keep F hf (fun _ _ _ => Iff.rfl),?_⟩
    calc
      _ ≤ coeff B s R t * v := maxF
      _ ≤ coeff B s R s * (σ * Nat.card V) := mul_le_mul (coeff_mono hb s R (by omega))
        cap (by linarith) sep.coeffPos.le
      _ = coeff B s R s * σ * Nat.card V := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right goal (Nat.cast_nonneg _)
  | succ r ih =>
    by_cases more : ∃ x, v < Flow.weight W p x
    · have pv' : 0 < v := by linarith
      obtain ⟨L,u,bt⟩ := next_batch (Flow.weight W p) hs sep.big pv' gap more
      have vl := (lt_mul_of_one_lt_left pv' sep.big).trans_le bt.start
      have vu := vl.trans_le bt.order
      obtain ⟨x,hx⟩ := bt.occurs
      have maxU : u ≤ σ * Nat.card V := hx.symm.le.trans ((uniform.weight_le p x).trans off)
      have dec : (univ.filter fun i => u < Flow.weight W p i).card ≤ r := by
        have strict : (univ.filter fun i => u < Flow.weight W p i) ⊂
            (univ.filter fun i => v < Flow.weight W p i) := by
          constructor
          · exact fun i hi => mem_filter.mpr ⟨mem_univ _,vu.trans (mem_filter.mp hi).2⟩
          · intro sub
            have hi := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,vu.trans_eq hx.symm⟩))).2
            exact (not_lt_of_ge hx.le) hi
        exact Nat.le_of_lt_succ ((card_lt_card strict).trans_le count)
      obtain ⟨q,ch⟩ := components (Flow.above W p u)
      let D := Z ∪ support F
      have maxF' : arcCount F ≤ coeff B s R s * v := maxF.trans
        (mul_le_mul_of_nonneg_right (coeff_mono hb s R (by omega)) pv'.le)
      have maxD : (D.card : ℝ) ≤ 3 * coeff B s R s * v := by
        have z : (D.card : ℝ) ≤ Z.card + ((support F).card : ℝ) := by exact_mod_cast card_union_le Z (support F)
        linarith [support_real F]
      have maxQ := coeff_step hb maxF vu.le
      have fits := sep.fits (show (0 : ℝ) < Nat.card V by exact_mod_cast hn)
        pv bt.start bt.span (pv'.trans vu).le maxU
      have fits' : Fits C κ L (3 * coeff B s R s * v) (coeff B s R (t + 1) * u)
            (s * v) (Nat.card V) K R := by
          unfold Fits at fits ⊢
          have pos := (pv'.trans vu).le
          have mn := mul_nonneg (coeff_nonneg hb s R (t + 1)) pos
          have le := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (coeff_mono hb s R (show t + 1 ≤ s by omega)) pos)
            (by norm_num : (0 : ℝ) ≤ 2)
          have nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mn
          have sq := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left le sep.cap)
            le nn (mul_nonneg sep.cap (nn.trans le))) (Nat.cast_nonneg (Nat.card V) : (0 : ℝ) ≤ Nat.card V)
          linarith only [fits,sq]
      obtain ⟨Q,hq,act,bq,cost,fr⟩ := advance uniform light loops allowed hn sep.cap sep.reserve kup
        hk hs ha lim pv' vu.le (pv'.trans vl) par ch bt.lower hf actual bal
        subset_union_right maxD maxQ fits'
      exact ih (t + 1) dec (by omega) (pv.trans vu.le) maxU bt.next ch hq act bq
        (keep.next subset_union_left fr) cost (sz.trans (mul_le_mul_of_nonneg_left vu.le sep.coeffPos.le))
    · have small : (univ.filter fun i => v < Flow.weight W p i).card ≤ r := by
        have empty : (univ.filter fun i => v < Flow.weight W p i) = ∅ := by
          ext i
          simp [show ¬ v < Flow.weight W p i from fun h => more ⟨i,h⟩]
        simp [empty]
      exact ih t small (by omega) pv cap gap par hf actual bal keep maxF sz

end DenseHC.Factor
