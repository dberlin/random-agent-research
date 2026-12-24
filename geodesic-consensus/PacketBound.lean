module

public import BankBill
public import DeficitMoments

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Real Switch
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {p : ℝ} {n k : ℕ}

private lemma partial_price {m : ℕ} (hm : m ≤ n) (hk : k ≤ m+1) :
    splitSum m k ≤ 2 * √(2*((n:ℝ)+1)) := by
  have extend : splitSum m k ≤ splitSum m (m+1) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => by unfold splitCost; positivity)
  rw [splitSum_succ,show splitCost (m+1) (m+1) = 0 by simp [splitCost],add_zero] at extend
  refine extend.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [split_sum m,show (m:ℝ) ≤ n by exact_mod_cast hm]

lemma ActiveOrder.potential_bound (S : Word I) (one : k ≤ ones S)
    (zero : k ≤ Fintype.card (Sites S false)) (dim : Fintype.card I ≤ n) :
    ActiveOrder.potential S k ≤ 4 * √(2*((n:ℝ)+1)) := by
  have count := (site_counts S).2
  let m := Fintype.card (Sites S false)
  have first := partial_price (n := n) (m := ones S) (k := k) (by omega) (by omega)
  have second : (∑ i ∈ range k, splitCost m (i+1)) ≤ 2 * √(2*((n:ℝ)+1)) := by
    by_cases h : m = 0
    · simp [show k = 0 by unfold m at h; omega]
    have eq : m-1+1 = m := by omega
    have out := partial_price (n := n) (m := m-1) (k := k) (by unfold m; omega) (by omega)
    unfold splitSum at out
    rwa [eq] at out
  unfold ActiveOrder.potential
  linarith only [first,second]

/-- Add a deterministic loss to a scaled charge on the same layer. -/
private lemma affine_cost (w : ℕ) (hw : w ≤ Fintype.card K) (hp : 1 ≤ p)
    (f g : Word K → ℝ) (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    {A D M : ℝ} (ha : 0 < A) (hd : 0 < D) (hm : 0 < M)
    (point : ∀ x ∈ layer K w, f x ≤ A + D*g x)
    (norm : (layerMean w (fun x => g x ^ p)) ^ (1/p) ≤ M) :
    (layerMean w (fun x => f x ^ p)) ^ (1/p) ≤ A + D*M := by
  have pp : 0 < p := by linarith
  let u := fun (i : Bool) (x : Word K) => if i then A else D*g x
  let v := fun i : Bool => if i then A else D*M
  have pos (i : Bool) (_ : i ∈ univ) : 0 < v i := by cases i <;> simp [v,ha,mul_pos hd hm]
  have nn (i : Bool) (_ : i ∈ univ) (x : Word K) : 0 ≤ u i x := by
    cases i <;> simp [u,ha.le,mul_nonneg hd.le (gn x)]
  have each (i : Bool) (_ : i ∈ univ) : (layerMean w (fun x => u i x ^ p)) ^ (1/p) ≤ v i := by
    cases i
    · have n : 0 ≤ layerMean w (fun x => g x ^ p) :=
        div_nonneg (sum_nonneg fun x _ => rpow_nonneg (gn x) _) (by positivity)
      have eq : layerMean w (fun x => u false x ^ p) = D^p * layerMean w (fun x => g x ^ p) := by
        unfold layerMean; rw [← mul_div_assoc,mul_sum]
        congr 1
        exact sum_congr rfl fun x _ => mul_rpow hd.le (gn x)
      rw [eq,mul_rpow (by positivity) n,← rpow_mul hd.le,mul_one_div_cancel pp.ne',rpow_one]
      exact mul_le_mul_of_nonneg_left norm hd.le
    · have card : (0:ℝ) < (layer K w).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty hw))
      change (layerMean (J := K) w (fun _ => A^p)) ^ (1/p) ≤ A
      rw [layerMean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ card.ne',← rpow_mul ha.le,
        mul_one_div_cancel pp.ne',rpow_one]
  have h := layer_sum univ w u v hp pos nn each
  simp only [Fintype.sum_bool,u,v,ite_true,Bool.false_eq_true,ite_false] at h
  refine le_trans (rpow_le_rpow ?_ ?_ (show 0 ≤ 1/p by positivity)) h
  · exact div_nonneg (sum_nonneg fun x _ => rpow_nonneg (fn x) _) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (sum_le_sum fun x hx => rpow_le_rpow (fn x) (point x hx) pp.le)
      (Nat.cast_nonneg _)

variable [DecidableEq K] {r s j a b P : ℕ}

/-- Equation (1), with any sufficient number of buffer slots and a smaller
coefficient of √p. No layout, ordering or packet hypotheses remain. -/
theorem packet_bound (F : Word K → Bool) (band : Band F r s) (size : Fintype.card K = 2*r+s)
    (offset : j ≤ s) (room : 2*(s+2) ≤ a) (hb : 1 ≤ b) (capacity : r ≤ P*b)
    (fit : a*P < r) (hp : 1 ≤ p) :
    Moments.lp F (r+j) p ≤ s + 2*(a:ℝ)*P + 128*r*((s:ℝ)+2)^2/(a+1) +
      16*b*√(2*((Fintype.card K:ℝ)+1))*(√((s:ℝ)+2)+√p) := by
  let k := r-a*P
  have kp : 0 < k := by unfold k; omega
  have rk : r = k+a*P := by unfold k; omega
  have pp : 0 < p := by linarith
  have rp : 0 < r := by omega
  have pb : 0 < P := Nat.pos_of_mul_pos_right (rp.trans_le capacity)
  have small : a ≤ r := (Nat.le_mul_of_pos_right a pb).trans fit.le
  let I := Fin (2*k+s)
  let B := Fin (2*a)
  have dim : Fintype.card I = 2*k+s := Fintype.card_fin _
  have bs : Fintype.card B = 2*a := Fintype.card_fin _
  have total : Fintype.card (I ⊕ (Fin P × B)) = Fintype.card K := by
    rw [Fintype.card_sum,Fintype.card_prod,dim,bs,Fintype.card_fin,size,rk]
    ring
  obtain ⟨S,hs⟩ := layer_nonempty (J := I) (w := k+j) (by omega)
  obtain ⟨u,hu⟩ := layer_nonempty (J := B) (w := a) (by omega)
  have sw := mem_layer.mp hs
  have one : k ≤ ones S := by omega
  have zero : k ≤ Fintype.card (Sites S false) := by have := (site_counts S).2; omega
  obtain ⟨O⟩ := ActiveOrder.exists_order kp zero one
  obtain ⟨C⟩ := Cuts.exists_cuts (k := k) (P := P) (b := b) (by omega)
  let L : Bank I B K P := ⟨Fintype.equivOfCardEq total,fun _ => u,a,s+2,j,bs,by omega,room⟩
  have bal : ∀ t, ones (L.u t) = L.a := fun _ => mem_layer.mp hu
  have pop : ones S + P*L.a = r+L.j := by change ones S + P*a = r+j; rw [Nat.mul_comm P]; omega
  let A : ℝ := s + 2*(a:ℝ)*P + 128*r*((s:ℝ)+2)^2/(a+1)
  let M := 8*√(2*((Fintype.card K:ℝ)+1))*(√((s:ℝ)+2)+√p)
  have ap : 0 < A := by unfold A; positivity
  have mp : 0 < M := by unfold M; positivity
  have estimate : (layerMean (r+j) (fun x => L.cost F C O x ^ p)) ^ (1/p) ≤ M := by
    refine (L.cost_moment F C O bal pop hp).trans ?_
    have h := ActiveOrder.potential_bound (n := Fintype.card K) S one zero (by omega)
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*√L.H + 2*√p by positivity)).trans_eq ?_
    rw [show L.H = s+2 by rfl,Nat.cast_add,Nat.cast_ofNat]
    unfold M; ring
  have point (y : Word K) (hy : y ∈ layer K (r+j)) : (deficit F y : ℝ) ≤ A + 2*b*L.cost F C O y := by
    refine (L.pointwise F C O band rfl small offset bal pop (by omega) y (mem_layer.mp hy)).trans ?_
    apply add_le_add_left
    change (Fintype.card K : ℝ) - (2*k : ℕ) + (2*k : ℕ) * (64*((s:ℝ)+2)^2 / (a+1)) ≤ A
    have eq : (Fintype.card K : ℝ) - (2*k : ℕ) = s + 2*(a:ℝ)*P := by
      rw [size,rk]; push_cast; ring
    rw [eq]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show 2*k ≤ 2*r by omega)) (by positivity)).trans_eq ?_)
    push_cast; ring
  refine (affine_cost (r+j) (by omega) hp (fun x => (deficit F x : ℝ)) (L.cost F C O)
    (fun _ => by positivity) (L.cost_nn F C O) ap (show 0 < 2*(b:ℝ) by positivity) mp point estimate).trans_eq ?_
  unfold A M; ring

end
end GeodesicConsensus.Reference
