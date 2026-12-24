module
public import WeightedWave
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex
open scoped Classical
noncomputable section

namespace Pair
variable {Ω I : Type} [Fintype Ω] {x : I → Ω → ℝ} {g : Promise Ω} {r k : ℕ}

/-- The band bound also holds for two independently chosen sides. -/
theorem crossWave_order (B : Pair x g r) (s t : Bool) {f : V Ω} (d : Deg x k f) :
    Order k (fun z => ∑ y, B.crossWave s t z y * f y) := by
  let c := fun a b => ∑ y, (layer x B.v r a (B.side s) y : ℂ) *
    layer x B.v r b (B.side t) y * f y
  have expand (z : ℂ) : ∑ y, B.crossWave s t z y * f y =
      ∑ a ∈ range (r+1), ∑ b ∈ range (r+1), z^(r-a) * (z⁻¹)^(r-b) * c a b := by
    simp only [crossWave,wave,sum_mul_sum]
    simp only [c,sum_mul,mul_sum]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl; intro a _; rw [sum_comm]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intros; ring
  simp only [expand]
  apply Order.sum; intro a ha; apply Order.sum; intro b hb
  simp only [mem_range] at ha hb
  by_cases h : b+k<a
  · have zero : c a b = 0 := by
      dsimp only [c]
      exact_mod_cast band x B.v r (show a≤r by omega) (show b≤r by omega) d
        (Or.inr h) (B.side s) (B.side t)
    simp only [zero,mul_zero]; exact Order.constant _
  · simpa only [one_mul] using Order.term (k:=k) (r-a) (r-b) (by omega) 1 (c a b)
end Pair

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r : ι → ℕ} {D : ℕ}
variable (P : Waves g r) (p : Blocks J → ℝ)

theorem entry_order (s t : Cube ι) (d : Deg (blocks J).coord D p) :
    Order D (entry P p s t) := by
  let H := fun D (p : Blocks J → ℝ) => ∀ (n : ι → ℕ) (f : (i : ι) → Cube (J i) → ℝ),
    (∀ i, Deg (ordinary (J i)).coord (n i) (f i)) →
    Order (D+∑ i, n i) (entry P (fun x => p x * ∏ i, f i (x i)) s t)
  have k : H D p := by
    apply d.by_var H
    · intro a n f e
      have b := (Order.constant (k:=0) (a:ℂ)).mul (Order.prod univ n
        (fun i z => ∑ y, (P i).crossWave (s i) (t i) z y * f i y)
        (fun i => (P i).crossWave_order (s i) (t i) (e i)))
      convert b using 1
      ext1 z; unfold entry
      rw [Fintype.prod_sum (κ:=fun i => Cube (J i)),mul_sum]; apply sum_congr rfl; intro x _
      rw [prod_mul_distrib,ofReal_mul,ofReal_prod]; ring
    · intro j a b u v n f e
      convert (u n f e).add (v n f e) using 1
      ext1 z; simp only [entry,add_mul,ofReal_add,sum_add_distrib]
    · intro j a u e n f h
      let i := e.1
      let m := fun l => n l + (if l=i then 1 else 0)
      let F := fun (l : ι) (y : Cube (J l)) => if q : l=i then f l y * bit (q.symm ▸ e.2) y else f l y
      have l : ∀ j, Deg (ordinary (J j)).coord (m j) (F j) := by
        intro j; by_cases q : j=i
        · subst j; simp only [m,F,ite_true,dite_true]; exact (h _).mul (Deg.var _)
        · simpa only [m,F,ite_eq_right q,dite_eq_right q,add_zero] using h j
      have eq : ∑ j, m j = (∑ j, n j)+1 := by simp [m,sum_add_distrib]
      have pr (x : Blocks J) : ∏ j, F j (x j) = (∏ j, f j (x j)) * (blocks J).coord e x := by
        rw [← mul_prod_erase _ (fun j => F j (x j)) (mem_univ i),
          ← mul_prod_erase _ (fun j => f j (x j)) (mem_univ i)]
        have off : ∏ j ∈ univ.erase i, F j (x j) = ∏ j ∈ univ.erase i, f j (x j) := by
          apply prod_congr rfl; intro j q; simp [F,(mem_erase.mp q).1]
        rw [off]; simp only [F,dite_true]; change f i (x i)*bit e.2 (x i)*_=_*bit e.2 (x i); ring
      have y := u m F l; rw [eq] at y
      convert y using 1
      · omega
      · congr 1; ext1 x; rw [pr]; ring
    · intro j k a u l n f e; exact (u n f e).mono (Nat.add_le_add_right l _)
  simpa using k (fun _ => 0) (fun _ _ => 1) (fun _ => Deg.const 1)

variable (u v : Cube ι → ℝ)

theorem matrixCoeff_order (d : Deg (blocks J).coord D p) :
    Order D (matrixCoeff P p u v) := by
  unfold matrixCoeff
  apply Order.sum; intro s _; apply Order.sum; intro t _
  simpa only [zero_add] using
    (Order.constant (k:=0) ((u s : ℂ) * v t)).mul (entry_order P p s t d)

theorem matrixCoeff_order_inv (d : Deg (blocks J).coord D p) :
    Order D (fun z => matrixCoeff P p u v z⁻¹) := by
  convert matrixCoeff_order P p v u d using 1
  ext1 z; unfold matrixCoeff; rw [sum_comm]
  apply sum_congr rfl; intro t _; apply sum_congr rfl; intro s _
  rw [mul_comm (u s : ℂ)]
  congr 1; unfold entry; apply sum_congr rfl; intro x _
  congr 1; apply prod_congr rfl; intro i _
  rw [Pair.crossWave,Pair.crossWave,inv_inv,mul_comm]

#check matrixCoeff_order
#check matrixCoeff_order_inv
#print axioms matrixCoeff_order
#print axioms matrixCoeff_order_inv
end
end PartialComposition.Spectral
