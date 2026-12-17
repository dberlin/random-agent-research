module
public import Correlation
public import BooleanPrograms

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Module
open scoped Classical
variable {m D N T k : ℕ} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]
variable (e : Encoding m D E)

theorem gram_contradiction {a : ℕ} {u v : ℚ} (ha : 256 ≤ a)
    (hu : 2^(a-loss a) ≤ u) (hv : 2^(loss a+2) ≤ v)
    (h : (u*v)^2 ≤ u*(v*((2:ℚ)^a + (v-1)*2^(a-loss a-2)))) : False := by
  let z : ℚ := 2^(a-loss a-2)
  have hz : 0 < z := by unfold z; positivity
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have h1 : (2:ℚ)^a ≤ v*z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hz.le)
    unfold z; rw [← pow_add, show loss a + 2 + (a-loss a-2) = a by unfold loss; omega]
  have h2 : 4*z ≤ u := by
    refine le_trans ?_ hu
    unfold z; rw [show (4:ℚ)=2^2 by norm_num, ← pow_add, show 2+(a-loss a-2) = a-loss a by unfold loss; omega]
  rw [sq, ← mul_assoc u v] at h
  have h3 := (mul_le_mul_iff_right₀ (mul_pos hu' hv')).mp h
  change u*v ≤ 2^a + (v-1)*z at h3
  nlinarith [mul_le_mul_of_nonneg_right h2 hv'.le, mul_pos hv' hz]

/-- No accepted product can be contained in *either* level of the seeded
cubic. The larger block can have arbitrary length. -/
theorem no_rectangle {s : Seed D} (good : Good e s) (c : Bit) :
    ¬ ContainsRectangle (fun x => evalData e s x = c) := by
  rintro ⟨A,B,U,V,b,hAB,ha,hs,hu,hv,hmono⟩
  let f := fun (u : Side A) (v : Side B) => sign (evalData e s (b + ext0 B v + ext0 A u))
  have diag (v) (_ : v ∈ V) : (∑ u, f u v * f u v) ≤ (2:ℚ)^A.card := by
    simp only [f, ← sign_add, CharTwo.add_self_eq_zero]; simp [sign]
  have off (v) (_ : v ∈ V) (w) (_ : w ∈ V) (hne : v ≠ w) :
      (∑ u, f u v * f u w) ≤ (2:ℚ)^(A.card-loss A.card-2) := by
    let y := ext0 B v - ext0 B w
    have hy : y ≠ 0 := sub_ne_zero.mpr (fun h => hne (ext0_inj B h))
    have hz (i) (hi : i ∈ A) : y i = 0 := by
      have hi' : i ∉ B := fun h => disjoint_left.mp hAB hi h
      simp [y,hi']
    refine le_trans (le_of_eq ?_) (column_bound e good (b + ext0 B w) hy hz ha hs)
    apply sum_congr rfl; intro u _
    have he : b + ext0 B w + ext0 A u + y = b + ext0 B v + ext0 A u := by unfold y; abel
    rw [he, CharTwo.sub_eq_add, sign_add]
  have hsum : (∑ u ∈ U, ∑ v ∈ V, f u v)^2 = ((U.card : ℚ) * V.card)^2 := by
    have he : (∑ u ∈ U, ∑ v ∈ V, f u v) = ∑ _ ∈ U, ∑ _ ∈ V, sign c := by
      refine sum_congr rfl fun u h => sum_congr rfl fun v h' => ?_
      unfold f; rw [hmono u h v h']
    rw [he]; rcases bitCases c with rfl|rfl <;> simp [sign]
  have h := rectangle univ U V (subset_univ _) f _ _ diag off
  rw [hsum] at h
  exact gram_contradiction ha (by unfold loss; exact_mod_cast hu) (by unfold loss; exact_mod_cast hv) h

theorem data_bound (extract : Extraction m k) (P : Program (Fin m) N) (hn : 2 ≤ N)
    (ht : T ≤ k*m) {s : Seed D} (good : Good e s) (c : Bit)
    (sound : ∀ x, P.accepts T x → evalData e s x = c) :
    (P.accepted T).card * 2^(m/budget k) ≤ N * 2^m := by
  by_contra! h
  obtain ⟨A,B,U,V,b,dis,ha,hs,hu,hv,hacc⟩ := extract P hn ht h
  exact no_rectangle e good c ⟨A,B,U,V,b,dis,ha,hs,hu,hv,fun u h v h' => sound _ (hacc u h v h')⟩

#print axioms no_rectangle
#print axioms data_bound
end BooleanTransfer
