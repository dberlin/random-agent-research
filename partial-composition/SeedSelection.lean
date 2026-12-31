module

public import SeedAffine

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {K J : Type} {m : ℕ}

/-- An arbitrary binary ordering of field elements can be used. The
    first 2^(m-j-1) words have j+1 initial zero digits. -/
def prefixSet (order : K ≃ Fin (2^m)) (j : Fin m) : Finset K :=
  univ.image order.symm |>.filter (fun x => (order x).val < 2^(m-(j.val+1)))

lemma size (order : K ≃ Fin (2^m)) (j : Fin m) :
    (prefixSet order j).card = 2^(m-(j.val+1)) := by
  let r := 2^(m-(j.val+1))
  have e : r ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
  have H (x : K) : x ∈ prefixSet order j ↔ (order x).val < r := by
    unfold prefixSet
    rw [mem_filter]
    exact and_iff_right (mem_image.mpr ⟨order x,mem_univ _,order.symm_apply_apply x⟩)
  change (prefixSet order j).card = r
  rw [← card_range r]
  refine card_bij (fun x _ => (order x).val) (fun x hx => mem_range.mpr ((H x).mp hx))
    (fun _ _ _ _ eq => order.injective (Fin.ext eq)) ?_
  intro i hi
  have l := mem_range.mp hi
  let y := (⟨i,l.trans_le e⟩ : Fin (2^m))
  refine ⟨order.symm y,(H _).mpr ?_,?_⟩ <;> rw [order.apply_symm_apply]
  exact l

variable [_root_.Field K] [Fintype K]

omit [_root_.Field K] in
lemma frequency (order : K ≃ Fin (2^m)) (j : Fin m) :
    ((prefixSet order j).card:ℝ)/Fintype.card K = rate j.val := by
  rw [size,Fintype.card_congr order,Fintype.card_fin,rate]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel j.isLt,one_mul]

lemma probability (a : J ↪ K) (order : K ≃ Fin (2^m)) (j : Fin m) (T : Finset J)
    (lo : 1/4 ≤ T.card*rate j.val) (hi : T.card*rate j.val ≤ 1/2) :
    1/8 ≤ ∑ r, if (hits T (draws a (prefixSet order j) r)).card = 1 then weight r else 0 := by
  refine isolate weight (fun r => (hits T (draws a (prefixSet order j) r)).card) _ nn lo hi ?_ ?_
  · simp only [count,Finset.mul_sum]
    rw [sum_comm]
    simp only [first,frequency,sum_const,nsmul_eq_mul]
  · simp only [factorial,Finset.mul_sum]
    rw [sum_comm,mul_pow]
    calc
      _ ≤ ∑ _i ∈ T, (T.card:ℝ)*rate j.val^2 := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        refine le_trans (b:=∑ _k ∈ T.erase i, rate j.val^2) (sum_le_sum fun k hk => ?_) ?_
        · rw [second a _ (Ne.symm (mem_erase.mp hk).1),frequency]
        · rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (sq_nonneg _)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end PartialComposition.Isolation.Seed
