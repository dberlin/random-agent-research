module

public import GapParity
public import GapLetters

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {K : Type*} [Field K] {D : Type} [DecidableEq D]

abbrev Letter := Letters 2 4
abbrev Pattern (L : Finset D) := ↥L.powerset

def signs (L : Finset D) (x : D) (s : Pattern L) : K := pm x s.val

def pattern (L : Finset D) (i j : D → Letter) : Pattern L :=
  ⟨agree L i j,mem_powerset.mpr (filter_subset ..)⟩

def charge (L : Finset D) (x : D) : ℝ := if x ∈ L then 8 else 1

variable (L : Finset D)

private theorem sign_free (i j : D → Letter) (x : D) (hx : x ∈ L) :
    signs (K := K) L x (pattern L i j) = 1 - 2 * bit (i x) (j x) := by
  unfold signs pm pattern agree bit
  by_cases e : i x = j x <;> simp [hx,e]
  ring

private theorem pair_support (i j : D → Letter) (x y : D)
    (h : signs (K := K) L x (pattern L i j) + signs L y (pattern L i j) ≠ 0) :
    signs (K := K) L x (pattern L i j) * signs L y (pattern L i j) = 1 := by
  unfold signs pm at h ⊢
  split_ifs at h ⊢ <;> simp_all

private theorem sign_single (x y : D) (hx : x ∈ L) (hy : y ∉ L) :
    Rect (fun i j => signs (K := K) L x (pattern L i j) * signs L y (pattern L i j) = 1)
      (fun i j => signs (K := K) L x (pattern L i j) + signs L y (pattern L i j))
      (32 * charge L x * charge L y) := by
  let g (r : Letter) (j : D → Letter) := (if r = j x then (-1:K) else 1) + 1
  have eq (i j : D → Letter) : g (i x) j = signs (K := K) L x (pattern L i j) + signs L y (pattern L i j) := by
    simp [g,signs,pm,pattern,agree,hx,hy]
  refine ((Rect.rows (fun i => i x) g ?_).mono ?_).cong eq
  · intro i j h; exact pair_support L i j x y (by rwa [← eq])
  · norm_num [charge,hx,hy,Letter,Letters,Half,ZMod.card]

private theorem sign_pair (ψ : AddChar (ZMod 2) K) (hp : ψ.IsPrimitive) (nz : (2:K) ≠ 0)
    (x y : D) :
    Rect (fun i j => signs (K := K) L x (pattern L i j) * signs L y (pattern L i j) = 1)
      (fun i j => signs (K := K) L x (pattern L i j) + signs L y (pattern L i j))
      (32 * charge L x * charge L y) := by
  by_cases hx : x ∈ L
  · by_cases hy : y ∈ L
    · let a := letter (D := D) (p := 2) (d := 4)
      refine ((((paired_rect hp nz (a x) (a y)).scale 2).weaken ?_).mono ?_).cong ?_
      · intro i j h
        have iff : i x = j x ↔ i y = j y := by simpa [paired,a,letter_eq] using h
        unfold signs pm pattern agree
        simp only [mem_filter,hx,hy,true_and,iff]
        split <;> simp
      · norm_num [charge,hx,hy,Digits,ZMod.card]
      · intro i j
        rw [sign_free L i j x hx,sign_free L i j y hy]
        simp only [bit,a,letter_eq]
        ring
    · exact sign_single L x y hx hy
  · by_cases hy : y ∈ L
    · rw [mul_right_comm]
      exact ((sign_single (K := K) L y x hy hx).weaken (fun _ _ h => (mul_comm ..).trans h)).cong
        (fun _ _ => add_comm ..)
    · refine ((Rect.one (fun _ => (2:K)) (fun _ => 1) ?_).mono ?_).cong ?_
      · intro i j _ _; simp [signs,pm,pattern,agree,hx,hy]
      · norm_num [charge,hx,hy]
      · intro i j; simp [signs,pm,pattern,agree,hx,hy,one_add_one_eq_two]

private theorem match_price (ψ : AddChar (ZMod 2) K) (hp : ψ.IsPrimitive) (nz : (2:K) ≠ 0)
    {T : Finset D} {f : Pattern L → K} (h : Matching (signs L) T f) :
    Rect (fun i j => mono (signs (K := K) L) T (pattern L i j) = 1)
      (fun i j => f (pattern L i j)) (32^(T.card/2) * ∏ x ∈ T, charge L x) := by
  induction h with
  | empty =>
    simpa [mono] using Rect.one (P := fun _ _ : D → Letter => True) (fun _ => (1:K)) (fun _ => 1) (by simp)
  | @pair x y T f h hx hy ne ih =>
    have hs : x ∉ insert y T := by simp [hx,ne]
    refine ((sign_pair L ψ hp nz x y).mul ih ?_).mono ?_
    · intro i j h₁ h₂
      unfold mono at *
      rw [prod_insert hs,prod_insert hy,h₂,mul_one,h₁]
    · rw [prod_insert hs,prod_insert hy,card_insert_of_notMem hs,card_insert_of_notMem hy,
        show (T.card + 1+1)/2 = T.card/2+1 by omega,pow_succ]
      exact le_of_eq (by ring)

variable {h k : ℕ}

theorem negative_root (nz : (2:K) ≠ 0) : IsPrimitiveRoot (-1:K) 2 :=
  IsPrimitiveRoot.neg_one (ringChar K) (fun e => nz (by
    simpa [e] using (CharP.cast_eq_zero K (ringChar K))))

theorem sign_cut (nz : (2:K) ≠ 0) (hk : k = 2*h+1) (L : Finset (Fin k)) (ne : L ≠ univ) :
    Rect (fun i j : Words k Letter => ((agree L i j).card : ZMod 2) = 0)
      (fun i j => parity K k h (agree L i j).card) (32^h*16^L.card) := by
  have root := negative_root nz
  let ψ := AddChar.zmodChar 2 root.pow_eq_one
  have hp : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 2 root
  obtain ⟨x,_,hx⟩ := not_subset.mp (show ¬ (univ : Finset (Fin k)) ⊆ L from
    fun e => ne (Subset.antisymm (subset_univ _) e))
  let T := univ.erase x
  have sub : L ⊆ T := by
    intro y hy; exact mem_erase.mpr ⟨fun e => hx (e ▸ hy),mem_univ _⟩
  have size : T.card = 2*h := by simp [T,card_erase_of_mem,hk]
  let ev : (Pattern L → K) →ₗ[K] (Words k Letter → Words k Letter → K) :=
    { toFun := fun f i j => f (pattern L i j), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have he (i j : Words k Letter) : mono (signs (K := K) L) T (pattern L i j) =
      ψ (agree L i j).card := by
    have e : T.filter (fun x => x ∈ agree L i j) = agree L i j := by
      ext y; simp only [mem_filter]; exact and_iff_right_of_imp fun hy => sub (mem_filter.mp hy).1
    unfold mono signs pm pattern
    rw [← prod_filter,e,prod_const]
    exact (AddChar.zmodChar_apply' root.pow_eq_one _).symm
  have eq : (∏ y ∈ T, charge L y) = 8^L.card := by
    unfold charge
    rw [← prod_filter,show T.filter (fun y => y ∈ L) = L by
      ext y; rw [mem_filter]; exact and_iff_right_of_imp (@sub y),prod_const]
  have cut := Rect.span ev (middle_span (signs (K := K) L) nz T h size)
    (P := fun i j => ((agree L i j).card : ZMod 2) = 0) (c := 32^h * 8^L.card) (by
      intro f hf
      have m := match_price L ψ hp nz (show Matching _ _ _ from hf)
      rw [eq,size,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at m
      exact m.weaken fun i j e => (hp.zmod_char_eq_one_iff _ _).mp ((he i j).symm.trans e)) (by positivity)
  refine ((cut.scale ((-1:K)^h)).mono ?_).cong ?_
  · rw [Module.finrank_pi,Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_left_comm,← mul_pow]; norm_num
  · intro i j
    exact (parity_cancel (K := K) (agree L i j) x (fun e => hx (mem_filter.mp e).1)).symm

end PureWords.Gap
end
