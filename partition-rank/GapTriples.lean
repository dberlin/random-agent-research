module

public import GapPairs

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset Matrix

variable {K : Type*} [Field K] {I D : Type} [Fintype D] [DecidableEq D]
    (ψ : AddChar (ZMod 3) K)

abbrev Tri (D : Type) := D → ZMod 3

def three {G : Type} (a b c : I → G) (i j : I) := paired a c i j ∧ paired b c i j

def frequency (x y z : Tri D) (r : Tri D × Tri D) : K :=
  (1-ψ (r.1 ⬝ᵥ x)) * (1-ψ (r.2 ⬝ᵥ y)) * (1-ψ ((-r.1-r.2) ⬝ᵥ z))

omit [DecidableEq D] in
private theorem term_pair (a b c : I → Tri D) (r : Tri D × Tri D) :
    Rect (three a b c) (fun i j =>
      frequency ψ (a i-a j) (b i-b j) (c i-c j) r +
      frequency ψ (a i-a j) (b i-b j) (c i-c j) (-r)) 27 := by
  let u (i : I) := (r.1 ⬝ᵥ a i,r.2 ⬝ᵥ b i,(-r.1-r.2) ⬝ᵥ c i)
  let v (x : ZMod 3 × ZMod 3 × ZMod 3) (j : I) :=
    let y := x - u j
    (1-ψ y.1) * (1-ψ y.2.1) * (1-ψ y.2.2) +
      (1-ψ (-y.1)) * (1-ψ (-y.2.1)) * (1-ψ (-y.2.2))
  have eq (i j : I) : v (u i) j = frequency ψ (a i-a j) (b i-b j) (c i-c j) r +
      frequency ψ (a i-a j) (b i-b j) (c i-c j) (-r) := by
    simp only [v,u,frequency,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,
      show - -r.1 - -r.2 = -(-r.1-r.2) by abel,neg_dotProduct,dotProduct_sub]
    simp only [neg_sub_neg,neg_sub]
  refine ((Rect.rows u v (P := three a b c) ?_).mono (by norm_num [ZMod.card])).cong eq
  intro i j h
  rw [eq] at h
  have ha : a i ≠ a j := fun e => by simp [frequency,e] at h
  have hb : b i ≠ b j := fun e => by simp [frequency,e] at h
  have hc : c i ≠ c j := fun e => by simp [frequency,e] at h
  exact ⟨iff_of_false ha hc,iff_of_false hb hc⟩

private theorem pair_cost (a b c : I → Tri D) : Rect (three a b c)
    (fun i j => ∑ r, frequency ψ (a i-a j) (b i-b j) (c i-c j) r)
    (27/2 * (Fintype.card (Tri D):ℝ)^2) := by
  let J := Tri D × Tri D
  let e := Fintype.equivFin J
  let S := univ.filter (fun r : J => e r < e (-r))
  have fix (r : J) (h : r = -r) : r = 0 := by
    have aux (x : ZMod 3) (hx : x = -x) : x = 0 := by revert hx; revert x; decide
    exact Prod.ext (funext fun j => aux _ (congrArg (fun v : J => v.1 j) h))
      (funext fun j => aux _ (congrArg (fun v : J => v.2 j) h))
  have disj : Disjoint S (S.image Neg.neg) := by
    rw [disjoint_left]
    intro r hr he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (not_lt_of_ge (mem_filter.mp hv).2.le) (by simpa using (mem_filter.mp hr).2)
  have union : S ∪ S.image Neg.neg = univ.erase 0 := by
    ext r
    simp only [mem_union,mem_erase,mem_univ,and_true]
    constructor
    · rintro (h|h) eq
      · simp [S,eq] at h
      · obtain ⟨v,hv,h⟩ := mem_image.mp h
        have hv0 := neg_eq_zero.mp (h.trans eq)
        simp [S,hv0] at hv
    · intro h
      rcases lt_or_gt_of_ne (show e r ≠ e (-r) from fun he => h (fix r (e.injective he))) with hl|hl
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hl⟩)
      · exact Or.inr (mem_image.mpr ⟨-r,mem_filter.mpr ⟨mem_univ _,by simpa using hl⟩,neg_neg _⟩)
  have le : S.card + S.card ≤ Fintype.card (Tri D) * Fintype.card (Tri D) := by
    have bd := card_le_univ (S ∪ S.image Neg.neg)
    rw [card_union_of_disjoint disj,card_image_of_injective _ neg_injective] at bd
    simpa only [J,Fintype.card_prod] using bd
  have hh := Rect.sum S (fun r i j => frequency ψ (a i-a j) (b i-b j) (c i-c j) r +
    frequency ψ (a i-a j) (b i-b j) (c i-c j) (-r)) (fun _ => 27)
    (fun r _ => term_pair ψ a b c r)
  refine (hh.mono ?_).cong ?_
  · rw [sum_const,nsmul_eq_mul]
    have lr : (S.card:ℝ) + S.card ≤ Fintype.card (Tri D) * (Fintype.card (Tri D):ℝ) := by exact_mod_cast le
    linarith
  intro i j
  rw [sum_add_distrib,← sum_image (f := frequency ψ (a i-a j) (b i-b j) (c i-c j))
    (g := Neg.neg) (neg_injective.injOn),← sum_union disj,union,sum_erase_eq_sub (mem_univ _)]
  simp [frequency,J]

private def wave (x y : Tri D) (r : Tri D × Tri D) := ψ (r.1 ⬝ᵥ x + r.2 ⬝ᵥ y)

omit [DecidableEq D] in
private theorem expand (x y z : Tri D) (r : Tri D × Tri D) :
    frequency ψ x y z r =
      wave ψ 0 0 r - wave ψ x 0 r - wave ψ 0 y r - wave ψ (-z) (-z) r +
      wave ψ x y r + wave ψ (x-z) (-z) r + wave ψ (-z) (y-z) r - wave ψ (x-z) (y-z) r := by
  have h (a b : Tri D) : wave ψ (a-z) (b-z) r =
      wave ψ a b r * ψ ((-r.1-r.2) ⬝ᵥ z) := by
    unfold wave
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotProduct_sub,sub_dotProduct,neg_dotProduct]; abel
  have h0 := h 0 0
  have hx := h x 0
  have hy := h 0 y
  rw [zero_sub] at h0 hx hy
  rw [h0,hx,hy,h]
  simp only [wave,dotProduct_zero,add_zero,zero_add,AddChar.map_zero_eq_one,AddChar.map_add_eq_mul,
    frequency]
  ring

private theorem total (hp : ψ.IsPrimitive) (hn : (Fintype.card (Tri D) : K) = 1) (x y : Tri D) :
    (∑ r, wave ψ x y r) = if x = 0 ∧ y = 0 then 1 else 0 := by
  simp only [wave,Fintype.sum_prod_type,AddChar.map_add_eq_mul,← mul_sum,← sum_mul,
    ortho ψ hp,hn]
  split_ifs <;> simp_all

theorem three_rect (hp : ψ.IsPrimitive) (hn : (Fintype.card (Tri D) : K) = 1)
    (a b c : I → Tri D) :
    Rect (three a b c) (fun i j => if three a b c i j then (1:K) else 0)
      (29/2 * (Fintype.card (Tri D):ℝ)^2) := by
  let u (i : I) := (a i-c i,b i-c i)
  have eq (i j : I) : u i = u j ↔ a i-a j = c i-c j ∧ b i-b j = c i-c j := by
    simp only [u,Prod.mk.injEq,sub_eq_sub_iff_add_eq_add]
    simp only [add_comm]
  have corr := Rect.rows u (fun x j => bit (K := K) x (u j)) (P := three a b c) (by
    intro i j ne
    have e : u i = u j := by by_contra h; simp [bit,h] at ne
    obtain ⟨ha,hb⟩ := (eq i j).mp e
    unfold three paired
    rw [← sub_eq_zero (a := a i),← sub_eq_zero (a := b i),← sub_eq_zero (a := c i),ha,hb]
    simp)
  refine (((pair_cost ψ a b c).add corr).mono ?_).cong ?_
  · rw [Fintype.card_prod,Nat.cast_mul]; linarith
  intro i j
  simp only [expand,sum_add_distrib,sum_sub_distrib,total ψ hp hn,bit,eq,neg_eq_zero,
    sub_eq_zero,true_and,and_true,and_self,↓reduceIte,sub_add_cancel,three,paired]
  by_cases ha : a i = a j <;> by_cases hb : b i = b j <;> by_cases hc : c i = c j <;>
    simp [ha,hb,hc,sub_eq_zero]

end PureWords.Gap
end
