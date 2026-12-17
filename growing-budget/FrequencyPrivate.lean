module
public import FrequencyLayout

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset Real
open scoped Classical

/-- Average the private residue of each retained factor. The other
factors have total mass at most M in every residue fiber. -/
theorem private_axis {X I : Type} [Fintype I] {P : ℕ} (s : Finset X) (q : I → ℕ)
    (k : X → I → ℕ) (u : X → I → ℚ) (g : ℚ → ℝ) (F : X → ℝ) (c M : ℝ)
    (hg : ∀ y, 0 ≤ g y) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hP : ∀ i, q i ≤ P) (hk : ∀ x ∈ s, ∀ i, k x i < q i)
    (hshift : ∀ x ∈ s, ∀ y ∈ s, ∀ i,
      u x i - (k x i:ℚ) / q i = u y i - (k y i:ℚ) / q i)
    (hmean : ∀ i, ∀ v : ℚ, (∑ a ∈ range (q i), g (a / (q i:ℚ) + v)) ≤ q i * c)
    (hf : ∀ z : I → ℕ, ∑ x ∈ s with k x = z, F x ≤ M) :
    (∑ x ∈ s, (∏ i, g (u x i)) * F x) ≤ (P*c)^Fintype.card I * M := by
  rcases s.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · rw [sum_empty]; positivity
  let W := fun i a => g ((a:ℕ) / (q i:ℚ) + (u y i - (k y i:ℚ)/q i))
  let D := fun i => range (q i)
  have hkm (x) (hx : x ∈ s) : k x ∈ Fintype.piFinset D :=
    Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (hk x hx i))
  rw [← sum_fiberwise_of_maps_to hkm]
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset D, (∏ i, W i (z i))*M := by
      apply sum_le_sum; intro z _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf z) (prod_nonneg fun i _ => hg _))
      rw [mul_sum]; apply sum_le_sum; intro x hx
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      apply le_of_eq; congr 1; apply prod_congr rfl; intro i _
      unfold W; rw [← hshift x hx' y hy i,add_sub_cancel]
    _ ≤ _ := by
      rw [← sum_mul,← prod_univ_sum,← card_univ,← prod_const]
      apply mul_le_mul_of_nonneg_right _ hM
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hg _)
        fun i _ => (hmean i _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP i) hc)

theorem keep_factors {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (r : J → I) (hr : Function.Injective r) :
    (∏ i, f i) ≤ ∏ j, f (r j) := by
  let T := univ.image r
  rw [← prod_image hr.injOn]
  have e : (∏ i ∈ T, f i) = ∏ i, if i ∈ T then f i else 1 := by rw [← prod_filter]; simp
  rw [e]
  apply prod_le_prod₀ (fun i _ => h0 _); intro i _; split; exact le_rfl; exact h1 _

namespace Layout
variable {Q : Finset ℕ} {t h P : ℕ} {q : Loc t h → ℕ} (L : Layout q)

def ax (r : ↥L.A) := (r.val,false)
def bx (j : ↥L.B) := (L.key j,false)

def used := univ.image L.ax ∪ univ.image L.bx
def rest := (univ \ piv L.rep) \ L.used

theorem ax_inj : Function.Injective L.ax := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
theorem bx_inj : Function.Injective L.bx := by
  intro j k he
  have h : (L.key j).1 = (L.key k).1 := congrArg (fun i : Loc t h => i.1.1) he
  rw [L.loc,L.loc] at h; exact Subtype.ext h

theorem rest_size : L.rest.card + (L.A.card + L.B.card) = 4*t*h - (piv L.rep).card := by
  have he : Disjoint (univ.image L.ax) (univ.image L.bx) := by
    rw [disjoint_left]; intro i hi h'
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,he⟩ := mem_image.mp h'
    have h : (L.key j).1 = r.val.1 := congrArg (fun i : Loc t h => i.1.1) he
    exact L.sep _ r.property (h ▸ (L.loc j).symm ▸ j.property)
  have hu : L.used.card = L.A.card + L.B.card := by
    unfold used; rw [card_union_of_disjoint he,card_image_of_injective _ L.ax_inj,
      card_image_of_injective _ L.bx_inj,card_univ,card_univ,Fintype.card_coe,Fintype.card_coe]
  have hs : L.used ⊆ univ \ piv L.rep := by
    intro i hi; refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hi; exact L.freeA _ r.property _
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact L.freeB j
  rw [← hu,rest,card_sdiff_add_card_eq_card hs,card_sdiff_of_subset (subset_univ _),card_univ,card_loc]

def kode (x : Loc t h → Freq Q) (i : ↥L.rest) := numOf (x i.val)
def ak (x : Loc t h → Freq Q) (i : ↥L.A) := numOf (x (L.ax i))
def bk (x : Loc t h → Freq Q) (i : ↥L.B) := numOf (x (L.bx i))

variable {x y : Loc t h → Freq Q}

theorem a_shift (hx : assign x = q) (hy : assign y = q) (he : L.kode x = L.kode y) (i : ↥L.A) :
    rowSum x i.val - (L.ak x i:ℚ)/q (L.ax i) = rowSum y i.val - (L.ak y i:ℚ)/q (L.ax i) := by
  have hi : (i.val,true) ∈ L.rest := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,L.freeA _ i.property _⟩,by simp [used,ax,bx]⟩
  have hw : x (i.val,true) = y (i.val,true) := freq_ext (congrFun (hx.trans hy.symm) _)
    (congrFun he ⟨_,hi⟩)
  have ef (z : Loc t h → Freq Q) (hz : assign z = q) :
      (L.ak z i:ℚ)/q (L.ax i) = freq (z (i.val,false)) := by rw [← congrFun hz (L.ax i)]; rfl
  rw [ef x hx,ef y hy,rowSum,rowSum,hw]; ring

theorem agree_nonkey (he : L.kode x = L.kode y) (ha : L.ak x = L.ak y)
    (i : Loc t h) (hi : i ∉ piv L.rep) (hn : ∀ j, L.bx j ≠ i) : numOf (x i) = numOf (y i) := by
  by_cases hu : i ∈ L.used
  · rcases mem_union.mp hu with hu|hu
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hu; exact congrFun ha r
    · obtain ⟨r,_,hr⟩ := mem_image.mp hu; exact (hn r hr).elim
  · exact congrFun he ⟨i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,hu⟩⟩

theorem recover (hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) (hx : assign x = q) (hy : assign y = q)
    (hd : delta x = delta y) (he : L.kode x = L.kode y) (ha : L.ak x = L.ak y)
    (hb : L.bk x = L.bk y) : x = y := by
  apply recover_num hp (show Rep (assign x) L.rep by rw [hx]; exact L.spec) hd (hx.trans hy.symm)
  intro i hi
  by_cases hkey : ∃ j, L.bx j = i
  · obtain ⟨j,rfl⟩ := hkey; exact congrFun hb j
  · exact L.agree_nonkey he ha i hi (not_exists.mp hkey)

/-- All entries in a retained column but its designated free residue
are determined by the other free residues. This includes solved pivots. -/
theorem false_fixed (hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) (hx : assign x = q) (hy : assign y = q)
    (hd : delta x = delta y) (he : L.kode x = L.kode y) (ha : L.ak x = L.ak y)
    (u : Row t h) (hu : ∀ j, L.bx j ≠ (u,false)) : x (u,false) = y (u,false) := by
  have eq := hx.trans hy.symm
  by_cases hi : (u,false) ∈ piv L.rep
  · refine solve_pivot hp hd (congrFun eq) _ ?_
    intro i hne hg
    have hm : q i = q (u,false) := by rw [← hx]; exact hg
    have hn : i ∉ piv L.rep := fun h => hne (L.spec.same_head h hi hm)
    refine freq_ext (congrFun eq _) (L.agree_nonkey he ha i hn ?_)
    rintro j rfl
    have ej := (L.only j _).mp hm.symm
    exact hu j (Prod.ext ej.symm rfl)
  · exact freq_ext (congrFun eq _) (L.agree_nonkey he ha _ hi hu)

theorem b_shift (hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) (hx : assign x = q) (hy : assign y = q)
    (hd : delta x = delta y) (he : L.kode x = L.kode y) (ha : L.ak x = L.ak y) (j : ↥L.B) :
    colSum x (j.val,false) - (L.bk x j:ℚ)/q (L.bx j) =
      colSum y (j.val,false) - (L.bk y j:ℚ)/q (L.bx j) := by
  let k := (L.key j).2
  have ef (z : Loc t h → Freq Q) (hz : assign z = q) :
      (L.bk z j:ℚ)/q (L.bx j) = freq (z ((j.val,k),false)) := by
    rw [← congrFun hz (L.bx j)]; change freq (z (L.key j,false)) = _
    rw [← L.loc j]
  rw [ef x hx,ef y hy,colSum,colSum,← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ (fun r => freq (y ((j.val,r),false))) (mem_univ k),add_sub_cancel_left,add_sub_cancel_left]
  apply sum_congr rfl; intro r hr
  congr 1; apply L.false_fixed hp hx hy hd he ha
  intro l hel
  have h1 : (L.key l).1 = j.val := congrArg (fun i : Loc t h => i.1.1) hel
  rw [L.loc] at h1
  obtain rfl : l = j := Subtype.ext h1
  exact (mem_erase.mp hr).1 (congrArg (fun i : Loc t h => i.1.2) hel).symm

#print axioms b_shift
#print axioms recover
end Layout
end GrowingBudget.FreqModel
