module

public import FaceDisphenoid

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B : ArrayOn ι} {i j k l : ι}
variable {x y z d : ℝ}

structure Pattern (A : ArrayOn ι) (i j k l : ι) (x y z : ℝ) : Prop where
  symm : ∀ a b, A a b = A b a
  diag : ∀ a, A a a = 1
  ij : A i j = -x
  kl : A k l = -x
  ik : A i k = -y
  jl : A j l = -y
  il : A i l = -z
  jk : A j k = -z

omit [DecidableEq ι] in
lemma Pattern.along (ha : Pattern A i j k l x y z) (hb : Pattern B i j k l (x+d) (y-d) z)
    (t : ℝ) : Pattern (segment A B t) i j k l (x+t*d) (y-t*d) z := by
  constructor
  · intro a b; rw [segment,segment,ha.symm a b,hb.symm a b]
  · intro a; rw [segment,ha.diag,hb.diag]; ring
  · rw [segment,ha.ij,hb.ij]; ring
  · rw [segment,ha.kl,hb.kl]; ring
  · rw [segment,ha.ik,hb.ik]; ring
  · rw [segment,ha.jl,hb.jl]; ring
  · rw [segment,ha.il,hb.il]; ring
  · rw [segment,ha.jk,hb.jk]; ring

/-- Transferring a nonnegative amount from the smaller to the larger
common opposite entry increases the orthant probability. -/
theorem transfer (hP : Plackett ι) (ha : Positive I A) (hb : Positive I B)
    (hA : Pattern A i j k l x y z) (hB : Pattern B i j k l (x+d) (y-d) z)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hl : l ∉ ({i,j,k} : Finset ι))
    (hI : I = {i,j,k,l}) (hxy : y ≤ x) (hd : 0 ≤ d)
    (ht : 0 ≤ x+y+z) (ht' : x+y+z < 1)
    (hx : x+d < 1/2) (hz : z < 1/2) : probability I A ≤ probability I B := by
  have hdiag (a : ι) : A a a = B a a := (hA.diag a).trans (hB.diag a).symm
  obtain ⟨t,htm,he⟩ := plackett_mvt hP ha hb (fun a _ => hdiag a)
  let M := segment A B t
  have hM : Positive I M := positive_segment ha hb htm
  have hp := hA.along hB t
  have hl' := hl
  simp only [mem_insert,mem_singleton,not_or] at hl'
  change l ≠ i ∧ l ≠ j ∧ l ≠ k at hl'
  obtain ⟨hli,hlj,hlk⟩ := hl'
  have hi : i ∈ I := by simp [hI]
  have hj : j ∈ I := by simp [hI]
  have hk : k ∈ I := by simp [hI]
  have hll : l ∈ I := by simp [hI]
  have hc : I.card = 4 := by
    rw [hI,show ({i,j,k,l} : Finset ι) = insert l {i,j,k} by ext; simp; tauto,
      card_insert_of_notMem hl,card_insert_of_notMem (by simp [hij,hki.symm]),
      card_insert_of_notMem (by simp [hkj.symm]),card_singleton]
  have hf := factor_eq hP hM hc hi hj hk hll hij hki.symm hli.symm hkj.symm hlj.symm
    hlk.symm hp.diag hp.ij hp.kl hp.ik hp.jl hp.il hp.jk
  have hf' := factor_eq hP hM hc hk hll hi hj hlk.symm hki hkj hli hlj hij hp.diag hp.kl
    hp.ij ((hp.symm k i).trans hp.ik) ((hp.symm l j).trans hp.jl)
    ((hp.symm k j).trans hp.jk) ((hp.symm l i).trans hp.il)
  have hg := factor_eq hP hM hc hi hk hj hll hki.symm hij hli.symm hkj hlk.symm hlj.symm
    hp.diag hp.ik hp.jl hp.ij hp.kl hp.il ((hp.symm k j).trans hp.jk)
  have hg' := factor_eq hP hM hc hj hll hi hk hlj.symm hij.symm hkj.symm hli hlk hki.symm
    hp.diag hp.jl hp.ik ((hp.symm j i).trans hp.ij) ((hp.symm l k).trans hp.kl)
    hp.jk ((hp.symm l i).trans hp.il)
  have htd := mul_nonneg htm.1.le hd
  have htd' : t*d ≤ d := mul_le_of_le_one_left hd htm.2.le
  have h₁ : 0 < 1-(x+t*d)-(y-t*d)-z := by linarith only [ht']
  have h₂ : 0 < 1-(x+t*d)+(y-t*d)+z := by linarith only [ht,hx,htd']
  have h₃ : 0 < 1+(x+t*d)-(y-t*d)+z := by linarith only [hxy,htd,h₂]
  have h₄ : 0 < 1+(x+t*d)+(y-t*d)-z := by linarith only [ht,hz]
  have ho := rate_order (show y-t*d ≤ x+t*d by linarith only [hxy,htd]) hf.1 hg.1 hf.2.1
    (mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄) h₁ h₄
  have hm := edgeSum_four hij hki hkj hl hI hA.symm hB.symm hp.symm hdiag
  rw [hf.2.2,hf'.2.2,hg.2.2,hg'.2.2,hA.ij,hA.ik,hA.jk,hA.il,hA.jl,hA.kl,
    hB.ij,hB.ik,hB.jk,hB.il,hB.jl,hB.kl] at hm
  have hn : 0 ≤ edgeSum I A B M := by linarith only [hm,mul_le_mul_of_nonneg_left ho hd]
  rw [← he] at hn
  exact le_of_mul_le_mul_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn pi_pos))
    (by positivity : 0 < (2:ℝ)^I.card)

end PachSelection.Orthant.Disphenoid
