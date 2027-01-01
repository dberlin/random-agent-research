module

public import FaceSelectorNumbers

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Four
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The actual negative Gram on samples, including collisions. -/
def sampleEntry (i j : ι) := if i = j then (-1:ℝ) else F.x i j

def rawFour (i j k l : ι) := F.x i j + F.x i k + F.x j k + F.x i l + F.x j l + F.x k l

lemma sample_row (i j k : ι) (hij : i ≠ j) :
    (∑ l ∈ ({i,j} : Finset ι)ᶜ, F.w l * F.sampleEntry k l) =
      -(F.w i * F.sampleEntry k i + F.w j * F.sampleEntry k j) := by
  have h : ∑ l, F.w l * F.sampleEntry k l = 0 := by
    rw [← sum_erase_add _ _ (mem_univ k)]
    have he : (∑ l ∈ univ.erase k, F.w l * F.sampleEntry k l) = F.w k := by
      refine Eq.trans ?_ (F.dependence k)
      exact sum_congr rfl fun l hl => by rw [sampleEntry, ite_eq_right (ne_of_mem_erase hl).symm]
    rw [he]
    simp [sampleEntry]
  rw [cut,h,sum_insert (by simp [hij]),sum_singleton,zero_sub]

/-- Independent outside samples have a known joint mean. The hypothesis
only bounds the six-edge sums at *distinct* indices. -/
theorem sample_four {i j : ι} (hij : i ≠ j) (hm : F.M ≤ 6.16*s n) (hs : s n ≤ 0.04)
    (hc : ∀ i j k l : ι, i ≠ j → k ≠ i → k ≠ j → l ∉ ({i,j,k} : Finset ι) →
      F.rawFour i j k l ≤ cap (s n)) :
    let r := F.w i + F.w j
    let x := F.x i j
    x*(1-r)^2+2*r*(1-x)*(1-r)-(F.w i^2+F.w j^2-2*F.w i*F.w j*x) ≤ cap (s n)*(1-r)^2 := by
  let I := ({i,j} : Finset ι)ᶜ
  let r := F.w i + F.w j
  let x := F.x i j
  let f (k : ι) := F.sampleEntry i k + F.sampleEntry j k
  have hw : ∑ k ∈ I, F.w k = 1-r := by
    unfold I r
    rw [cut,F.mass,sum_insert (by simp [hij]),sum_singleton]
  have hu (k : ι) (hk : k ∈ I) (l : ι) (hl : l ∈ I) :
      x + f k + f l + F.sampleEntry k l ≤ cap (s n) := by
    simp only [I,mem_compl,mem_insert,mem_singleton,not_or] at hk hl
    unfold f x
    by_cases h : k = l
    · subst l
      simp only [sampleEntry,ite_eq_right (Ne.symm hk.1),ite_eq_right (Ne.symm hk.2),ite_true]
      unfold cap
      have hx : F.x i j ≤ F.M := edge_le F.x hij
      have hy : F.x i k ≤ F.M := edge_le F.x (Ne.symm hk.1)
      have hz : F.x j k ≤ F.M := edge_le F.x (Ne.symm hk.2)
      linarith only [hx,hy,hz,hm,hs]
    · simp only [sampleEntry,ite_eq_right (Ne.symm hk.1),ite_eq_right (Ne.symm hk.2),
        ite_eq_right (Ne.symm hl.1),ite_eq_right (Ne.symm hl.2),ite_eq_right h]
      have h₁ := hc i j k l hij hk.1 hk.2 (by simp [hl.1,hl.2,Ne.symm h])
      unfold rawFour at h₁
      linarith only [h₁]
  have h₁ : (∑ k ∈ I, F.w k * F.sampleEntry i k) = F.w i - F.w j*x := by
    rw [F.sample_row i j i hij]
    simp [sampleEntry,hij,x,sub_eq_add_neg,add_comm]
  have h₂ : (∑ k ∈ I, F.w k * F.sampleEntry j k) = F.w j - F.w i*x := by
    rw [F.sample_row i j j hij]
    simp only [sampleEntry,ite_eq_right hij.symm,ite_true,F.symm j i]
    unfold x
    ring
  have hf : (∑ k ∈ I, F.w k * f k) = r*(1-x) := by
    unfold f r
    simp only [mul_add,sum_add_distrib,h₁,h₂]
    ring
  have hsym (k l : ι) : F.sampleEntry k l = F.sampleEntry l k := by
    simp only [sampleEntry,F.symm k l,eq_comm (a := k) (b := l)]
  have hpair : (∑ k ∈ I, F.w k * ∑ l ∈ I, F.w l * F.sampleEntry k l) =
      -(F.w i^2+F.w j^2-2*F.w i*F.w j*x) := by
    have he (k : ι) : F.w k * (∑ l ∈ I, F.w l * F.sampleEntry k l) =
        -(F.w i * (F.w k * F.sampleEntry i k) + F.w j * (F.w k * F.sampleEntry j k)) := by
      rw [F.sample_row i j k hij,hsym k i,hsym k j]
      ring
    simp only [he,sum_neg_distrib,sum_add_distrib,← mul_sum,h₁,h₂]
    ring
  have hinner (k : ι) (hk : k ∈ I) :
      (x+f k)*(1-r) + r*(1-x) + (∑ l ∈ I, F.w l * F.sampleEntry k l) ≤
        cap (s n)*(1-r) := by
    have h := sum_le_sum (s := I) fun l hl =>
      mul_le_mul_of_nonneg_left (hu k hk l hl) (F.pos l).le
    simp only [mul_add,sum_add_distrib,← sum_mul,hw,hf] at h
    linarith only [h]
  have ho := sum_le_sum (s := I) fun k hk => mul_le_mul_of_nonneg_left (hinner k hk) (F.pos k).le
  have hterm (k : ι) : F.w k * ((x+f k)*(1-r)) =
      F.w k * (x*(1-r)) + F.w k * f k * (1-r) := by ring
  simp only [mul_add,hterm,sum_add_distrib,← sum_mul,hw,hf,hpair] at ho
  change x*(1-r)^2+2*r*(1-x)*(1-r)-(F.w i^2+F.w j^2-2*F.w i*F.w j*x) ≤ cap (s n)*(1-r)^2
  linarith only [ho]

theorem pair_budget_of_cap (hN : 26 ≤ n+2) (hm : F.M ≤ 6.16*s n)
    (hc : ∀ i j k l : ι, i ≠ j → k ≠ i → k ≠ j → l ∉ ({i,j,k} : Finset ι) →
      F.rawFour i j k l ≤ cap (s n)) : F.P (pair ((n:ℝ)+2)) < 0.46 := by
  let v := (n:ℝ)+2
  have hv : 26 ≤ v := by unfold v; exact_mod_cast hN
  have he : 1/(v-1) = s n := by unfold v s; ring
  have hs : s n ≤ 0.04 := by rw [← he,div_le_iff₀ (by linarith : 0 < v-1)]; linarith
  have hw (i : ι) : F.w i ≤ 1/5 := by
    refine (F.weight_bound i).trans ?_
    rw [div_le_iff₀ (by linarith [F.M_pos] : 0 < 1+F.M)]
    linarith
  obtain ⟨i,j,hij,hij'⟩ := edge_attained (fun i j => F.H i j + pair v*(F.y i+F.y j))
  have hx : F.x i j ≤ 1/4 := (edge_le F.x hij).trans (by change F.M ≤ _; linarith)
  have ht := sampled_budget (F.pos i).le (F.pos j).le (hw i) (hw j) hx (F.sample_four hij hm hs hc)
  have hd := budget_discriminant hv
  dsimp only at hd
  rw [he] at hd
  have h := pair_budget (by unfold s; positivity) hs (coeffs hv).1 hx
    (show F.w i+F.w j ≤ 2/5 by linarith [hw i,hw j]) ht hd
  change F.P (pair v) < 0.46
  unfold P
  rw [← hij',H,ite_eq_right hij,F.y_eq,F.y_eq]
  linarith only [h]

end PachSelection.FacetWeights
