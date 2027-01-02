module

public import ChartCompressWitness
public import ChartCompressTerms

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost
open ChartGaussian.Inversion ChartGaussian.TestData ChartGaussian.Envelope Finset
open scoped Classical

variable {n k : ℕ} {R m y : ℝ} {I : Setoid (Slot k) → Enclosure} {f : Pattern → Enclosure}

namespace Compress

lemma nonneg (r : Row k) (hR : 0 ≤ R) (hm : 0 ≤ m) (hy : 0 ≤ y) :
    0 ≤ r.cost n R m y := by
  cases r <;> simp only [Row.cost] <;> positivity

lemma mag_nonneg (I : Setoid (Slot k) → Enclosure) (τ : Setoid (Slot k)) :
    0 ≤ magnitude (coefficient I τ) := by
  have h : (coefficient I τ).lo ≤ (coefficient I τ).hi :=
    sum_le_sum fun _ _ => min_le_max
  exact le_max_iff.mpr ((le_total (coefficient I τ).lo 0).imp neg_nonneg.mpr (·.trans h))

lemma paired_le {t : Table k} {zs : List ℕ} {ws : List Word} (h : paired t ws zs = true)
    (hw : ws ⊆ words (coarse k)) (F : Word → ℝ) (p : Fin t.length → ℝ)
    (he : ∀ w ∈ words (coarse k), Vanishes (setoidOf k w) → F w = 0)
    (hr : ∀ w ∈ words (coarse k), ∀ i : Fin t.length, Matches (setoidOf k w) t[i].1 → F w ≤ p i) :
    (ws.map F).sum ≤ ∑ i : Fin t.length, ((zs.map tag).count i.val : ℝ) * p i := by
  induction ws generalizing zs with
  | nil => cases zs <;> simp_all [paired]
  | cons w ws ih =>
    cases zs with
    | nil => simp [paired] at h
    | cons z zs =>
      rw [paired,Bool.and_eq_true] at h
      have hm := hw List.mem_cons_self
      have hb : F w ≤ ∑ i : Fin t.length, if tag z = i.val then p i else 0 := by
        have h₁ := h.1
        unfold accepts at h₁
        split at h₁
        · next hlt =>
          let j : Fin t.length := ⟨tag z,hlt⟩
          have heq (i : Fin t.length) : tag z = i.val ↔ j = i := Fin.val_inj (a := j) (b := i)
          simp only [heq,sum_ite_eq,mem_univ,ite_true]
          exact hr w hm j (route_sound hm h₁)
        · next hle =>
          have hne (i : Fin t.length) : tag z ≠ i.val := fun e => hle (e.symm ▸ i.isLt)
          simp [hne,he w hm (kills_sound h₁)]
      rw [List.map_cons,List.sum_cons]
      refine (add_le_add hb (ih h.2 (List.subset_of_cons_subset hw))).trans_eq ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hz : tag z = i.val <;> simp [hz,add_mul,add_comm]

lemma by_rows (t : Table k) (j : ℕ) (hn : k*2 ≤ n) (hr : 0 ≤ R) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hc : Compatible n I f) (ht : termCheck t = true) (hv : ∃ zs, census t zs = true) :
    budget n R m y j I ≤ sum n R m y f t := by
  obtain ⟨zs,hz⟩ := hv
  simp only [census,Bool.and_eq_true,decide_eq_true_eq] at hz
  have htop (i j : Slot k) : (⊤ : Setoid (Slot k)) i j ↔
      atN (coarse k) (numbering k i) = atN (coarse k) (numbering k j) := by
    have he (i : Slot k) : atN (coarse k) (numbering k i) = 0 := by
      rw [atN,List.getD,List.getElem?_eq_getElem (numbering k i).isLt]
      simp [coarse]
    rw [he,he]; exact iff_of_true trivial rfl
  let F := fun τ => magnitude (coefficient I τ) * ChartGaussian.Envelope.price n R m y j τ
  let p := fun i : Fin t.length => magnitude (contract f t[i].2.2) * t[i].1.cost n R m y
  have hsum := part_sum (numbering k) ⊤ htop F
  rw [show (univ.filter fun τ : Setoid (Slot k) => τ ≤ ⊤) = univ by simp] at hsum
  unfold budget sum
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ τ, F τ) ≤ _
  rw [← hsum]
  refine (paired_le hz.1 (by exact fun _ h => h) (fun w => F (setoidOf k w)) p ?_ ?_).trans_eq ?_
  · intro w _ h; simp only [F,ChartGaussian.Envelope.price,ite_eq_left h,mul_zero]
  · intro w _ i hi
    have hi' : terms t[i].1 = t[i].2.2 :=
      of_decide_eq_true (List.all_eq_true.mp ht t[i] (List.getElem_mem _))
    have hx := mul_le_mul_of_nonneg_left (price_le_of_matches j hi (nonneg _ hr hm hy (n := n)))
      (mag_nonneg I (setoidOf k w))
    refine hx.trans_eq ?_
    rw [coeff_eq hi hc hn,hi']
  · conv_rhs => rw [← List.ofFn_get t,List.map_ofFn,List.sum_ofFn]
    refine sum_congr rfl fun i _ => ?_
    rw [hz.2 i]; exact (mul_assoc _ _ _).symm

end Compress

open Compress

/-- The five cubic rows account for every nonvanishing six-slot partition. -/
theorem budget3 {I : Setoid (Slot 3) → Enclosure} (hn : 6 ≤ n)
    (hr : 0 ≤ R) (hm : 0 ≤ m) (hy : 0 ≤ y) (hc : Compatible n I f) :
    budget n R m y 1 I ≤ sum n R m y f t3 :=
  by_rows t3 1 hn hr hm hy hc check3 census3

/-- The fifteen quartic rows, with signed refinement sums evaluated before
magnitudes, account for all surviving eight-slot partitions. -/
theorem budget4 {I : Setoid (Slot 4) → Enclosure} (hn : 8 ≤ n)
    (hr : 0 ≤ R) (hm : 0 ≤ m) (hy : 0 ≤ y) (hc : Compatible n I f) :
    budget n R m y 2 I ≤ sum n R m y f t4 :=
  by_rows t4 2 hn hr hm hy hc check4 census4

end SphericalCovering.ChartMiddle.Cost
