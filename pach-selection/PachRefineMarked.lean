module

public import PachRefineDraw
public import PachRefineFallback

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real WithLp Mark
variable {d : ℕ} {κ : Fin d → Type*}

lemma aux_cap {r : ℝ} (rp : 0 < r) {R : Mat d} (cap : (1-r • R).PosSemidef) (x : ℝ) :
    ((exp (-x)/(2*r)) • (1:Mat d) - (exp (-x)/2) • R).PosSemidef := by
  have p := cap.smul (by positivity : 0 ≤ exp (-x)/(2*r))
  rw [smul_sub,smul_smul,show exp (-x)/(2*r)*r = exp (-x)/2 by field_simp] at p
  exact p

lemma marked_cost {x : ℝ} (S : Finset (Fin d)) (small : 2*S.card ≤ d) (less : S.card < d)
    (y : ∀ i, κ i → Vec d) {R : Mat d} (Rpos : R.PosSemidef)
    (Rcap : (1-((d-S.card:ℕ):ℝ) • R).PosSemidef)
    (J : ∀ i, Option (κ i))
    (cost : exp (-3*S.card)*((d-S.card).factorial:ℝ) ≤ mixed (fun i => draw S x R y i (J i))) :
    ∃ I ⊆ S, ∃ v : Fin d → Vec d, (∀ i ∈ I, ∃ j, v i = y i j) ∧
      exp (-3*S.card+x*(S.card-I.card:ℕ)) ≤ (rowGram v I).det := by
  let I := S.filter fun i => (J i).isSome
  let v (i) := (J i).elim 0 (y i)
  have sub : I ⊆ S := filter_subset _ _
  have good (i) (h : i ∈ I) : ∃ j, J i = some j ∧ v i = y i j := by
    have hit := (mem_filter.mp h).2
    cases eq : J i with
    | none => simp [eq] at hit
    | some j => exact ⟨j,rfl,by simp [v,eq]⟩
  refine ⟨I,sub,v,fun i hi => (good i hi).imp fun _ e => e.2,?_⟩
  have price : mixed (fun i => draw S x R y i (J i)) ≤
      exp (-x*(S.card-I.card:ℕ))*((d-S.card).factorial:ℝ)*(rowGram v I).det := by
    refine priced_slots sub small less (fun i => draw_psd S x R y Rpos i (J i)) ?_ ?_ ?_
    · intro i h
      obtain ⟨j,eq,e⟩ := good i h
      simp only [eq,e,draw,ite_eq_left (sub h)]
    · intro i hn
      cases J i <;> simp [draw,hn]
    intro i hi
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hi
    have gone : J i = none := by
      cases eq : J i with
      | none => rfl
      | some j => exact False.elim (miss (mem_filter.mpr ⟨mem,by simp [eq]⟩))
    simp only [gone,draw,ite_eq_left mem]
    exact aux_cap (by exact_mod_cast Nat.sub_pos_of_lt less) Rcap x
  refine le_of_mul_le_mul_left ?_
    (show 0 < exp (-x*(S.card-I.card:ℕ))*((d-S.card).factorial:ℝ) by positivity)
  refine le_trans ?_ (cost.trans price)
  rw [mul_right_comm,← exp_add,show -x*(S.card-I.card:ℕ)+(-3*S.card+x*(S.card-I.card:ℕ)) =
    -3*S.card by ring]

lemma split_price {x : ℝ} (xp : 0 ≤ x) {S I : Finset (Fin d)} {v : Fin d → Vec d}
    (paid : exp (-3*S.card+x*(S.card-I.card:ℕ)) ≤ (rowGram v I).det)
    (unit : ∀ i ∈ I, ‖toLp 2 (v i)‖ ≤ 1) :
    x*(S.card-I.card:ℕ) ≤ 3*S.card ∧ exp (-3*S.card) ≤ (rowGram v I).det := by
  have bound := rowGram_det_le_of_subset (v := v) (empty_subset I) (fun i hi => unit i (mem_sdiff.mp hi).1)
  have one : (rowGram v ∅).det = 1 := Matrix.det_isEmpty
  rw [one] at bound
  refine ⟨?_,(exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg xp (Nat.cast_nonneg _)))).trans paid⟩
  have lim := exp_le_one_iff.mp (paid.trans bound)
  linarith only [lim]

end PachSelection.Refine
