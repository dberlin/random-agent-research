module
public import DepthProofKernel

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] {τ : ℝ} {t : κ → ℝ}

theorem masked_mass (t : κ → ℝ) (y : κ → Bool) (s : Finset κ) :
    mass (prior t) (fun z => ∀ j, j ∉ s → z j = y j) =
      ∏ j, (if j ∈ s then 1 else coin (t j) (y j)) := by
  unfold mass prior
  simp only [ind_all]
  rw [factor _ (fun j b => ind (j ∉ s → b = y j))]
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ s
  · simp [h,coin]
  · simp [h,ind,mul_ite]

theorem fiber_mass {r : ℕ} (h : Small τ) (ht : Sparse τ t) (hl : ∀ j, t j ≤ τ)
    (hr : r*τ ≤ 1/2) (y : κ → Bool) (s : Finset κ) (hs : s.card ≤ r)
    (hy : ∀ j ∈ s, y j = false) :
    mass (prior t) (fun z => ∀ j, j ∉ s → z j = y j) ≤ 2 * prior t y := by
  let M := mass (prior t) (fun z => ∀ j, j ∉ s → z j = y j)
  have hM : 0 ≤ M := mass_nonneg (ht.pos h.le) _
  have he : (1-τ)^s.card * M ≤ prior t y := by
    have eq : (1-τ)^s.card = ∏ j : κ, if j ∈ s then 1-τ else 1 := by
      rw [prod_ite_mem,univ_inter,prod_const]
    unfold M
    rw [eq,masked_mass,← prod_mul_distrib]
    have hpos (j : κ) := coin_pos (ht.low j) (ht.le h.le j) (y j)
    apply prod_le_prod₀
    · intro j _; by_cases hj : j ∈ s <;> simp [hj,hpos,sub_nonneg.mpr h.le]
    · intro j _; by_cases hj : j ∈ s
      · simp [hj,hy j hj,coin]; linarith [hl j]
      · simp [hj]
  have hsτ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s.card:ℝ) ≤ r) h.lo.le).trans hr
  have hb : 1/2 ≤ (1-τ)^s.card := by
    rw [sub_eq_add_neg]; exact le_trans (by linarith) (one_add_mul_le_pow (by linarith [h.hi]) _)
  linarith only [he,mul_le_mul_of_nonneg_right hb hM]

theorem kernel_charge {r : ℕ} (h : Small τ) (ht : Sparse τ t) (hr : r*τ ≤ 1/2)
    (C : Term ι κ) (hc : C.sites.card ≤ r) (i : ι) (v : Cell κ) :
    mass (kernel τ t) (fun s => C.ready i s ∧ C.settle i s = v) ≤ 2*τ^2 * kernel τ t v := by
  have hn := mul_nonneg (show 0 ≤ 2*τ^2 by positivity) (kernel_pos h ht v)
  rcases v with ⟨y,_|_⟩
  · let q := rate τ t
    let A := fun z => C.ready i (z,true) ∧ C.settle i (z,true) = (y,false)
    have he : mass (kernel τ t) (fun s => C.ready i s ∧ C.settle i s = (y,false)) ≤
        q * mass (prior t) A := by
      unfold mass
      rw [Fintype.sum_prod_type,mul_sum]
      apply sum_le_sum
      intro z _
      rw [Fintype.sum_bool,ind_no (show ¬(C.ready i (z,false) ∧ C.settle i (z,false) = (y,false))
        from fun h' => by have := h'.1.1; contradiction),mul_zero,add_zero,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (ind_pos (A z))
      simp only [kernel,ite_true]
      split
      · exact mul_nonneg (rate_bounds h ht).1 (ht.pos h.le _)
      · exact le_rfl
    by_cases hq : q = 0
    · rw [hq,zero_mul] at he; exact he.trans hn
    have hl (j : κ) : t j ≤ τ := by
      rcases ht.high j with hj|hj
      · exact hj
      · have hz : rare t = 0 := by rw [rare_eq]; exact prod_eq_zero (mem_univ j) (by simp [hj])
        exact False.elim (hq (by simp [q,rate,hz]))
    let S := univ.filter (fun j : κ => (i,j) ∈ C.sites ∧ y j = false)
    have hs : S.card ≤ r := by
      refine le_trans (card_le_card_of_injOn (s := S) (t := C.sites) (fun j => (i,j)) ?_ ?_) hc
      · exact fun j hj => (mem_filter.mp hj).2.1
      · exact fun _ _ _ _ e => (Prod.mk.inj e).2
    have ha : mass (prior t) A ≤ 2 * prior t y := by
      refine (mass_mono (ht.pos h.le) ?_).trans (fiber_mass h ht hl hr y S hs
        (fun j hj => (mem_filter.mp hj).2.2))
      rintro z ⟨hd,he⟩ j hj
      have eq := congrFun (congrArg Prod.fst he) j
      simp only [Term.settle] at eq
      by_cases h' : (i,j) ∈ C.sites
      · rw [ite_eq_left h'] at eq
        have hy : y j = true := Bool.eq_true_of_not_eq_false (fun hh => hj (mem_filter.mpr ⟨mem_univ _,h',hh⟩))
        exact (hd.2 j h' (eq.trans hy)).trans hy.symm
      · rwa [ite_eq_right h'] at eq
    have hq' := rate_bounds h ht
    refine he.trans ((mul_le_mul_of_nonneg_left ha hq'.1).trans ?_)
    calc
      _ ≤ τ^3*(2*prior t y) := mul_le_mul_of_nonneg_right hq'.2.1 (by have := ht.pos h.le y; positivity)
      _ = 2*τ^2*(τ*prior t y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (fixed_floor h ht _) (by positivity)
  · have he (s : Cell κ) : C.settle i s ≠ (y,true) := by intro e; have := congrArg Prod.snd e; contradiction
    simpa [mass,he] using hn

theorem kernel_switchable {r : ℕ} [Fintype ι] (h : Small τ) {t : ι → κ → ℝ}
    (ht : ∀ i, Sparse τ (t i)) (hr : r*τ ≤ 1/2) :
    Switchable (fun i => kernel τ (t i)) r (2*τ^2) :=
  fun C hc i v => kernel_charge h (ht i) hr C hc i v

#print axioms kernel_switchable
end Oracle.PH.Depth
end
