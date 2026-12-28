module

public import PowerAlignRepair

/-! Delete one original coordinate of one active axis for all members at
once. Lift the projected common basis and keep the removed coordinate as
a literal basis vector. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags

section Axis
universe u
variable {A : Type u} {F : Type*} [Field F]

private def Rest : Option A → Type u
  | none => A
  | some x => {y : A // y ≠ x}

private instance [Fintype A] (p : Option A) : Fintype (Rest p) := by
  cases p with
  | none => exact inferInstanceAs (Fintype A)
  | some x => exact inferInstanceAs (Fintype {y : A // y ≠ x})

private def incl : (p : Option A) → Rest p → A
  | none => id
  | some _ => Subtype.val

private theorem avoids (p : Option A) (y : Rest p) : p ≠ some (incl p y) := by
  cases p with
  | none => simp
  | some _ => exact fun he => y.property (Option.some.inj he).symm

private theorem onto (p : Option A) (y : A) (h : p ≠ some y) : ∃ z, incl p z = y := by
  cases p with
  | none => exact ⟨y,rfl⟩
  | some x => exact ⟨⟨y,fun e => h (congrArg some e.symm)⟩,rfl⟩

private theorem lift_one [Fintype A] (p : Option A) (s : ℝ) (hs : 0 < s)
    (a : Basis A F (A → F)) (w : A → ℝ) (hw : ∀ y, 0 ≤ w y) (d : ℝ)
    (hd : ∀ x, p = some x → CoordLevel a w x d)
    (b : Basis (Rest p) F (Rest p → F)) (u v : Rest p → ℝ) (hv : ∀ y, 0 ≤ v y)
    (hb : Transport (LinearMap.funLeft F F (incl p) ∘ a) w b u) :
    ∃ (c : Basis A F (A → F)) (z r : A → ℝ), Transport a w c z ∧ 0 ≤ r ∧
      (∀ x, p = some x → z x = d ∧ r x = 0) ∧
      (∀ f y, b.repr (LinearMap.funLeft F F (incl p) f) y = c.repr f (incl p y)) ∧
      (∀ y, r (incl p y) = v y) ∧ (∑ x, (r x)^s) = ∑ y, (v y)^s := by
  cases p with
  | none => exact ⟨b,u,v,hb,hv,by simp,fun _ _ => rfl,fun _ => rfl,rfl⟩
  | some x =>
    obtain ⟨c,hc,hx,hp⟩ := (hd x rfl).lift hw (b:=b) (u:=u) hb
    refine ⟨c,insertCoord x d u,insertCoord x 0 v,hc,?_,?_,repr_deleteCoord hx hp,
      fun y => insertCoord_val x 0 v y,?_⟩
    · intro y
      change 0 ≤ insertCoord x 0 v y
      unfold insertCoord
      split
      · exact le_rfl
      · exact hv _
    · rintro y eq
      rw [← Option.some.inj eq]
      exact ⟨insertCoord_self ..,insertCoord_self ..⟩
    exact (sum_insertCoord x 0 v (fun t => t^s)).trans (by rw [Real.zero_rpow hs.ne',zero_add]; rfl)

end Axis

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s : ℝ} {ρ : I → ℝ} {a : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w : ∀ i, X i → ℝ}

/-- One deleted coordinate works for every quotient competitor. In the common lifted
basis the competitor covers all surviving coefficients and costs no more than downstairs. -/
theorem Optimum.coordinate_lift (opt : Optimum s ρ T a w) (hs : 1 < s)
    (hr : ∀ k, 0 < ρ k) (i : I) [Nonempty (X i)] :
    ∃ x : X i, ∀ (b : ∀ k, Basis (Retained i x k) F (Retained i x k → F)) v,
      Simultaneous b (fun r => deleteTable (T r) i x) v →
      ∃ (c : ∀ k, Basis (X k) F (X k → F)) (z y : ∀ k, X k → ℝ),
        (∀ k, Transport (a k) (w k) (c k) (z k)) ∧ (∀ k, 0 ≤ y k) ∧ y i x = 0 ∧
        ρ i * (z i x)^(s-1) ≤ pathEnergy s ρ w / Fintype.card (X i) ∧
        (∀ r e, coeff c (T r) e ≠ 0 → e i ≠ x → 1 ≤ ∑ k, y k (e k)) ∧
        pathEnergy s ρ y ≤ pathEnergy s ρ v := by
  have sp : 0 < s := by linarith
  obtain ⟨x,d,hd,hle⟩ := opt.small_level hs (fun k => (hr k).le) i
  refine ⟨x,fun b v hv => ?_⟩
  let p := cut i x
  have pi : p i = some x := Function.update_self _ _ _
  have level (k : I) (y : X k) (hy : p k = some y) : CoordLevel (a k) (w k) y d := by
    by_cases h : k = i
    · subst k; rw [← Option.some.inj (pi.symm.trans hy)]; exact hd
    simp [p,cut,Function.update_of_ne h] at hy
  let f (k : I) := incl (p k)
  let g (k : I) (y : Rest (p k)) : Retained i x k := ⟨f k y,avoids _ y⟩
  let L := fun k => LinearMap.funLeft F F (f k)
  let G := fun k => LinearMap.funLeft F F (g k)
  have eq (r : R) : act G (deleteTable (T r) i x) = act L (T r) := by
    unfold G L; rw [act_funLeft,act_funLeft]; rfl
  choose b' u v' hu hv' using fun k => exists_common_transport (Pi.basisFun F (Rest (p k)))
    (L k ∘ a k) (w k) (G k ∘ b k) (v k)
  choose c z y hz nn atx repr surv energy using fun k =>
    lift_one (p k) s sp (a k) (w k) (opt.cover.1 k) d (level k) (b' k) (u k) (v' k)
      (hv' k).nonneg (hu k)
  have avoid (r : R) (e : ∀ k, X k) (he : coeff c (T r) e ≠ 0) (ne : e i ≠ x) :
      1 ≤ ∑ k, y k (e k) := by
    have h (k : I) : p k ≠ some (e k) := by
      by_cases hki : k = i
      · subst k; exact fun e => ne (Option.some.inj (e.symm.trans pi))
      simp [p,cut,Function.update_of_ne hki]
    choose j hj using fun k => onto (p k) (e k) (h k)
    have full : (fun k => f k (j k)) = e := funext hj
    have hcov : Covers b' (act G (deleteTable (T r) i x)) v' 1 := (hv.covers r).transport hv'
    rw [eq] at hcov
    have mem := hcov.2 j (by unfold L; rw [coeff_restrict c b' f _ repr,full]; exact he)
    exact mem.trans_eq (sum_congr rfl fun k _ => (surv k (j k)).symm.trans (congrArg (y k) (hj k)))
  have cost : pathEnergy s ρ y ≤ pathEnergy s ρ v := by
    refine sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,energy]
    apply mul_le_mul_of_nonneg_left _ (hr k).le
    apply ((hv' k).sum_le (hv.1 k) (fun z => z^s) (Real.zero_rpow sp.ne')
      (fun _ hx => Real.rpow_nonneg hx.le _)).trans
    exact sum_le_sum_of_subset_of_nonneg (fun j _ => mem_univ j)
      (fun j _ _ => Real.rpow_nonneg (hv.1 k j) _)
  exact ⟨c, z, y, hz, nn, (atx i x pi).2, by rw [(atx i x pi).1]; exact hle, avoid, cost⟩

/-- A single choice of original coordinate works against every competing
basis and simultaneous cover on the smaller family. -/
theorem Optimum.coordinate_deletion (opt : Optimum s ρ T a w) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ k, 0 < ρ k) (i : I) [Nonempty (X i)] :
    let M := pathEnergy s ρ w
    let p := M/Fintype.card (X i)
    ∃ x : X i, ∀ (b : ∀ k, Basis (Retained i x k) F (Retained i x k → F)) v,
      Simultaneous b (fun r => deleteTable (T r) i x) v →
      M-pathEnergy s ρ v ≤ min p (lossScale s ρ*p^2) := by
  have sp : 0 < s := by linarith
  obtain ⟨x, lift⟩ := opt.coordinate_lift hs hr i
  refine ⟨x, fun b v hv => ?_⟩
  obtain ⟨c, z, y, hz, nn, yx, hle, avoid, cost⟩ := lift b v hv
  have loss := (opt.changeBasis sp hz).aligned_loss hs hs' hr nn i x yx avoid
  dsimp only at loss
  rw [change_energy sp ρ opt.cover.1 hz] at loss
  have nonneg := mul_nonneg (hr i).le (Real.rpow_nonneg ((opt.changeBasis sp hz).cover.1 i x) (s-1))
  exact (sub_le_sub_left cost _).trans (loss.trans (min_le_min hle
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg hle 2) (lossScale_nonneg hs hr))))

/-- Attainment on both sides, for the actual coordinate restriction. -/
theorem Optimum.deleted_minimum (opt : Optimum s ρ T a w) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ k, 0 < ρ k) (i : I) [Nonempty (X i)] :
    let M := pathEnergy s ρ w
    let p := M/Fintype.card (X i)
    ∃ x : X i, ∃ b v, Optimum s ρ (fun r => deleteTable (T r) i x) b v ∧
      M-pathEnergy s ρ v ≤ min p (lossScale s ρ*p^2) := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨x,loss⟩ := opt.coordinate_deletion hs hs' hr i
  obtain ⟨b,v,hv,_⟩ := exists_optimum hs (fun k => (hr k).le) (fun r => deleteTable (T r) i x)
  exact ⟨x,b,v,hv,loss b v hv.cover⟩

#print axioms Optimum.coordinate_lift
#check Optimum.coordinate_deletion
#print axioms Optimum.coordinate_deletion
#check Optimum.deleted_minimum
#print axioms Optimum.deleted_minimum
end SliceCore.TensorTransport.Power
