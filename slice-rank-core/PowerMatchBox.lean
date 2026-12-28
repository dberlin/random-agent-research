module

public import PowerMatchRank
public import PowerPrescribedBox
public import Mathlib.Analysis.MeanInequalities

/-! Valid whole boxes force disjoint passive sides only when the whole
product is nonempty. Empty products have rank zero independently. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed.Matching
open Classical Finset Passive PivotSchedule

private theorem volume {J : Type} [Fintype J] (s : J → ℕ) {n : ℕ}
    (ht : 0 < Fintype.card J) (hn : ∑ i, s i ≤ n) :
    ((∏ i, s i : ℕ) : ℝ) ≤ ((n : ℝ) / Fintype.card J)^Fintype.card J := by
  have tp : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr ht
  have h := Real.geom_mean_le_arith_mean univ (fun _ : J => (1:ℝ)) (fun i => (s i : ℝ))
    (fun _ _ => zero_le_one) (by simpa using tp) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have b : (∑ i, (s i : ℝ)) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_prod]
  have pp : 0 ≤ ∏ i, (s i : ℝ) := by positivity
  exact (Real.rpow_inv_natCast_pow pp ht.ne').ge.trans
    (pow_le_pow_left₀ (Real.rpow_nonneg pp _) (h.trans (div_le_div_of_nonneg_right b tp.le)) _)

variable {I : Type} {X : I → Type} {n : ℕ} {A : Finset I} [Fintype I]
  (u : ∀ i : A, X i.val ≃ Key A n) (v : ∀ i : PassiveAxis A, X i.val ≃ Fin n)

abbrev Family := Box (passiveGraph A ⊤) (passiveLabel A (label u v))

theorem box_volume (ht : 0 < Fintype.card (PassiveAxis A)) (B : Family u v) :
    ((∏ i, (B.val i).card : ℕ) : ℝ) ≤
      ((n : ℝ)/Fintype.card (PassiveAxis A))^Fintype.card (PassiveAxis A) := by
  apply volume _ ht
  let f : (Σ j, ↥(B.val j)) → Fin n := fun z => v z.1 z.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    change v i x.val = v j y.val at e
    by_cases eq : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext ((v i).injective e))
    · have edge : (passiveGraph A ⊤).Adj i j :=
        (show i.val ≠ j.val from fun h => eq (Subtype.ext h))
      apply False.elim
      apply B.property i x.val x.property j (mem_univ _) edge y.val y.property
      simpa only [passiveLabel,passive,Sum.inr.injEq] using e
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin] using bound

theorem balanced_volume {b : ℕ} (ht : 0 < Fintype.card (PassiveAxis A))
    (hn : n = Fintype.card (PassiveAxis A)*b) (B : Family u v) :
    ∏ i, (B.val i).card ≤ b^Fintype.card (PassiveAxis A) := by
  have h := box_volume u v ht B
  have eq : (n : ℝ)/Fintype.card (PassiveAxis A) = b := by
    rw [hn,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ht.ne')]
  rw [eq] at h
  exact_mod_cast h

private theorem passive_box (S : ∀ i, Finset (X i)) (ok : ValidBox (⊤ : SimpleGraph I).Adj
    (label u v) S) (x : ∀ i, S i) :
    Admissible (passiveGraph A ⊤).Adj (passiveLabel A (label u v)) (fun i => S i.val) := by
  intro i a ha j _ edge b hb
  have ne : i.val ≠ j.val := edge
  let y := Function.update (Function.update x i.val ⟨a,ha⟩) j.val ⟨b,hb⟩
  have h := ok y i.val j.val ne
  simpa only [y,Function.update_of_ne ne,Function.update_self,passiveLabel] using h

variable [∀ i, Fintype (X i)] (F : Type) [Field F]

theorem maximum_upper (ha : A.Nonempty) (ht : 0 < Fintype.card (PassiveAxis A)) :
    (maximumRank A (tensor u v F) ⊤ (label u v) ha : ℝ) ≤
      ((n : ℝ)/Fintype.card (PassiveAxis A))^Fintype.card (PassiveAxis A) := by
  obtain ⟨S,ok,eq⟩ := (greatest A (tensor u v F) ⊤ (label u v) ha).1
  rw [← eq]
  cases isEmpty_or_nonempty (∀ i, S i) with
  | inl empty =>
    have zero : rank A (restrict (tensor u v F) S) ha ≤ 0 := by
      exact rank_le A _ ha ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,fun x => isEmptyElim x⟩
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero]
    positivity
  | inr ne =>
    let B : Family u v := ⟨fun j => S j.val,passive_box u v S ok ne.some⟩
    exact (Nat.cast_le.mpr ((data u v F).box_le ha S)).trans (box_volume u v ht B)

/-- Every passive box attains at least its volume when all active sides
are kept. Use common factors before counting dimensions. -/
theorem maximum_lower (ha : A.Nonempty) (B : Family u v) :
    ∏ i, (B.val i).card ≤ maximumRank A (tensor u v F) ⊤ (label u v) ha := by
  let S := fun i : A => (univ : Finset (X i.val))
  have good : Admissible (activeGraph A ⊤).Adj (activeLabel A (label u v)) S := by
    intro i x _ j _ edge y _ eq
    simp only [activeLabel,active,Sum.inl.injEq,Prod.mk.injEq] at eq
    exact (show i.val ≠ j.val from edge) (congrArg Subtype.val eq.1)
  have cross : Cross (passiveGraph A ⊤) (edge A ⊤) (activeLabel A (label u v))
      (passiveLabel A (label u v)) S B := by
    intro i j _ x _ y _
    simp only [activeLabel,passiveLabel,active,passive,ne_eq,reduceCtorEq,not_false_eq_true]
  obtain ⟨N,bound,h⟩ := box_bound A (tensor u v F) ⊤ (label u v) ha S B good cross
  let R := ∀ j, ↥(B.val j)
  let key : R → Key A n := fun r => ⟨fun i => v i (r i).val,by
    intro i j eq
    by_contra ne
    have e : (passiveGraph A ⊤).Adj i j :=
      (show i.val ≠ j.val from fun same => ne (Subtype.ext same))
    apply B.property i _ (r i).property j (mem_univ _) e _ (r j).property
    simpa only [passiveLabel,passive,Sum.inr.injEq] using eq⟩
  have inj : Function.Injective key := by
    intro p q eq
    funext i
    exact Subtype.ext ((v i).injective (congrArg (fun z : Key A n => z i) eq))
  let coord (r : R) (i : A) : S i := ⟨mark u (key r) i,mem_univ _⟩
  have fresh (i : A) : Function.Injective (fun r => coord r i) := by
    intro p q eq
    exact inj ((u i).symm.injective (congrArg Subtype.val eq))
  have card : Fintype.card R = ∏ i, (B.val i).card := by
    simp only [R,Fintype.card_pi,Fintype.card_coe]
  rw [← card]
  refine (Shared.spikes_le h (fun r : R => ⟨fun i => (r i).val,fun i => (r i).property⟩)
    coord fresh ?_).trans bound
  intro r y
  have part : (fun i => (r i).val) = row v (key r) := by
    funext i
    exact ((v i).symm_apply_apply _).symm
  change curry A (tensor u v F) (fun i => (r i).val) (fun i => (y i).val) = _
  rw [part]
  refine ((data u v F).spike (key r) (fun i => (y i).val)).trans ?_
  have iff : (fun i => (y i).val) = mark u (key r) ↔ y = coord r :=
    ⟨fun e => funext fun i => Subtype.ext (congrFun e i),fun e => by rw [e]⟩
  by_cases hy : y = coord r
  · exact (ite_eq_left (iff.mpr hy)).trans (ite_eq_left hy).symm
  · exact (ite_eq_right (mt iff.mp hy)).trans (ite_eq_right hy).symm

#print axioms maximum_lower
#print axioms box_volume
#print axioms balanced_volume
#print axioms maximum_upper
end SliceCore.TensorTransport.Power.Prescribed.Matching
