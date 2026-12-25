module

public import SlackInterior
public import SlackWidths
public import JointRectangle

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Module Submodule JointKernel Rectangular.Slack

variable {m n t q l D : ℕ} {K H Z J : Type} [Field K]

/-- Dropping any one high factor costs at most the product after the
first high factor. Only the surviving factors need positive nominal widths. -/
theorem high_tail (hn : n = m + 2) (hq : 0 < q) (S : Fin m → Finset Z)
    (clip : ∀ i, (S i).card ≤ Widths.raw q n (i.val + 2)) (a : Fin m) :
    (∏ b ∈ univ.erase a, (S b).card) ≤ Widths.tail q n := by
  let w (i : Fin m) := Widths.raw q n (i.val + 2)
  have pos : 0 < n := by omega
  have small : Widths.raw q n 2 ≤ w a := Nat.add_le_add_right
    (Joint.monotone_width hq (pow_pos pos _) (by omega : 2 ≤ a.val + 2)) _
  have full : (∏ i, w i) = ∏ i ∈ Ico 2 n, Widths.raw q n i := by
    apply prod_bij (fun i _ => i.val + 2)
    · intro i _; rw [mem_Ico]; omega
    · intro i _ j _ eq; exact Fin.ext (by omega)
    · intro i hi; rw [mem_Ico] at hi
      exact ⟨⟨i-2,by omega⟩,mem_univ _,by simp; omega⟩
    · intros; rfl
  have split : Ico 2 n = insert 2 (Ico 3 n) := by
    have := a.isLt
    ext i; simp only [mem_Ico,mem_insert]; omega
  rw [split,prod_insert (by simp),← mul_prod_erase _ w (mem_univ a)] at full
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Widths.raw q n 2 by unfold Widths.raw; omega)
  exact (Nat.mul_le_mul small (prod_le_prod fun i _ => clip i)).trans_eq full

/-- Restriction to an arbitrary list of tuples, allowing repetitions. -/
def highRestriction (z : H → Fin m → Z) : Table (Fin m) Z K →ₗ[K] (H → K) where
  toFun u h := u (z h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype H]

/-- Enlarge the free set of each generator to all but one axis. The
coefficient table then needs only the projected letters actually available. -/
theorem high_dimension (G : System (univ : Finset (Fin m)) Z K t)
    (fixed : ∀ j, ∃ a, a ∉ G.D j) (z : H → Fin m → Z) (S : Fin m → Finset Z)
    (hit : ∀ h a, z h a ∈ S a) (volume : ∀ a, (∏ b ∈ univ.erase a, (S b).card) ≤ D) :
    finrank K (G.space.map (highRestriction z)) ≤ t * D := by
  choose a ha using fixed
  let L (j : Fin t) := Widths.Free (fun i => ↥(S i)) (univ.erase (a j))
  let p (j : Fin t) (h : H) : L j := fun i => ⟨_,hit h i⟩
  let R : ((Σ j, L j) → K) →ₗ[K] (H → K) := {
    toFun f h := ∑ j, G.g j (z h) * f ⟨j,p j h⟩
    map_add' f g := by funext h; simp [mul_add,sum_add_distrib]
    map_smul' c f := by funext h; simp [mul_sum,mul_left_comm] }
  have incl : G.space.map (highRestriction z) ≤ R.range := by
    rintro _ ⟨T,hT,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (G.mem T).mp hT
    let f (j : Fin t) (v : L j) := if e : ∃ h, p j h = v then u j (z e.choose) else 0
    have eq (j : Fin t) (h : H) : f j (p j h) = u j (z h) := by
      have e : ∃ k, p j k = p j h := ⟨h,rfl⟩
      rw [show f j (p j h) = _ from dite_eq_left e]
      apply hu j
      intro i hi
      have ne : i ≠ a j := by intro h'; exact ha j (h' ▸ hi)
      exact congrArg Subtype.val (congrFun e.choose_spec ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩)
    refine ⟨fun v => f v.1 v.2,?_⟩
    funext h
    change (∑ j, G.g j (z h) * f j (p j h)) = (∑ j, G.g j * u j) (z h)
    simp only [eq,Finset.sum_apply,Pi.mul_apply]
  apply (finrank_mono incl).trans
  apply R.finrank_range_le.trans
  rw [finrank_pi,Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin t, D := by
      apply sum_le_sum
      intro j _
      unfold L Widths.Free
      rw [Fintype.card_pi,prod_coe_sort _ (fun i => Fintype.card ↥(S i))]
      simpa only [Fintype.card_coe] using volume (a j)
    _ = _ := by simp

/-- One column is enough to encode scalar subspaces in `common_rectangle`. -/
theorem common_high_readings [Finite J] (B : Subfield K) [Infinite B]
    (W : J → Submodule K (H → K)) (dim : ∀ j, finrank K (W j) ≤ D) :
    ∃ R : (H → K) →ₗ[K] (Fin D → K),
      (∀ u : H → K, (∀ h, u h ∈ B) → ∀ i, R u i ∈ B) ∧ ∀ j, Set.InjOn R (W j) := by
  let E : (H → K) →ₗ[K] (H → Unit → K) := LinearMap.pi fun i =>
    LinearMap.pi fun _ => LinearMap.proj i
  let U j := (W j).map E
  have test (j) : ∃ (r : Fin 0 → Dual K (H → K)) (c : Fin 1 → Dual K (Unit → K)),
      Detects (U j) r c := by
    refine ⟨0,fun _ => LinearMap.proj (),fun A _ _ hc => ?_⟩
    funext x y
    exact congrFun (hc 0) x
  obtain ⟨R,Q,hR,_,sep⟩ := common_rectangle B U _ _
    (fun j => (finrank_map_le _ _).trans (dim j)) test
  refine ⟨R,hR,fun j u hu v hv eq => ?_⟩
  have same : E u = E v := by
    apply (sep j).1 (mem_map_of_mem hu) (mem_map_of_mem hv)
    funext i
    apply congrArg Q
    funext y
    exact congrFun eq i
  exact funext fun x => congrFun (congrFun same x) ()

/-- High tests commute with arbitrary low functionals, even if the latter
are not defined over the subfield used to choose the high tests. -/
theorem high_zero {X Y : Type} (R : (H → K) →ₗ[K] (Fin D → K))
    (M : H → X → Y → K) (zero : ∀ x y, R (fun h => M h x y) = 0)
    (C : Dual K (X → Y → K)) : R (fun h => C (M h)) = 0 := by
  have expand (v : H → K) (i : Fin D) : R v i = ∑ h, R (Pi.single h 1) i * v h := by
    have eq : v = ∑ h, v h • (Pi.single h 1 : H → K) := by
      funext h; simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [eq,map_sum]
    simp [Finset.sum_apply,mul_comm]
  funext i
  have eq : (∑ h, R (Pi.single h 1) i • M h) = 0 := by
    funext x y
    have e := congrFun (zero x y) i
    rw [expand] at e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using e
  rw [expand]
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero,Pi.zero_apply] using congrArg C eq

/-- A single probe works for all contraction banks. The low alphabets,
layouts, generator counts and annihilator index types can vary independently. -/
theorem simultaneous_high [Finite J] (B : Subfield K) [Infinite B]
    (z : H → Fin m → Z) (S : Fin m → Finset Z) (hit : ∀ h a, z h a ∈ S a)
    (volume : ∀ a, (∏ b ∈ univ.erase a, (S b).card) ≤ D)
    {I V X Y Λ : J → Type} [∀ j, Finite (Λ j)] {A : ∀ j, Finset (I j)} {t : J → ℕ}
    {L : ∀ j, Layout (I j) (V j) (X j) (Y j) Z m} {G : ∀ j, System (A j) (V j) K (t j)}
    {C : ∀ j, Λ j → Dual K (X j → Y j → K)} (P : ∀ j, Bank (L j) (G j) (C j) l q) :
    ∃ R : (H → K) →ₗ[K] (Fin (l*q*D) → K),
      (∀ u : H → K, (∀ h, u h ∈ B) → ∀ i, R u i ∈ B) ∧
      ∀ j, ∀ T ∈ (G j).space, (∀ x y, R (fun h => (L j).fibre T (z h) x y) = 0) →
        ∀ h, (L j).fibre T (z h) ∈ (L j).localPair (G j) := by
  let W (p : Σ j, Λ j) := ((P p.1).H p.2).space.map (highRestriction z)
  obtain ⟨R,base,inj⟩ := common_high_readings B W (D := l*q*D) fun p =>
    (high_dimension _ ((P p.1).fixed p.2) z S hit volume).trans
      (Nat.mul_le_mul_right D ((P p.1).size p.2))
  refine ⟨R,base,fun j T mem zero h => mem_of_spanning (P j).spanning fun i => ?_⟩
  have belongs : (fun h => C j i ((L j).fibre T (z h))) ∈ W ⟨j,i⟩ :=
    mem_map_of_mem ((P j).contract i T mem)
  exact congrFun (inj ⟨j,i⟩ belongs (zero_mem _) ((high_zero R
    (fun k => (L j).fibre T (z k)) zero (C j i)).trans (map_zero R).symm)) h

#check high_tail
#print axioms high_tail
#check high_dimension
#print axioms high_dimension
#check common_high_readings
#print axioms common_high_readings
#check high_zero
#print axioms high_zero
#check simultaneous_high
#print axioms simultaneous_high
end SliceCore.Block.SlackInterior
