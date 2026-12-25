module

public import JointRestoreAxis

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module Finset

variable {m n q M : ℕ} {K J : Type} [Field K]

/-- Each factor in a product reading is either a basis row for the residual
problem or one of the common singleton readings. -/
private abbrev Address (q M : ℕ) (σ : Equiv.Perm (Fin m)) (a : Fin m) :=
  Fin (width q M (σ a).val) ⊕ Fin q

private abbrev Output (m q M : ℕ) := Σ σ : Equiv.Perm (Fin m), ∀ a, Address q M σ a

def restoredCost (q m : ℕ) := m.factorial * ∏ i ∈ range m, (width q (m^m) i + q)

private theorem output_card (m q M : ℕ) :
    Fintype.card (Output m q M) = m.factorial * ∏ i ∈ range m, (width q M i + q) := by
  have eq (σ : Equiv.Perm (Fin m)) : Fintype.card (∀ a, Address q M σ a) =
      ∏ i ∈ range m, (width q M i + q) := by
    rw [Fintype.card_pi,Finset.prod_range (fun i => width q M i + q)]
    simp only [Address,Fintype.card_sum,Fintype.card_fin]
    exact Equiv.prod_comp σ (fun i : Fin m => width q M i.val + q)
  rw [Fintype.card_sigma]
  simp only [eq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]

private theorem padded_volume (hq : 0 < q) (hM : 0 < M) (m : ℕ) :
    (∏ i ∈ range m, (width q M i + q)) ^ 2 ≤ (8 * M^2 * q) ^ twicePower m := by
  let A := 8 * M^2 * q
  have le : M ≤ M^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hM
  have base : width q M 0 + q ≤ A := by
    have hs := (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)).trans (Nat.sqrt_le q)
    rw [width]
    exact (show Nat.sqrt q + q ≤ 2*q by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have step (i : ℕ) : width q M (i+1) + q ≤ A * limit q M i := by
    calc
      _ ≤ height q M i + q * limit q M i :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (limit_pos hq hM _)) _
      _ = ((4*M+1)*q) * limit q M i := by unfold height; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [twicePower]
    | 1 => simpa only [prod_range_succ,prod_range_zero,one_mul,twicePower] using
        Nat.pow_le_pow_left base 2
    | 2 =>
      have second : width q M 1 + q ≤ A := by simpa only [limit,mul_one] using step 0
      rw [prod_range_succ,prod_range_succ,prod_range_zero,one_mul,twicePower]
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul base second) 2).trans (by unfold A; ring_nf; exact le_rfl)
    | j+3 =>
      rw [prod_range_succ,mul_pow,twicePower,pow_add,pow_add]
      refine Nat.mul_le_mul (ih (j+2) (by omega)) ((Nat.pow_le_pow_left (step (j+1)) 2).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (limit_square _ _ _ hM)

/-- The restored product count still has exactly the doubled exponent `2 p_m`. -/
theorem restoredCost_sharp (hq : 0 < q) (hm : 2 ≤ m) :
    restoredCost q m ^ 2 ≤ m.factorial ^ 2 * (8 * (m^m)^2 * q) ^ twicePower m := by
  rw [restoredCost,mul_pow]
  exact Nat.mul_le_mul_left _ (padded_volume hq (pow_pos (by omega) _) m)

theorem restoredCost_square (hq : 0 < q) (hm : 2 ≤ m) :
    restoredCost q m ^ 2 ≤ (m.factorial * (2*(m^m))) ^ 2 * (8 * (m^m)^2 * q) ^ twicePower m := by
  have h : 0 < m := by omega
  exact (restoredCost_sharp hq hm).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _))

private def dotRow {X : Type} [Fintype X] (w : X → K) : Dual K (X → K) :=
  ∑ i, w i • LinearMap.proj i

private theorem dotRow_eq {X : Type} [Fintype X] (w u : X → K) :
    dotRow w u = ∑ i, w i * u i := by simp [dotRow,LinearMap.sum_apply]

private def rowWeight (R : (Fin n → K) →ₗ[K] (Fin q → K)) (x : Parameters m n → K)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (i : Address q M σ a) (v : Fin n) : K :=
  match i with
  | .inl k => if h : k.val < n then x (a,⟨k.val,h⟩,v) else 0
  | .inr k => R (Pi.single v 1) k

private def mixedRead (M : ℕ) (R : (Fin n → K) →ₗ[K] (Fin q → K)) (x : Parameters m n → K) :
    Table (Fin m) (Fin n) K →ₗ[K] (Output m q M → K) :=
  LinearMap.pi fun d => dotRow fun z => ∏ a, rowWeight R x d.1 a (d.2 a) (z a)

private theorem mixed_base (B : Subfield K) (R : (Fin n → K) →ₗ[K] (Fin q → K))
    (hR : ∀ u : Fin n → K, (∀ v, u v ∈ B) → ∀ i, R u i ∈ B)
    (x : Parameters m n → K) (base : ∀ p, x p ∈ B)
    (T : Table (Fin m) (Fin n) K) (hT : ∀ z, T z ∈ B) (d : Output m q M) :
    mixedRead M R x T d ∈ B := by
  rw [mixedRead,LinearMap.pi_apply,dotRow_eq]
  apply B.sum_mem
  intro z _
  refine B.mul_mem (B.prod_mem fun a _ => ?_) (hT z)
  cases d.2 a with
  | inl k =>
    simp only [rowWeight]
    split
    · exact base _
    · exact B.zero_mem
  | inr k =>
    apply hR
    intro v
    simp only [Pi.single_apply]
    split <;> simp

private theorem decode_row (R : (Fin n → K) →ₗ[K] (Fin q → K))
    (L : (Fin q → K) →ₗ[K] (Fin n → K)) (x : Parameters m n → K)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (i : Fin n) (hi : i.val < width q M (σ a).val) :
    ∃ c : Address q M σ a → K, ∀ v : Fin n,
      dotRow (fun k => x (a,i,k)) (Pi.single v 1 - L (R (Pi.single v 1))) =
      ∑ b, c b * rowWeight R x σ a b v := by
  let d := dotRow (fun k => x (a,i,k))
  obtain ⟨b,eq⟩ := JointKernel.coefficients (d.comp L)
  refine ⟨Sum.elim (Pi.single ⟨i.val,hi⟩ 1) (fun k => -b k),fun v => ?_⟩
  have ev : d (Pi.single v 1) = x (a,i,v) := by simp [d,dotRow_eq,Pi.single_apply]
  have h := eq (R (Pi.single v 1))
  rw [LinearMap.comp_apply] at h
  change d (_ - _) = _
  rw [map_sub,ev,h,Fintype.sum_sum_type]
  simp [rowWeight,Pi.single_apply,ite_mul,sub_eq_add_neg,Finset.sum_neg_distrib]
  rw [sum_eq_single ⟨i.val,hi⟩]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem pure_single (z : Positions m n) :
    (Pi.single z (1 : K)) = pureTable (fun a => Pi.single (z a) 1) := by
  funext y
  by_cases h : y = z
  · subst y; simp [pureTable]
  rw [Pi.single_eq_of_ne h]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  symm
  apply prod_eq_zero (mem_univ a)
  exact Pi.single_eq_of_ne ha _

private theorem pure_change (x : Parameters m n → K) (u : Fin m → Fin n → K) (i : Positions m n) :
    axisChange x (pureTable u) i = ∏ a, dotRow (fun k => x (a,i a,k)) (u a) := by
  simp only [dotRow_eq,Fintype.prod_sum,prod_mul_distrib]
  rfl

/-- The residual basis rows are linear combinations of mixed readings. Only
this decoding uses the system-specific maps `L`; the readings are common. -/
private theorem decode (R : (Fin n → K) →ₗ[K] (Fin q → K))
    (L : Fin m → (Fin q → K) →ₗ[K] (Fin n → K))
    (P : Sketch (univ : Finset (Fin m)) (Fin n) K)
    (pure : ∀ u, P.act univ (pureTable u) = pureTable (fun a => u a - L a (R (u a))))
    (x : Parameters m n → K) (T : Table (Fin m) (Fin n) K) (zero : mixedRead M R x T = 0)
    (i : Positions m n) (fit : FitsWidths positionIndex q M i) :
    axisChange x (P.act univ T) i = 0 := by
  let v := fun a => positionIndex a (i a)
  let σ := (Tuple.sort v).symm
  have bound (a) : (i a).val < width q M (σ a).val := by
    have h := (order_count_iff v (σ a) _).mp (fit (σ a))
    rwa [show Tuple.sort v (σ a) = a from (Tuple.sort v).apply_symm_apply a] at h
  choose c eq using fun a => decode_row R (L a) x σ a (i a) (bound a)
  let w (b : ∀ a, Address q M σ a) := ∏ a, c a (b a)
  let U := (LinearMap.proj i).comp ((axisChange x).comp (P.act univ))
  let V : Dual K (Table (Fin m) (Fin n) K) := ∑ b, w b • (LinearMap.proj (Sigma.mk σ b)).comp
    (mixedRead M R x)
  have delta (z : Positions m n) : U (Pi.single z 1) = V (Pi.single z 1) := by
    change axisChange x (P.act univ _) i = _
    conv_lhs => rw [pure_single,pure,pure_change]
    simp only [eq,Fintype.prod_sum,prod_mul_distrib]
    simp [V,LinearMap.sum_apply,mixedRead,dotRow_eq,Pi.single_apply,w]
  have same : U T = V T := by
    have expand : T = ∑ z, T z • (Pi.single z 1 : Table (Fin m) (Fin n) K) := by
      funext z; simp [Finset.sum_apply,Pi.single_apply]
    rw [expand,map_sum,map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul,map_smul,delta]
  exact same.trans (by simp [V,LinearMap.sum_apply,zero])

/-- Simultaneous detection for every finite family on the full grid, including
arbitrary singleton factors and zero fixed sets. -/
theorem restored_grid [Finite J] {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 2 ≤ m) (hq : 0 < q)
    (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (u : J → Table (Fin m) (Fin n) K) :
    ∃ (D : Type) (_ : Fintype D) (P : Table (Fin m) (Fin n) K →ₗ[K] (D → K)),
      Fintype.card D = restoredCost q m ∧
      (∀ j, P (u j) ∈ (G j).space.map P ↔ u j ∈ (G j).space) ∧
      ∀ v : Table (Fin m) (Fin n) K, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  let M := m^m
  have hM : 0 < M := pow_pos (by omega) _
  let Bad := {j // u j ∉ (G j).space}
  obtain ⟨R,L,P,H,hR,pure,fixed,out,inside⟩ := quotient_axes B hm
    (fun j : Bad => G j.val) (fun j => size _) (fun j => u j.val) (fun j => j.property)
  let U (j : Bad) := (P j).act univ (u j.val)
  obtain ⟨x,base,_,detect⟩ := common_quotient (r := fun j : Bad => r j.val + 1)
    B hm hq hM le_rfl (fun j => (H j).pencil (U j) (on_univ _))
    (fun j => size j.val) (fun j => pencil_fixed hm (fixed j) (U j))
  refine ⟨Output m q M,inferInstance,mixedRead M R x,output_card _ _ _,?_,mixed_base B R hR x base⟩
  intro j
  refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
  rintro ⟨v,hv,eq⟩
  by_contra bad
  let b : Bad := ⟨j,bad⟩
  obtain ⟨f,zero,one,fit,_⟩ := detect b (H b).space (by rw [pencil_space]; exact le_sup_left)
    (pencil_proper (H b) (U b)) (U b)
    (by rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    (out b)
  apply one_ne_zero (α := K)
  rw [← one,← zero _ (inside b v hv)]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = 0
  · simp [h]
  have read := decode R (L b) (P b) (pure b) x (u j - v)
    (M := M) (by rw [map_sub,eq,sub_self]) i (fit i h)
  rw [map_sub,map_sub,Pi.sub_apply,sub_eq_zero] at read
  exact congrArg (f i * ·) read

#check restored_grid
#print axioms restored_grid
#check restoredCost
#print axioms restoredCost
#check restoredCost_sharp
#print axioms restoredCost_sharp
#check restoredCost_square
#print axioms restoredCost_square
end SliceCore.Block.Joint
