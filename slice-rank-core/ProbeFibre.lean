module

public import FibreCharge
public import PivotGrid
public import ProbeShape

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module
variable {F : Type} [Field F] {m n z d h₁ h₂ g : ℕ}

/-- Interpolation on a pivot fibre and every level below it. The free
coefficients are on the original complementary axes, not on the pivot set. -/
def Interpolates (J : Finset (Fin m × Fin n)) (P : Fin d → Fin m → Fin n → F)
    (Q : Fin h₁ → Fin m → Fin z → F) (R : Fin h₂ → Fin n → Fin z → F)
    (S : Fin g → Fin m → Fin n → Fin z → F) : Prop :=
  ∀ f : ↥J → Fin z → F, ∃ (u : Fin d → Fin z → F) (v : Fin h₁ → Fin n → F)
    (w : Fin h₂ → Fin m → F) (c : Fin g → F), ∀ p : ↥J, ∀ k,
    f p k = (∑ i, P i p.val.1 p.val.2 * u i k) + (∑ i, Q i p.val.1 k * v i p.val.2) +
      (∑ i, R i p.val.2 k * w i p.val.1) + ∑ i, S i p.val.1 p.val.2 k * c i

variable {J : Finset (Fin m × Fin n)} {P : Fin d → Fin m → Fin n → F}
    {Q : Fin h₁ → Fin m → Fin z → F} {R : Fin h₂ → Fin n → Fin z → F}
    {S : Fin g → Fin m → Fin n → Fin z → F}

/-- Relax each crossing multiplier to one unknown per occupied pair. -/
theorem Interpolates.volume (h : Interpolates J P Q R S) :
    J.card*z ≤ d*z+(h₁+h₂)*J.card+g := by
  let L : ((Fin d → Fin z → F) × (Fin h₁ → ↥J → F) × (Fin h₂ → ↥J → F) ×
      (Fin g → F)) →ₗ[F] (↥J → Fin z → F) :=
    { toFun := fun a p k =>
        (∑ i, P i p.val.1 p.val.2 * a.1 i k) + (∑ i, Q i p.val.1 k * a.2.1 i p) +
        (∑ i, R i p.val.2 k * a.2.2.1 i p) + ∑ i, S i p.val.1 p.val.2 k * a.2.2.2 i
      map_add' := by intros; funext p k; simp [mul_add, Finset.sum_add_distrib]; ac_rfl
      map_smul' := by
        intro r a
        funext p k
        simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm r] }
  have onto : Function.Surjective L := by
    intro f
    obtain ⟨u,v,w,c,eq⟩ := h f
    exact ⟨(u,fun i p => v i p.val.2,fun i p => w i p.val.1,c),
      funext fun p => funext fun k => (eq p k).symm⟩
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_prod, finrank_pi, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Fintype.card_fin, smul_eq_mul] at dim
  simpa only [add_mul, add_assoc] using dim

/-- A nonzero supported fibre realizes every scalar column by prescribing
one entry at each level. This keeps the crossing multipliers shared. -/
theorem Interpolates.height (h : Interpolates J P Q R S) (M : Matrix (Fin m) (Fin n) F)
    (support : ∀ i j, M i j ≠ 0 → (i,j) ∈ J)
    (kill : ∀ i, (∑ x, ∑ y, M x y * P i x y) = 0)
    {x : Fin m} {y : Fin n} (hit : M x y ≠ 0) : z ≤ (h₁+h₂)*M.rank+g := by
  apply fibre_charge M z d h₁ h₂ g P Q R S kill
  intro f
  let A (i : Fin m) (j : Fin n) (k : Fin z) := if x = i then
    if y = j then f k / M x y else 0 else 0
  obtain ⟨u,v,w,c,eq⟩ := h (fun p => A p.val.1 p.val.2)
  refine ⟨u,v,w,c,fun k => ?_⟩
  have one : f k = ∑ i, ∑ j, M i j * A i j k := by
    simp [A,mul_ite]
    rw [mul_comm, div_mul_cancel₀ _ hit]
  refine one.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases zero : M i j = 0
  · simp [zero]
  exact congrArg (M i j * ·) (eq ⟨(i,j),support i j zero⟩ k)

/-- On the initial box through the pivot, every free side has length at most z. -/
theorem Interpolates.pair (h : Interpolates J P Q R S)
    {x : Fin m} {y : Fin n} (hx : x.val+1 ≤ z) (hy : y.val+1 ≤ z)
    (box : ∀ i j, i ≤ x → j ≤ y → (i,j) ∈ J) :
    (x.val+1)*(y.val+1) ≤ d+(h₁+h₂)+g := by
  let a (i : Fin (x.val+1)) : Fin m := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) x.isLt⟩
  let b (j : Fin (y.val+1)) : Fin n := ⟨j.val,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) y.isLt⟩
  let L : ((Fin d → Fin z → F) × (Fin h₁ → Fin (y.val+1) → F) ×
      (Fin h₂ → Fin (x.val+1) → F) × (Fin g → F)) →ₗ[F]
      (Fin (x.val+1) → Fin (y.val+1) → Fin z → F) :=
    { toFun := fun t i j k =>
        (∑ l, P l (a i) (b j) * t.1 l k) + (∑ l, Q l (a i) k * t.2.1 l j) +
        (∑ l, R l (b j) k * t.2.2.1 l i) + ∑ l, S l (a i) (b j) k * t.2.2.2 l
      map_add' := by intros; funext i j k; simp [mul_add, Finset.sum_add_distrib]; ac_rfl
      map_smul' := by
        intro r t
        funext i j k
        simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm r] }
  have onto : Function.Surjective L := by
    intro f
    let extend (p : ↥J) := if hi : p.val.1.val < x.val+1 then
      if hj : p.val.2.val < y.val+1 then f ⟨_,hi⟩ ⟨_,hj⟩ else 0 else 0
    obtain ⟨u,v,w,c,eq⟩ := h extend
    refine ⟨(u,fun l j => v l (b j),fun l i => w l (a i),c),?_⟩
    funext i j k
    have e := eq ⟨(a i,b j),box _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)⟩ k
    simp only [extend,a,b,dite_eq_left i.isLt,dite_eq_left j.isLt] at e
    exact e.symm
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_prod, finrank_pi, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at dim
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
  rw [mul_assoc]
  refine dim.trans ?_
  have := Nat.le_mul_of_pos_right g (show 0 < z by omega)
  nlinarith [Nat.mul_le_mul_left h₁ hy, Nat.mul_le_mul_left h₂ hx]

/-- A nonzero entry in a normal fibre over the augmented pivot downset
lies in the curved probe region, including after undoing singleton quotients. -/
theorem Interpolates.arm (h : Interpolates J P Q R S) (M : Matrix (Fin m) (Fin n) F)
    (support : ∀ i j, M i j ≠ 0 → (i,j) ∈ J)
    (kill : ∀ i, (∑ x, ∑ y, M x y * P i x y) = 0)
    {x : Fin m} {y : Fin n} (hit : M x y ≠ 0)
    (down : ∀ p ∈ J, ∀ i j, i ≤ p.1 → j ≤ p.2 → (i,j) ∈ J)
    {q a b c X Y Z : ℕ} (budget : a+b+c+d+(h₁+h₂)+g ≤ q)
    (hx : X ≤ a+(x.val+1)) (hy : Y ≤ b+(y.val+1)) (hz : Z ≤ c+z)
    (xz : x.val+1 ≤ z) (yz : y.val+1 ≤ z) : inArm q X Y Z := by
  have pair := h.pair xz yz (down _ (support x y hit))
  let val (p : Fin m × Fin n) := (p.1.val,p.2.val)
  have inj : Function.Injective val := fun _ _ e =>
    Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have lower : ∀ p ∈ J.image val, ∀ i j, i ≤ p.1 → j ≤ p.2 → (i,j) ∈ J.image val := by
    intro p hp i j hi hj
    obtain ⟨p,mem,rfl⟩ := Finset.mem_image.mp hp
    let u : Fin m := ⟨i,lt_of_le_of_lt hi p.1.isLt⟩
    let v : Fin n := ⟨j,lt_of_le_of_lt hj p.2.isLt⟩
    exact Finset.mem_image.mpr ⟨(u,v),down _ mem u v hi hj,rfl⟩
  have bound := pivot_grid (J.image val) lower (x := x.val) (y := y.val)
    (Finset.mem_image.mpr ⟨(x,y),support x y hit,rfl⟩) M
    (fun i j ne => Finset.mem_image.mpr ⟨(i,j),support i j ne,rfl⟩)
  rw [Finset.card_image_of_injective _ inj] at bound
  exact probe_shape (r := M.rank) (j := J.card) budget (by omega) hx hy hz
    (fun _ => by nlinarith) (fun _ => h.volume) (fun _ => by omega) (fun _ => h.height M support kill hit)

#check Interpolates.arm
#print axioms Interpolates.arm
end SliceCore.Block
