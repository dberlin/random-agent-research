module

public import ProbeFibre

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {F : Type} [Field F] {m n p d h₁ h₂ g : ℕ}

/-- Interpolation of arbitrary data on the three-dimensional pivot set. -/
def TensorInterpolates (D : Finset (Fin m × Fin n × Fin p)) (P : Fin d → Fin m → Fin n → F)
    (Q : Fin h₁ → Fin m → Fin p → F) (R : Fin h₂ → Fin n → Fin p → F)
    (S : Fin g → Fin m → Fin n → Fin p → F) : Prop :=
  ∀ f : (Fin m × Fin n × Fin p) → F, ∃ (u : Fin d → Fin p → F) (v : Fin h₁ → Fin n → F)
    (w : Fin h₂ → Fin m → F) (c : Fin g → F), ∀ i j k, (i,j,k) ∈ D →
    f (i,j,k) = (∑ l, P l i j * u l k) + (∑ l, Q l i k * v l j) +
      (∑ l, R l j k * w l i) + ∑ l, S l i j k * c l

variable {D : Finset (Fin m × Fin n × Fin p)} {P : Fin d → Fin m → Fin n → F}
    {Q : Fin h₁ → Fin m → Fin p → F} {R : Fin h₂ → Fin n → Fin p → F}
    {S : Fin g → Fin m → Fin n → Fin p → F}

theorem TensorInterpolates.arm (h : TensorInterpolates D P Q R S)
    (down : IsLowerSet (D : Set (Fin m × Fin n × Fin p))) (L : Fin m × Fin n × Fin p → F)
    (support : ∀ t, L t ≠ 0 → t ∈ D)
    (kill : ∀ i (u : Fin p → F), (∑ t, L t * (P i t.1 t.2.1 * u t.2.2)) = 0)
    {x : Fin m} {y : Fin n} {k : Fin p} (hit : L (x,y,k) ≠ 0)
    {q a b c X Y Z : ℕ} (budget : a+b+c+d+(h₁+h₂)+g ≤ q)
    (hx : X ≤ a+(x.val+1)) (hy : Y ≤ b+(y.val+1)) (hz : Z ≤ c+(k.val+1))
    (xz : x.val+1 ≤ k.val+1) (yz : y.val+1 ≤ k.val+1) : inArm q X Y Z := by
  let J := Finset.univ.filter (fun t : Fin m × Fin n => (t.1,t.2,k) ∈ D)
  have mem (i j) : (i,j) ∈ J ↔ (i,j,k) ∈ D := by simp [J]
  let emb (r : Fin (k.val+1)) : Fin p := ⟨r.val,lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) k.isLt⟩
  have tr : Interpolates J P (fun l i r => Q l i (emb r)) (fun l j r => R l j (emb r))
      (fun l i j r => S l i j (emb r)) := by
    intro f
    let ext (t : Fin m × Fin n × Fin p) := if ht : (t.1,t.2.1) ∈ J then
      if hr : t.2.2.val < k.val+1 then f ⟨_,ht⟩ ⟨_,hr⟩ else 0 else 0
    obtain ⟨u,v,w,c,e⟩ := h ext
    refine ⟨fun l r => u l (emb r),v,w,c,?_⟩
    rintro ⟨⟨i,j⟩,ht⟩ r
    have eq := e i j (emb r) (down (show (i,j,emb r) ≤ (i,j,k) from
      ⟨le_rfl,le_rfl,Nat.le_of_lt_succ r.isLt⟩) ((mem i j).mp ht))
    simpa only [ext,emb,dite_eq_left ht,dite_eq_left r.isLt] using eq
  let M : Matrix (Fin m) (Fin n) F := Matrix.of fun i j => L (i,j,k)
  refine tr.arm M (fun i j ne => (mem i j).mpr (support _ ne)) ?_ hit ?_ budget hx hy hz xz yz
  · intro i
    simpa [Fintype.sum_prod_type,mul_ite,M] using kill i (fun r => if r = k then 1 else 0)
  · rintro ⟨i,j⟩ ht s t hs ht'
    exact (mem s t).mpr (down (show (s,t,k) ≤ (i,j,k) from ⟨hs,ht',le_rfl⟩) ((mem i j).mp ht))

private def cycleGrid : (Fin n × Fin p × Fin m) ≃ (Fin m × Fin n × Fin p) where
  toFun t := (t.2.2,t.1,t.2.1)
  invFun t := (t.2.1,t.2.2,t.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def cycleSet (D : Finset (Fin m × Fin n × Fin p)) :=
  Finset.univ.filter (fun t => cycleGrid t ∈ D)

private theorem cycleDown (down : IsLowerSet (D : Set (Fin m × Fin n × Fin p))) :
    IsLowerSet (cycleSet D : Set (Fin n × Fin p × Fin m)) := by
  intro t s le mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, down
    (show cycleGrid s ≤ cycleGrid t from ⟨le.2.2,le.1,le.2.1⟩) (Finset.mem_filter.mp mem).2⟩

private theorem TensorInterpolates.cycle (h : TensorInterpolates D P Q R S) :
    TensorInterpolates (cycleSet D) R (fun l j i => P l i j) (fun l k i => Q l i k)
      (fun l j k i => S l i j k) := by
  intro f
  obtain ⟨u,v,w,c,e⟩ := h (fun t => f (t.2.1,t.2.2,t.1))
  refine ⟨w,u,v,c,?_⟩
  intro j k i mem
  exact (e i j k (Finset.mem_filter.mp mem).2).trans (by ac_rfl)

/-- Choose the longest residual axis; no comparison of the raw coordinates is needed. -/
theorem TensorInterpolates.arms (h : TensorInterpolates D P Q R S)
    (down : IsLowerSet (D : Set (Fin m × Fin n × Fin p))) (L : Fin m × Fin n × Fin p → F)
    (support : ∀ t, L t ≠ 0 → t ∈ D)
    (killP : ∀ i (u : Fin p → F), (∑ t, L t * (P i t.1 t.2.1 * u t.2.2)) = 0)
    (killQ : ∀ i (v : Fin n → F), (∑ t, L t * (Q i t.1 t.2.2 * v t.2.1)) = 0)
    (killR : ∀ i (w : Fin m → F), (∑ t, L t * (R i t.2.1 t.2.2 * w t.1)) = 0)
    {x : Fin m} {y : Fin n} {k : Fin p} (hit : L (x,y,k) ≠ 0)
    {q a b c X Y Z : ℕ} (budget : a+b+c+d+(h₁+h₂)+g ≤ q)
    (hx : X ≤ a+(x.val+1)) (hy : Y ≤ b+(y.val+1)) (hz : Z ≤ c+(k.val+1)) :
    inArm q X Y Z ∨ inArm q Y Z X ∨ inArm q Z X Y := by
  by_cases hk : x.val ≤ k.val ∧ y.val ≤ k.val
  · exact .inl (h.arm down L support killP hit budget hx hy hz (by omega) (by omega))
  right
  let e : (Fin n × Fin p × Fin m) ≃ (Fin m × Fin n × Fin p) := cycleGrid
  have supp : ∀ t, L (e t) ≠ 0 → t ∈ cycleSet D := fun t ne =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,support _ ne⟩
  by_cases hxy : y.val ≤ x.val
  · left
    refine h.cycle.arm (cycleDown down) (fun t => L (e t)) supp ?_
      (x := y) (y := k) (k := x) hit (by omega) hy hz hx (by omega) (by omega)
    intro i w
    exact (e.sum_comp (fun t => L t * (R i t.2.1 t.2.2 * w t.1))).trans (killR i w)
  right
  let e' : (Fin p × Fin m × Fin n) ≃ (Fin m × Fin n × Fin p) := cycleGrid.trans e
  refine h.cycle.cycle.arm (cycleDown (cycleDown down)) (fun t => L (e' t))
    (fun t ne => Finset.mem_filter.mpr ⟨Finset.mem_univ _,supp _ ne⟩) ?_
    (x := k) (y := x) (k := y) hit (by omega) hz hx hy (by omega) (by omega)
  intro i v
  exact (e'.sum_comp (fun t => L t * (Q i t.1 t.2.2 * v t.2.1))).trans (killQ i v)

#check TensorInterpolates.arms
#print axioms TensorInterpolates.arms
#check TensorInterpolates.arm
#print axioms TensorInterpolates.arm
end SliceCore.Block
