module

public import CornerLocateOpen
public import JointAugment
public import JointColumns
public import JointKill

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial Block Block.Joint

variable {m t : ℕ} {V K J W D : Type} [Field K] [AddCommGroup W] [Module K W]
  {I : Finset (Fin m)}

/-- A physical rectangle, with an arbitrary finite low region. The high axes
are precisely those outside `I`; their alphabets can have different sizes. -/
structure Box (I : Finset (Fin m)) (V : Type) where
  low : Finset (Row I V)
  side : {a // a ∉ I} → ℕ
  letter : ∀ i, Fin (side i) ↪ V
  c : Rect side

namespace Box
variable (B : Box I V)

def place (r : Rect B.side) : Col I V := fun i => B.letter i (r i)

def point (r : Rect B.side) (x : Row I V) := combine I x (B.place r)

def rows (T : D → Table (Fin m) V K) (d : D) (r : Rect B.side) (x : ↥B.low) : K :=
  T d (B.point r x.val)

/-- This comparison is the only use of the physical pivot order. -/
def Earlier [LinearOrder J] (e : (Fin m → V) ≃ J) : Prop :=
  ∀ r, r ≠ B.c → ∀ x y : ↥B.low, e (B.point r x.val) < e (B.point B.c y.val)

def project (Q : (↥B.low → K) →ₗ[K] W) : (Row I V → K) →ₗ[K] W where
  toFun v := Q (fun x => v x.val)
  map_add' v w := Q.map_add (fun x => v x.val) (fun x => w x.val)
  map_smul' a v := Q.map_smul a (fun x => v x.val)

variable [Fintype V] (G : System (univ : Finset (Fin m)) V K t)

def localSpace (b : V) (Q : (↥B.low → K) →ₗ[K] W) : Submodule K W :=
  Submodule.span K (Set.range fun l => B.project Q ((locals G I b).col l))

/-- The actual contribution of a nonlocal generator, with the same multiplier
on every high slice. -/
def remote (Q : (↥B.low → K) →ₗ[K] W) (j : Remote G I)
    (u : Table (Fin m) V K) (r : Rect B.side) : W :=
  B.project Q (fun x => (G.g j * u) (B.point r x))

/-- The separator slice factors through restriction followed by `Q`. -/
def Factors (f : Table (Fin m) V K) (Q : (↥B.low → K) →ₗ[K] W) (l : Dual K W) : Prop :=
  ∀ v : Row I V → K, l (B.project Q v) = ∑ x, f (B.point B.c x) * v x

variable {G} {f : Table (Fin m) V K} {Q : (↥B.low → K) →ₗ[K] W} {l : Dual K W}

/-- Local columns are annihilated by the fixed functional at one high tuple.
The fully fixed extra line of the augmented system is never a local column. -/
theorem kills_local (outside : ∃ a, a ∉ I) (kill : KillsProper G f)
    (fac : B.Factors f Q l) (b : V) : B.localSpace G b Q ≤ l.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,r⟩,rfl⟩
  change l (B.project Q ((locals G I b).col (j,r))) = 0
  rw [fac]
  let idx : Fin m → V → ℕ := fun _ _ => 1
  let z : High idx I 0 := ⟨B.place B.c,fun _ => Nat.zero_lt_one⟩
  have h := kill.column_zero (idx := idx) (H := 0) outside b j r
    (fun w => if w = z then 1 else 0)
  rw [sum_eq_single z] at h
  · simp only [ite_true,mul_one] at h
    exact h
  · intro w _ hw; simp [hw]
  · simp

omit [Fintype V] in
private theorem pivot_slice [Fintype J] [LinearOrder J] {e : (Fin m → V) ≃ J}
    (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e) (early : B.Earlier e)
    (nz : ∃ x : ↥B.low, f (B.point B.c x.val) ≠ 0) :
    ∃ g ∈ G.space, (∑ x : ↥B.low, f (B.point B.c x.val) * g (B.point B.c x.val)) ≠ 0 ∧
      ∀ r, r ≠ B.c → ∀ x : ↥B.low, g (B.point r x.val) = 0 := by
  let s := univ.filter fun x : ↥B.low => f (B.point B.c x.val) ≠ 0
  obtain ⟨x,hx⟩ := nz
  obtain ⟨y,hy,last⟩ := exists_max_image s (fun x => e (B.point B.c x.val))
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have ne := (mem_filter.mp hy).2
  obtain ⟨g,hg,zero⟩ := mem_probePivots.mp (supp _ ne)
  have van (a) (h : e a < e (B.point B.c y.val)) : g.val a = 0 := by
    have z : g.val (e.symm (e a)) = 0 := zero _ h
    rwa [Equiv.symm_apply_apply] at z
  refine ⟨g.val,g.property,?_,fun r hr u => van _ (early r hr u y)⟩
  rw [sum_eq_single y]
  · apply mul_ne_zero ne
    change g.val (e.symm (e (B.point B.c y.val))) ≠ 0 at hg
    rwa [Equiv.symm_apply_apply] at hg
  · intro u _ hu
    by_cases h : f (B.point B.c u.val) = 0
    · rw [h,zero_mul]
    apply mul_eq_zero_of_right
    apply van
    refine lt_of_le_of_ne (last u (mem_filter.mpr ⟨mem_univ _,h⟩)) ?_
    intro he
    have eq := (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm.injective
      (show (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm (u.val,B.place B.c) =
        (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm (y.val,B.place B.c) from
          e.injective he)
    exact hu (Subtype.ext (congrArg Prod.fst eq))
  · simp

/-- A column presentation of the physical system. Redundant columns are allowed. -/
def Presents [Fintype D] (T : D → Table (Fin m) V K) (U : Submodule K (Table (Fin m) V K)) : Prop :=
  ∀ g, g ∈ U ↔ ∃ a : D → K, ∀ x, g x = ∑ d, T d x * a d

omit [Fintype V] in
theorem presents_basis [Fintype D] (E : Basis D K G.space) :
    Presents (fun d => (E d).val) G.space := by
  have eq (a : D → K) (x) : (∑ d, a d • E d : G.space).val x = ∑ d, (E d).val x * a d := by
    change G.space.subtype (∑ d, a d • E d) x = _
    simp [mul_comm]
  intro g
  constructor
  · intro hg
    exact ⟨E.repr ⟨g,hg⟩,fun x => by rw [← eq,E.sum_repr]⟩
  · rintro ⟨a,ha⟩
    rw [show g = (∑ d, a d • E d : G.space).val from funext fun x => (ha x).trans (eq a x).symm]
    exact Subtype.property _

/-- The local span absorbs exactly the projected local part of a physical lift. -/
theorem split (b : V) (Q : (↥B.low → K) →ₗ[K] W) (u : Fin t → Table (Fin m) V K)
    (hu : ∀ j, On (G.D j) (u j)) (r : Rect B.side) :
    B.project Q (fun x => (∑ j, G.g j * u j) (B.point r x)) -
      ∑ j : Remote G I, B.remote G Q j (u j) r ∈ B.localSpace G b Q := by
  let a (k : Fin t × Row I V) := u k.1 (combine I k.2 (B.place r))
  let A := ∑ k, a k • (locals G I b).col k
  have eq : (fun x => (∑ j, G.g j * u j) (B.point r x)) =
      A + ∑ j : Remote G I, fun x => (G.g j * u j) (B.point r x) := by
    funext x
    unfold point
    rw [← split_eval G b u hu x (B.place r)]
    simp only [A,a,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
      Pi.mul_apply,mul_comm]
  rw [eq,map_add,map_sum,map_sum]
  unfold remote
  rw [add_sub_cancel_right]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

/-- Localization for an augmented system, with a common high rectangle and
linear low projection. The output multipliers are on the original free axes. -/
theorem locate [Fintype D] [Fintype J] [LinearOrder J] {e : (Fin m → V) ≃ J}
    (T : D → Table (Fin m) V K) (pres : Presents T G.space) (best : MaxOff B.c (B.rows T))
    (outside : ∃ a, a ∉ I) (kill : KillsProper G f) (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e)
    (early : B.Earlier e) (nz : ∃ x : ↥B.low, f (B.point B.c x.val) ≠ 0)
    (fac : B.Factors f Q l) (b : V) :
    ∃ q : MvPolynomial (Var B.side) K, q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      ∃ (w : W) (u : Fin t → Table (Fin m) V K), w ∉ B.localSpace G b Q ∧
        (∀ j, On (G.D j) (u j)) ∧ ∀ r, (∏ i, v ⟨i,r i⟩) • w -
          ∑ j : Remote G I, B.remote G Q j (u j) r ∈ B.localSpace G b Q := by
  obtain ⟨g,hg,hit,zero⟩ := B.pivot_slice supp early nz
  obtain ⟨a,ha⟩ := (pres g).mp hg
  simp_rw [ha] at hit zero
  obtain ⟨q,hq,good⟩ := open_lifts B.c (B.rows T) (fun x => f (B.point B.c x.val)) best a hit zero
  refine ⟨q,hq,fun v hv => ?_⟩
  obtain ⟨w,d,ne,eq⟩ := good v hv
  let U : Table (Fin m) V K := fun x => ∑ i, T i x * d i
  obtain ⟨u,hu,he⟩ := (G.mem U).mp ((pres _).mpr ⟨d,fun _ => rfl⟩)
  refine ⟨Q w,u,?_,hu,fun r => ?_⟩
  · intro h
    have z : l (Q w) = 0 := B.kills_local outside kill fac b h
    let w' (x : Row I V) := if hx : x ∈ B.low then w ⟨x,hx⟩ else 0
    have proj : B.project Q w' = Q w := congrArg Q (funext fun x => dite_eq_left x.property)
    rw [← proj,fac] at z
    apply ne
    rw [← z,← sum_subset (subset_univ B.low)]
    · rw [sum_subtype B.low (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro x _
      simp [w',x.property]
    · intro x _ hx; simp [w',hx]
  have er : (∏ i, v ⟨i,r i⟩) • Q w = B.project Q (fun x => U (B.point r x)) := by
    rw [← map_smul]
    exact congrArg Q (funext (eq r))
  rw [er,he]
  exact B.split b Q u hu r

#check presents_basis
#print axioms presents_basis
#check kills_local
#print axioms kills_local
#check locate
#print axioms locate
end Box
end SliceCore.Corner.Locate
