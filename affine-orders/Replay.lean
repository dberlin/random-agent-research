module

public import AffineOrders
public import SeparateProbes
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Concrete forms of gluing and planting. The only input concerning the order
is the behavior of actual winning records when their observations replay. -/
namespace AffineOrders
open Module
open scoped Classical
noncomputable section

structure Replay (L X K : Type) (agree : L → X → X → Prop) where
  key : X → K
  path : K → L
  prior : K → K → Prop
  asym : ∀ {i j}, prior i j → ¬ prior j i
  order : X → K → ℕ
  inj : ∀ z, Function.Injective (order z)
  first : ∀ x j, order x (key x) ≤ order x j
  stable : ∀ {x y z}, agree (path (key x)) x z → agree (path (key y)) y z →
    (prior (key x) (key y) ↔ order z (key x) < order z (key y))

theorem Rank.meet_eq {L : Type} [Lattice L] [OrderBot L] (r : Rank L) {F A B : L}
    (h : r.loss F A B = 0) : (F ⊔ A) ⊓ (F ⊔ B) = F := by
  by_contra ne
  have l := lt_of_le_of_ne (le_inf (le_sup_left : F ≤ F ⊔ A) (le_sup_left : F ≤ F ⊔ B))
    (Ne.symm ne)
  rw [r.intersection] at h
  linarith [r.gap l]

section Restriction
variable {L X K : Type} [Lattice L] [OrderBot L] {r : Rank L}

/-- The observation lattice above an initial restriction, with its rank subtracted. -/
def Rank.above (r : Rank L) (F : L) : Rank (Set.Ici F) where
  d A := r.d A.val - r.d F
  zero := sub_self _
  gap := by
    intro A B lt
    linarith [r.gap (show A.val < B.val from lt)]
  modular := by
    intro A B
    rw [Set.Ici.coe_sup, Set.Ici.coe_inf]
    linarith [r.modular A.val B.val]

theorem Model.stabilize_inside [Fintype L] [Fintype X] (m : Model r X K)
    (F : L) (b : X) {t : ℕ}
    (width : ∀ x, m.same F b x → r.inc F (m.W x) ≤ t) :
    ∃ A x, F ≤ A ∧ m.same F b x ∧ r.d A - r.d F ≤ 42 * (t : ℝ)^2 ∧ m.Fixed A x := by
  let D := {x : X // m.same F b x}
  let n : Model (r.above F) D K := {
    same := fun A x y => m.same A.val x.val y.val
    refl := fun _ _ => m.refl _ _
    sym := fun h => m.sym h
    trans := fun h l => m.trans h l
    down := fun l h => m.down l h
    join := fun h l => m.join h l
    glue := by
      intro G A B x y h e
      have l : r.loss G.val A.val B.val = 0 := by
        simp only [Rank.loss, Rank.inc, Rank.above, Set.Ici.coe_sup] at e ⊢
        linarith
      obtain ⟨z,hz,ha,hb⟩ := m.glue h l
      exact ⟨⟨z, m.trans x.property (m.down G.property hz)⟩, hz, ha, hb⟩
    key := fun x => m.key x.val
    path := fun k => ⟨F ⊔ m.path k, le_sup_left⟩
    prior := m.prior
    asym := m.asym
    order := fun x => m.order x.val
    inj := fun x => m.inj x.val
    first := fun x => m.first x.val
    stable := fun h l => m.stable (m.down le_sup_right h) (m.down le_sup_right l)
  }
  obtain ⟨A,x,ha,fix⟩ := n.stabilize (t := t) ⟨b,m.refl _ _⟩
    (fun x => width x.val x.property)
  refine ⟨A.val,x.val,A.property,x.property,ha,fun y hy => ?_⟩
  exact fix ⟨y,m.trans x.property (m.down A.property hy)⟩ hy

end Restriction

namespace Adaptive
open Separate Finset
variable {L X Q Y K : Type} [Fintype X] [Fintype K] [Nonempty K]
  {view : X → Q → Y} (P : Private view K)

/-- Keep only records which win somewhere. Distinct paths of one key must
still have different ranks, including on inputs where they cannot replay. -/
abbrev Winners := Set.range P.winner

def active (z : X) (a : Winners P) := a.val = P.record z a.val.1

def index (z : X) (a : Winners P) : ℕ :=
  let _ : Fintype (Winners P) := Fintype.ofFinite _
  if active P z a then P.rank z a.val.1
  else Fintype.card K + 1 + (Fintype.equivFin (Winners P) a).val

omit [Fintype X] [Nonempty K] in
private theorem bounded (z : X) (k : K) : P.rank z k ≤ Fintype.card K :=
  (card_filter_le _ _).trans_eq card_univ

theorem injective (z : X) : Function.Injective (index P z) := by
  intro a b h
  unfold index at h
  dsimp only at h
  split_ifs at h with ha hb hb
  · have e := P.inj z h
    exact Subtype.ext (ha.trans ((congrArg (P.record z) e).trans hb.symm))
  · have := bounded P z a.val.1; omega
  · have := bounded P z b.val.1; omega
  · let _ : Fintype (Winners P) := Fintype.ofFinite _
    exact (Fintype.equivFin (Winners P)).injective
      (Fin.ext (Nat.add_left_cancel h))

def win (x : X) : Winners P := ⟨P.winner x, x, rfl⟩

def replay [DecidableEq Q] (path : Transcript Q Y → L) (agree : L → X → X → Prop)
    (force : ∀ x z, agree (path (P.winner x).2) x z →
      ∀ i ∈ rows (P.winner x).2, view x i = view z i) :
    Replay L X (Winners P) agree where
  key := win P
  path a := path a.val.2
  prior a b := P.beats a.val b.val ∧ ¬ P.beats b.val a.val
  asym h g := h.2 g.1
  order := index P
  inj := injective P
  first := by
    intro x a
    have h : active P x (win P x) := rfl
    unfold index
    dsimp only
    rw [ite_eq_left h]
    split
    · exact P.first _ _
    · exact (bounded P x _).trans (by omega)
  stable := by
    intro x y z hx hy
    have a : active P z (win P x) := P.stable (force x z hx)
    have b : active P z (win P y) := P.stable (force y z hy)
    unfold index
    dsimp only
    rw [ite_eq_left a, ite_eq_left b]
    change (P.beats (P.winner x) (P.winner y) ∧ ¬ P.beats (P.winner y) (P.winner x)) ↔
      P.rank z (P.least x) < P.rank z (P.least y)
    rw [P.stable (force x z hx), P.stable (force y z hy)]
    change (P.before z _ _ ∧ ¬ P.before z _ _) ↔ _
    rw [P.rank_lt, P.rank_lt]
    exact ⟨And.left,fun h => ⟨h,h.asymm⟩⟩

end Adaptive

#print axioms Model.stabilize_inside
#print axioms Adaptive.replay

namespace Linear
variable {𝕜 V K : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

def dimension : Rank (Submodule 𝕜 V) where
  d A := finrank 𝕜 A
  zero := by simp
  gap := by
    intro A B h
    exact_mod_cast (show finrank 𝕜 A + 1 ≤ finrank 𝕜 B from Submodule.finrank_lt_finrank_of_lt h)
  modular := by
    intro A B
    rw [add_comm]; exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

omit [FiniteDimensional 𝕜 V] in
def agree (A : Submodule 𝕜 V) (x y : Dual 𝕜 V) := ∀ v ∈ A, x v = y v

theorem glue {F A B : Submodule 𝕜 V} {x y : Dual 𝕜 V} (h : agree F x y)
    (e : dimension.loss F A B = 0) : ∃ z, agree F x z ∧ agree A x z ∧ agree B y z := by
  have m : y - x ∈ F.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv; exact sub_eq_zero.mpr (h v hv).symm
  rw [← dimension.meet_eq e, Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at m
  obtain ⟨a,ha,b,hb,l⟩ := m
  rw [Submodule.mem_dualAnnihilator] at ha hb
  have u : agree (F ⊔ A) x (x + a) := by
    intro v hv; simp [ha v hv]
  refine ⟨x+a,fun v hv => u v ((le_sup_left : F ≤ F ⊔ A) hv),
    fun v hv => u v ((le_sup_right : A ≤ F ⊔ A) hv),?_⟩
  intro v hv
  have q := LinearMap.congr_fun l v
  rw [LinearMap.add_apply, LinearMap.sub_apply, hb v ((le_sup_right : B ≤ F ⊔ B) hv), add_zero] at q
  rw [LinearMap.add_apply, q, add_sub_cancel]

variable (c : Replay (Submodule 𝕜 V) (Dual 𝕜 V) K agree)

def model : Model (dimension (𝕜 := 𝕜) (V := V)) (Dual 𝕜 V) K where
  same := agree
  refl := fun _ _ _ _ => rfl
  sym := fun h v hv => (h v hv).symm
  trans := fun h l v hv => (h v hv).trans (l v hv)
  down := fun l h v hv => h v (l hv)
  join := by
    intro A B x y h k v hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, map_add, h a ha, k b hb]
  glue := glue
  key := c.key
  path := c.path
  prior := c.prior
  asym := c.asym
  order := c.order
  inj := c.inj
  first := c.first
  stable := c.stable

variable [Fintype 𝕜] [Fintype V]
local instance subspaces : Fintype (Submodule 𝕜 V) :=
  Fintype.ofInjective (fun A => (A : Set V)) SetLike.coe_injective
local instance forms : Fintype (Dual 𝕜 V) :=
  Fintype.ofInjective (fun f : Dual 𝕜 V => fun v => f v) (by intro f g h; ext v; exact congrFun h v)

theorem stabilize {t : ℕ} (width : ∀ x, finrank 𝕜 (c.path (c.key x)) ≤ t) :
    ∃ A : Submodule 𝕜 V, ∃ x, finrank 𝕜 A ≤ 42*t^2 ∧ ∀ y, agree A x y → c.key y = c.key x := by
  obtain ⟨A,x,h,f⟩ := (model c).stabilize (t := t) 0 (by
    intro x; change (finrank 𝕜 (c.path (c.key x)) : ℝ) ≤ t; exact_mod_cast width x)
  change (finrank 𝕜 A : ℝ) ≤ 42*(t : ℝ)^2 at h
  exact ⟨A,x,by exact_mod_cast h,f⟩

/-- The rows may be any spanning family of evaluation points, in particular a basis. -/
theorem avoidance {J : Type} {t : ℕ} (width : ∀ x, finrank 𝕜 (c.path (c.key x)) ≤ t)
    (row : J → V) (spans : ∀ A : Submodule 𝕜 V, (∀ j, row j ∈ A) → A = ⊤)
    (out : K → 𝕜) (sound : ∀ x j, x (row j) ≠ out (c.key x)) : finrank 𝕜 V ≤ 42*t^2 := by
  obtain ⟨A,x,h,f⟩ := stabilize c width
  by_contra! l
  obtain ⟨j,hj⟩ : ∃ j, row j ∉ A := by
    by_contra! all
    rw [spans A all, finrank_top] at h
    omega
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hj
  push Not at hj
  obtain ⟨p,hp,nz⟩ := hj
  rw [Submodule.mem_dualAnnihilator] at hp
  let a := (out (c.key x) - x (row j)) / p (row j)
  have e : agree A x (x + a • p) := by intro v hv; simp [hp v hv]
  apply sound (x + a • p) j
  rw [f _ e, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ nz,
    add_sub_cancel]

#print axioms stabilize
#print axioms avoidance

open Separate
variable [Fintype K] [Nonempty K]

/-- A private question consists of a linear part and an arbitrary offset. -/
def affine (x : V) (q : Dual 𝕜 V × 𝕜) := q.1 x + q.2

def observations (a : Transcript (Dual 𝕜 V × 𝕜) 𝕜) : Submodule 𝕜 (Dual 𝕜 V) :=
  Submodule.span 𝕜 (Prod.fst '' (rows a : Set (Dual 𝕜 V × 𝕜)))

def same (A : Submodule 𝕜 (Dual 𝕜 V)) (x y : V) := ∀ v ∈ A, v x = v y

variable (P : Private (affine (𝕜 := 𝕜) (V := V)) K)

def adaptive : Replay (Submodule 𝕜 (Dual 𝕜 V)) V (Adaptive.Winners P) same :=
  Adaptive.replay P observations same fun _ _ h i hi =>
    congrArg (· + i.2) (h i.1 (Submodule.subset_span ⟨i,hi,rfl⟩))

/-- Transport evaluation along the canonical identification with the double dual. -/
def onDual :
    Replay (Submodule 𝕜 (Dual 𝕜 V)) (Dual 𝕜 (Dual 𝕜 V)) (Adaptive.Winners P) agree :=
  let e := evalEquiv 𝕜 V
  let C := adaptive P
  have back {A : Submodule 𝕜 (Dual 𝕜 V)} {x y : Dual 𝕜 (Dual 𝕜 V)}
      (h : agree A x y) : same A (e.symm x) (e.symm y) := by
    change agree A (e (e.symm x)) (e (e.symm y))
    rwa [e.apply_symm_apply, e.apply_symm_apply]
  { key := fun x => C.key (e.symm x)
    path := C.path
    prior := C.prior
    asym := C.asym
    order := fun x => C.order (e.symm x)
    inj := fun x => C.inj (e.symm x)
    first := fun x => C.first (e.symm x)
    stable := fun h g => C.stable (back h) (back g) }

/-- Theorem 1. The initial equations are `v x = v b` for `v ∈ F`.
The rank increment is exactly the rank on their common translation space. -/
theorem adaptive_stabilize_inside (F : Submodule 𝕜 (Dual 𝕜 V)) (b : V) {t : ℕ}
    (width : ∀ x, same F b x →
      finrank 𝕜 ↥(F ⊔ observations (P.winner x).2) ≤ finrank 𝕜 F + t) :
    ∃ A : Submodule 𝕜 (Dual 𝕜 V), ∃ x, F ≤ A ∧ same F b x ∧
      finrank 𝕜 A ≤ finrank 𝕜 F + 42*t^2 ∧ ∀ y, same A x y → P.winner y = P.winner x := by
  let e := evalEquiv 𝕜 V
  let M := model (onDual P)
  have key (x : V) : (M.key (e x)).val = P.winner x := by
    change P.winner (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have cap (z) (hz : M.same F (e b) z) : dimension.inc F (M.W z) ≤ t := by
    obtain ⟨x,rfl⟩ := e.surjective z
    change (finrank 𝕜 ↥(F ⊔ observations (M.key (e x)).val.2) : ℝ) - finrank 𝕜 F ≤ t
    rw [key, sub_le_iff_le_add, add_comm]
    exact_mod_cast width x hz
  obtain ⟨A,z,sub,hz,small,fix⟩ := M.stabilize_inside F (e b) cap
  obtain ⟨x,rfl⟩ := e.surjective z
  refine ⟨A,x,sub,hz,?_,fun y hy => ?_⟩
  · change (finrank 𝕜 A : ℝ) - finrank 𝕜 F ≤ 42*(t : ℝ)^2 at small
    rw [sub_le_iff_le_add, add_comm] at small
    exact_mod_cast small
  · rw [← key y, ← key x, fix (e y) hy]

theorem adaptive_stabilize {t : ℕ}
    (width : ∀ x, finrank 𝕜 (observations (P.winner x).2) ≤ t) :
    ∃ A : Submodule 𝕜 (Dual 𝕜 V), ∃ x, finrank 𝕜 A ≤ 42*t^2 ∧
      ∀ y, same A x y → P.winner y = P.winner x := by
  obtain ⟨A,x,_,_,small,fix⟩ := adaptive_stabilize_inside P ⊥ 0 (t := t)
    (fun x _ => by rw [sup_eq_right.mpr bot_le]; simpa using width x)
  exact ⟨A,x,by simpa using small,fix⟩

omit [Fintype 𝕜] [Fintype V] in
private theorem restricted_rank (D : Submodule 𝕜 V) (W : Submodule 𝕜 (Dual 𝕜 V)) :
    finrank 𝕜 ↥(D.dualAnnihilator ⊔ W) =
      finrank 𝕜 D.dualAnnihilator + finrank 𝕜 (W.map D.dualRestrict) := by
  have ker : LinearMap.ker D.dualRestrict = D.dualAnnihilator := rfl
  have zero : D.dualAnnihilator.map D.dualRestrict = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro _ ⟨u,hu,rfl⟩
    exact LinearMap.mem_ker.mp (ker.symm ▸ hu)
  have l : D.dualAnnihilator ≤ D.dualAnnihilator ⊔ W := le_sup_left
  have h := LinearMap.finrank_range_add_finrank_ker (K := 𝕜)
    (V := ↥(D.dualAnnihilator ⊔ W)) (V₂ := Dual 𝕜 D)
    (D.dualRestrict.domRestrict (D.dualAnnihilator ⊔ W))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker,
    (Submodule.comapSubtypeEquivOfLe l).finrank_eq, Submodule.map_sup, zero,
    sup_eq_right.mpr bot_le, add_comm] at h
  exact h.symm

/-- Translation-space formulation: the initial affine space is `b + D`,
and the resulting subspace `x + E` has additional codimension at most `42t²`. -/
theorem affine_restriction (D : Submodule 𝕜 V) (b : V) {t : ℕ}
    (width : ∀ x, x - b ∈ D →
      finrank 𝕜 ((observations (P.winner x).2).map D.dualRestrict) ≤ t) :
    ∃ E : Submodule 𝕜 V, ∃ x, E ≤ D ∧ x - b ∈ D ∧ finrank 𝕜 D ≤ finrank 𝕜 E + 42*t^2 ∧
      ∀ v ∈ E, P.winner (x + v) = P.winner x := by
  have mem (x) (h : same D.dualAnnihilator b x) : x - b ∈ D := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := D),
      Submodule.mem_dualCoannihilator]
    intro f hf
    rw [map_sub, h _ hf, sub_self]
  obtain ⟨A,x,sub,hx,size,fix⟩ := adaptive_stabilize_inside P D.dualAnnihilator b (t := t)
    (fun x h => by rw [restricted_rank]; exact Nat.add_le_add_left (width x (mem x h)) _)
  refine ⟨A.dualCoannihilator,x,?_,mem _ hx,?_,fun v hv => fix _ ?_⟩
  · exact (Submodule.dualCoannihilator_anti sub).trans_eq
      Subspace.dualAnnihilator_dualCoannihilator_eq
  · have := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq A
    omega
  · intro f hf
    rw [map_add, (Submodule.mem_dualCoannihilator v).mp hv f hf, add_zero]

#print axioms affine_restriction

/-- Missing field elements in an ordinary table with arbitrary affine queries. -/
theorem adaptive_avoidance {N t : ℕ}
    (T : Private (affine (𝕜 := 𝕜) (V := Fin N → 𝕜)) K)
    (out : Record (Dual 𝕜 (Fin N → 𝕜) × 𝕜) 𝕜 K → 𝕜)
    (width : ∀ x, finrank 𝕜 (observations (T.winner x).2) ≤ t)
    (sound : ∀ x i, x i ≠ out (T.winner x)) : N ≤ 42*t^2 := by
  obtain ⟨A,x,small,fix⟩ := adaptive_stabilize T width
  by_contra! large
  have proper : A ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin] at small
    omega
  obtain ⟨p,hp,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.dualAnnihilator_eq_bot_iff.mp proper)
  obtain ⟨v,rfl⟩ := (evalEquiv 𝕜 (Fin N → 𝕜)).surjective p
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply ne
    rw [show v = 0 from funext h, map_zero]
  let a := (out (T.winner x) - x i) / v i
  have h : same A x (x + a • v) := by
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hp
    have zero : f v = 0 := hp f hf
    simp [zero]
  apply sound (x + a • v) i
  rw [fix _ h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi, add_sub_cancel]

#print axioms adaptive_stabilize_inside
#print axioms adaptive_stabilize
#print axioms adaptive_avoidance
end Linear

namespace Coordinate
variable {J Y K : Type} [DecidableEq J]

def count : Rank (Finset J) where
  d A := A.card
  zero := by simp
  gap := by
    intro A B l; exact_mod_cast (show A.card + 1 ≤ B.card from Finset.card_lt_card l)
  modular := by
    intro A B; rw [add_comm]; exact_mod_cast Finset.card_union_add_card_inter A B

def productAgree {B : J → Type} (A : Finset J) (x y : ∀ j, B j) := ∀ j ∈ A, x j = y j

def productModel {B : J → Type} (c : Replay (Finset J) ((j : J) → B j) K productAgree) :
    Model (count (J := J)) ((j : J) → B j) K where
  same := productAgree
  refl := fun _ _ _ _ => rfl
  sym := fun h v hv => (h v hv).symm
  trans := fun h l v hv => (h v hv).trans (l v hv)
  down := fun l h v hv => h v (l hv)
  join := by
    intro A B x y h k v hv
    exact (Finset.mem_union.mp hv).elim (h v) (k v)
  glue := by
    intro F A B x y h e
    refine ⟨fun i => if i ∈ B then y i else x i,?_,?_,?_⟩
    · intro i hi; dsimp; split <;> first | rfl | exact h i hi
    · intro i hi
      dsimp
      split
      next hb =>
        apply h; rw [← count.meet_eq e]
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hi,Finset.mem_union_right _ hb⟩
      next => rfl
    · intro i hi; simp [hi]
  key := c.key
  path := c.path
  prior := c.prior
  asym := c.asym
  order := c.order
  inj := c.inj
  first := c.first
  stable := c.stable

def agree (A : Finset J) (x y : J → Y) := productAgree (B := fun _ => Y) A x y

variable (c : Replay (Finset J) (J → Y) K agree)

def model : Model (count (J := J)) (J → Y) K := productModel (B := fun _ => Y) c

variable [Fintype J] [Fintype Y] [Nonempty Y]

theorem stabilize {t : ℕ} (width : ∀ x, (c.path (c.key x)).card ≤ t) :
    ∃ A : Finset J, ∃ x, A.card ≤ 42*t^2 ∧ ∀ y, agree A x y → c.key y = c.key x := by
  obtain ⟨A,x,h,f⟩ := (model c).stabilize (t := t) (fun _ => Classical.arbitrary Y) (by
    intro x; change ((c.path (c.key x)).card : ℝ) ≤ t; exact_mod_cast width x)
  change (A.card : ℝ) ≤ 42*(t : ℝ)^2 at h
  exact ⟨A,x,by exact_mod_cast h,f⟩

theorem avoidance {t : ℕ} (width : ∀ x, (c.path (c.key x)).card ≤ t)
    (out : K → Y) (sound : ∀ x j, x j ≠ out (c.key x)) : Fintype.card J ≤ 42*t^2 := by
  obtain ⟨A,x,h,f⟩ := stabilize c width
  by_contra! l
  obtain ⟨j,hj⟩ : ∃ j, j ∉ A := by
    by_contra! all
    rw [Finset.eq_univ_of_forall all, Finset.card_univ] at h
    omega
  let y := Function.update x j (out (c.key x))
  have e : agree A x y := by
    intro i hi; exact (Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) _ _).symm
  apply sound y j; rw [f _ e]; exact Function.update_self _ _ _

#print axioms stabilize
#print axioms avoidance

open Separate Finset
variable [Fintype K] [Nonempty K] (P : Private (id : (J → Y) → J → Y) K)

def adaptive : Replay (Finset J) (J → Y) (Adaptive.Winners P) agree :=
  Adaptive.replay P rows agree (fun _ _ h => h)

section Product
variable {B : J → Type} [∀ j, Fintype (B j)] {Z : Type} (answer : ∀ j, B j → Z)
  (T : Private (fun (x : ∀ j, B j) j => answer j (x j)) K)

/-- Theorem 2 for heterogeneous alphabets. For full answers use `Z := Sigma B`
and `answer := Sigma.mk`. Order axioms are required only on the actual product. -/
theorem product_stabilize_inside (F : Finset J) (b : ∀ j, B j) {t : ℕ}
    (width : ∀ x, productAgree F b x → (rows (T.winner x).2 \ F).card ≤ t) :
    ∃ A x, F ⊆ A ∧ productAgree F b x ∧ (A \ F).card ≤ 42*t^2 ∧
      ∀ y, productAgree A x y → T.winner y = T.winner x := by
  let C := Adaptive.replay T rows (productAgree (B := B))
    (fun _ _ h i hi => congrArg (answer i) (h i hi))
  let M := productModel C
  have cap (x) (hx : M.same F b x) : count.inc F (M.W x) ≤ t := by
    change ((F ∪ rows (T.winner x).2).card : ℝ) - F.card ≤ t
    rw [sub_le_iff_le_add]
    have eq : F ∪ rows (T.winner x).2 = (rows (T.winner x).2 \ F) ∪ F := by
      ext; simp; tauto
    rw [eq]
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (width x hx) F.card)
  obtain ⟨A,x,sub,hx,small,fix⟩ := M.stabilize_inside F b cap
  refine ⟨A,x,sub,hx,?_,fun y hy => congrArg Subtype.val (fix y hy)⟩
  change (A.card : ℝ) - F.card ≤ 42*(t : ℝ)^2 at small
  rw [sub_le_iff_le_add] at small
  have h : A.card ≤ 42*t^2 + F.card := by exact_mod_cast small
  have := card_sdiff_add_card_eq_card sub
  omega

theorem product_stabilize [∀ j, Nonempty (B j)] {t : ℕ}
    (width : ∀ x, (rows (T.winner x).2).card ≤ t) :
    ∃ A : Finset J, ∃ x, A.card ≤ 42*t^2 ∧ ∀ y, productAgree A x y → T.winner y = T.winner x := by
  obtain ⟨A,x,_,_,size,fix⟩ := product_stabilize_inside answer T ∅
    (fun j => Classical.arbitrary (B j)) (t := t) (fun x _ => by simpa using width x)
  exact ⟨A,x,by simpa using size,fix⟩

#print axioms product_stabilize_inside
#print axioms product_stabilize
end Product

omit [Nonempty Y] in
theorem adaptive_stabilize_inside (F : Finset J) (b : J → Y) {t : ℕ}
    (width : ∀ x, agree F b x → (rows (P.winner x).2 \ F).card ≤ t) :
    ∃ A x, F ⊆ A ∧ agree F b x ∧ (A \ F).card ≤ 42*t^2 ∧
      ∀ y, agree A x y → P.winner y = P.winner x :=
  product_stabilize_inside (B := fun _ => Y) (fun _ => id) P F b width

theorem adaptive_stabilize {t : ℕ} (width : ∀ x, (rows (P.winner x).2).card ≤ t) :
    ∃ A : Finset J, ∃ x, A.card ≤ 42*t^2 ∧ ∀ y, agree A x y → P.winner y = P.winner x := by
  obtain ⟨A,x,small,fix⟩ := stabilize (adaptive P) (t := t) width
  exact ⟨A,x,small,fun y hy => congrArg Subtype.val (fix y hy)⟩

theorem adaptive_avoidance {t : ℕ} (width : ∀ x, (rows (P.winner x).2).card ≤ t)
    (out : Record J Y K → Y) (sound : ∀ x j, x j ≠ out (P.winner x)) :
    Fintype.card J ≤ 42*t^2 :=
  avoidance (adaptive P) width (fun a => out a.val) sound

#print axioms adaptive_stabilize_inside
#print axioms adaptive_stabilize
#print axioms adaptive_avoidance
end Coordinate
end
end AffineOrders
