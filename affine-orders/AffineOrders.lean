module

public import Flats

@[expose] public section

/-! A winning record consists of its key and its complete private transcript.
`same F x y` is agreement on the observations in F. `glue` is the independent
extension property, not a bound on the number of cells or records. -/
namespace AffineOrders
open Separate
open scoped Classical
noncomputable section
variable {L X K : Type} [Lattice L] [OrderBot L]

structure Model (r : Rank L) (X K : Type) where
  same : L → X → X → Prop
  refl : ∀ F x, same F x x
  sym : ∀ {F x y}, same F x y → same F y x
  trans : ∀ {F x y z}, same F x y → same F y z → same F x z
  down : ∀ {F A x y}, F ≤ A → same A x y → same F x y
  join : ∀ {F A x y}, same F x y → same A x y → same (F ⊔ A) x y
  glue : ∀ {F A B x y}, same F x y → r.loss F A B = 0 →
    ∃ z, same F x z ∧ same A x z ∧ same B y z
  key : X → K
  path : K → L
  prior : K → K → Prop
  asym : ∀ {i j}, prior i j → ¬ prior j i
  order : X → K → ℕ
  inj : ∀ z, Function.Injective (order z)
  first : ∀ x j, order x (key x) ≤ order x j
  stable : ∀ {x y z}, same (path (key x)) x z → same (path (key y)) y z →
    (prior (key x) (key y) ↔ order z (key x) < order z (key y))

namespace Model
variable {r : Rank L} (m : Model r X K) {F : L} {b x y z : X}

abbrev W (x : X) := m.path (m.key x)

def Fixed (F : L) (b : X) := ∀ x, m.same F b x → m.key x = m.key b

def Live (F : L) (b x : X) := m.same F b x ∧ ¬ m.W x ≤ F

theorem defeat (a : m.same (m.W y) y x) (ne : m.key x ≠ m.key y) :
    m.prior (m.key x) (m.key y) :=
  (m.stable (m.refl _ x) a).mpr (lt_of_le_of_ne (m.first x _) (fun h => ne (m.inj x h)))

theorem finished (none : ¬ ∃ x, m.Live F b x) : m.Fixed F b := by
  have low (x) (hx : m.same F b x) : m.W x ≤ F := by
    by_contra h; exact none ⟨x,hx,h⟩
  intro x hx
  by_contra ne
  exact m.asym (m.defeat (m.down (low b (m.refl _ _)) hx) ne)
    (m.defeat (m.down (low x hx) (m.sym hx)) (Ne.symm ne))

theorem joint (hx : m.same F b x) (hy : m.same F b y) (hz : m.same F b z)
    (a : r.loss F (m.W x) (m.W y) = 0)
    (c : r.loss F (m.W x ⊔ m.W y) (m.W z) = 0) :
    ∃ u, m.same (m.W x) x u ∧ m.same (m.W y) y u ∧ m.same (m.W z) z u := by
  obtain ⟨v,hv,vx,vy⟩ := m.glue (m.trans (m.sym hx) hy) a
  obtain ⟨u,_,uv,uz⟩ := m.glue (m.trans (m.sym hv) (m.trans (m.sym hx) hz)) c
  exact ⟨u,m.trans vx (m.down le_sup_left uv),m.trans vy (m.down le_sup_right uv),uz⟩

theorem distinct (hx : ¬ m.W x ≤ F) (a : r.loss F (m.W x) (m.W y) = 0) :
    m.key x ≠ m.key y := by
  intro e
  rw [show m.W y = m.W x by unfold W; rw [e], Rank.loss, sup_idem] at a
  linarith [r.unit hx]

def win (F : L) (x y : X) : ℝ :=
  if r.loss F (m.W x) (m.W y) = 0 then
    if m.prior (m.key x) (m.key y) then 1 else 0
  else 0

private theorem pair (F : L) (x y : X) : m.win F x y + m.win F y x ≤ 1 := by
  unfold win
  rw [r.loss_symm F (m.W y)]
  split
  · split_ifs with a c <;> first | exact (m.asym a c).elim | norm_num
  · norm_num

private theorem full (hx : m.Live F b x) (hy : m.Live F b y) :
    1 ≤ m.win F x y + m.win F y x + r.loss F (m.W x) (m.W y) := by
  unfold win
  rw [r.loss_symm F (m.W y)]
  split
  next a =>
    obtain ⟨u,_,ux,uy⟩ := m.glue (m.trans (m.sym hx.1) hy.1) a
    have ne := (m.inj u).ne (m.distinct hx.2 a)
    simp only [m.stable ux uy, m.stable uy ux, a, add_zero]
    split_ifs <;> first | omega | norm_num
  next a => simpa using r.loss_unit a

private theorem source {i j k : ℕ} (a : i ≠ j) (c : i ≠ k) (d : j ≠ k) :
    (1 : ℝ) ≤ (if i < j then 1 else 0) * (if i < k then 1 else 0) +
      (if j < k then 1 else 0) * (if j < i then 1 else 0) +
      (if k < i then 1 else 0) * (if k < j then 1 else 0) := by
  split_ifs <;> first | omega | norm_num

private theorem three (hx : m.Live F b x) (hy : m.Live F b y) (hz : m.Live F b z) :
    (m.win F x y + m.win F y x) * (1 - r.loss F (m.W x ⊔ m.W y) (m.W z)) ≤
      m.win F x y * m.win F x z + m.win F y z * m.win F y x + m.win F z x * m.win F z y := by
  have nn (i j) : 0 ≤ m.win F i j := by unfold win; split_ifs <;> norm_num
  have n := add_nonneg (add_nonneg (mul_nonneg (nn x y) (nn x z))
    (mul_nonneg (nn y z) (nn y x))) (mul_nonneg (nn z x) (nn z y))
  by_cases a : r.loss F (m.W x) (m.W y) = 0
  · by_cases c : r.loss F (m.W x ⊔ m.W y) (m.W z) = 0
    · obtain ⟨u,ux,uy,uz⟩ := m.joint hx.1 hy.1 hz.1 a c
      have side (i : X) (l : m.W i ≤ m.W x ⊔ m.W y) : r.loss F (m.W z) (m.W i) = 0 :=
        le_antisymm ((r.loss_mono F (m.W z) l).trans_eq ((r.loss_symm _ _ _).trans c))
          (r.nonneg _ _ _)
      have h := source ((m.inj u).ne (m.distinct hx.2 a))
        ((m.inj u).ne (m.distinct hz.2 (side x le_sup_left)).symm)
        ((m.inj u).ne (m.distinct hz.2 (side y le_sup_right)).symm)
      rw [c, sub_zero, mul_one]
      apply (m.pair F x y).trans
      have zx := side x le_sup_left
      have zy := side y le_sup_right
      have xz := (r.loss_symm _ _ _).trans zx
      have yz := (r.loss_symm _ _ _).trans zy
      have yx := (r.loss_symm _ _ _).trans a
      simpa only [win, m.stable ux uy, m.stable ux uz, m.stable uy uz, m.stable uy ux,
        m.stable uz ux, m.stable uz uy, a, yx, zx, zy, xz, yz, ite_true] using h
    · exact (mul_nonpos_of_nonneg_of_nonpos (add_nonneg (nn x y) (nn y x))
        (sub_nonpos.mpr (r.loss_unit c))).trans n
  · have d : r.loss F (m.W y) (m.W x) ≠ 0 := by rw [r.loss_symm]; exact a
    rw [show m.win F x y = 0 by simp [win,a], show m.win F y x = 0 by simp [win,d],
      add_zero,zero_mul]
    simpa only [show m.win F x y = 0 by simp [win,a], show m.win F y x = 0 by simp [win,d]] using n

private theorem lift (hx : m.Live F b x) (hy : m.Live F b y) (hz : m.Live F b z)
    (a : r.loss F (m.W x) (m.W y) = 0) (h : m.prior (m.key y) (m.key x)) :
    m.win F x z ≤ m.win F y z + r.loss F (m.W x ⊔ m.W y) (m.W z) := by
  by_cases c : r.loss F (m.W x ⊔ m.W y) (m.W z) = 0
  · obtain ⟨u,ux,uy,uz⟩ := m.joint hx.1 hy.1 hz.1 a c
    have e := (m.stable uy ux).mp h
    have yz : r.loss F (m.W y) (m.W z) = 0 := by
      rw [r.loss_symm]
      exact le_antisymm ((r.loss_mono F (m.W z) (le_sup_right : m.W y ≤ m.W x ⊔ m.W y)).trans_eq
        ((r.loss_symm _ _ _).trans c)) (r.nonneg _ _ _)
    simp only [win, m.stable ux uz, m.stable uy uz, c, yz, ite_true, add_zero]
    split_ifs <;> first | omega | norm_num
  · have l := r.loss_unit c
    unfold win; split_ifs <;> linarith

variable [Fintype L] [Fintype X] {t : ℕ}

omit [Fintype L] in
private theorem cheap {V : Type} [Fintype V] (p : Law V) (f : V → L)
    (h : ∀ i, p.avg (fun x => r.charge t F (f x) i) < 1)
    (U : L) (j : ℝ) (one : 1 ≤ j*t) (d : r.inc F U ≤ j*t) :
    p.avg (fun x => r.loss F U (f x)) < j/20 := by
  have z := h U
  simp only [Rank.charge, r.loss_symm F _ U, Law.scale] at z
  have den : (0 : ℝ) < max 1 (r.inc F U) := by positivity
  have q := max_le one d
  unfold Rank.scale at z
  rw [div_mul_eq_mul_div, div_lt_iff₀ den, one_mul] at z
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ t by positivity)
  nlinarith

private theorem select (ht : 0 < t) (width : ∀ x, r.inc F (m.W x) ≤ t)
    (live : ∃ x, m.Live F b x) :
    ∃ x, m.Live F b x ∧ ∃ p : Law L, ∀ y, m.Live F b y →
      r.loss F (m.W x) (m.W y) = 0 → m.prior (m.key y) (m.key x) →
      1 ≤ r.price t F p (m.W y) := by
  let V := {x // m.Live F b x}
  let f : V → L := fun x => m.W x.val
  let R : V → V → Prop := fun x y => r.loss F (f x) (f y) = 0 ∧ m.prior (m.key y.val) (m.key x.val)
  have : Nonempty V := ⟨⟨live.choose,live.choose_spec⟩⟩
  have hsmall (p : Law V) (h : ∀ i, p.avg (fun x => r.charge t F (f x) i) < 1) :
      (∀ x : V, p.avg (fun y => r.loss F (f x) (f y)) < 1/20) ∧
      (∀ x y : V, p.avg (fun z => r.loss F (f x ⊔ f y) (f z)) < 2/20) := by
    have l : (1 : ℝ) ≤ t := by exact_mod_cast ht
    constructor
    · intro x; apply cheap p f h _ 1 <;> simp [l, f, width]
    · intro x y; apply cheap p f h _ 2
      · linarith
      · have a := r.nonneg F (f x) (f y)
        unfold Rank.loss at a
        dsimp [f] at *; linarith [width x.val,width y.val]
  obtain ⟨x,p,h⟩ := blocker (fun x => r.charge t F (f x)) R (fun x y => m.win F x.val y.val)
    (fun x y => r.loss F (f x) (f y)) (fun x y z => r.loss F (f x ⊔ f y) (f z))
    (by intros; unfold win; split_ifs <;> norm_num)
    (fun x y => m.pair F x.val y.val) hsmall (fun x y => m.full x.property y.property)
    (fun x y z => m.three x.property y.property z.property)
    (fun x y a z => m.lift x.property y.property z.property a.1 a.2)
  exact ⟨x.val,x.property,p,fun y hy a c => h ⟨y,hy⟩ ⟨a,c⟩⟩

/-- Move the base point to the pivot and reduce the remaining energy of every winner. -/
private theorem step {g : L → ℝ} {k : ℕ} (good : r.Good F g t k)
    (width : ∀ x, r.inc F (m.W x) ≤ t) (live : ∃ x, m.Live F b x) :
    ∃ A x G, F ≤ A ∧ m.same F b x ∧ r.Good A G t (k+1) ∧ ∀ y, m.same A x y →
      r.energy A G (m.W y) + 1 ≤ r.energy F g (m.W y) := by
  have ht : 0 < t := by
    obtain ⟨x,hx⟩ := live
    have e := (r.unit hx.2).trans (width x)
    exact_mod_cast e
  obtain ⟨x,hx,p,pay⟩ := m.select ht width live
  obtain ⟨A,fa,new⟩ := good.freeze p (m.W x) (width x)
  have l : F ≤ A := le_sup_left.trans fa
  have u : m.W x ≤ A := le_sup_right.trans fa
  refine ⟨A,x,_,l,hx.1,new,fun y hy => good.drop p l _ (fun z => ?_)⟩
  have by' := m.trans hx.1 (m.down l hy)
  have e : r.loss F (m.W x) (m.W y) = 0 := by
    rw [r.loss_symm]; exact le_antisymm ((r.loss_mono _ _ u).trans_eq z) (r.nonneg _ _ _)
  have ne := m.distinct hx.2 e
  have beats := m.defeat (m.down u hy) ne.symm
  apply pay y ⟨by',?_⟩ e beats
  intro low
  exact m.asym beats (m.defeat (m.down (low.trans l) (m.sym hy)) ne)

/-- Codimension is charged relative to the ambient bottom observation. -/
theorem stabilize (b : X) (width : ∀ x, r.d (m.W x) ≤ t) :
    ∃ A x, r.d A ≤ 42 * (t : ℝ)^2 ∧ m.Fixed A x := by
  let done := ∃ A x, r.d A ≤ 42 * (t : ℝ)^2 ∧ m.Fixed A x
  have go (k : ℕ) (bound : k ≤ 2*t) : done ∨ ∃ F x g, r.Good F g t k ∧
      ∀ y, m.same F x y → r.energy F g (m.W y) + k ≤ 2 * t := by
    induction k with
    | zero =>
      refine Or.inr ⟨⊥,b,fun _ => 0,⟨?_,?_,?_,?_⟩,?_⟩
      · intros A B _ _; norm_num
      · exact fun _ _ _ => le_rfl
      · intro A a; simp only [sub_self]; exact sub_nonneg.mpr (r.mono a)
      · simp [r.zero]
      · intro y _; simp only [Rank.energy, sub_self, sub_zero, Nat.cast_zero, add_zero]
        linarith [(r.bounded ⊥ (m.W y)).trans (width y)]
    | succ k ih =>
      rcases ih (by omega) with d|⟨F,x,g,h,cap⟩
      · exact Or.inl d
      by_cases live : ∃ y, m.Live F x y
      · obtain ⟨A,y,G,l,a,c,e⟩ := m.step h (fun z => (r.bounded _ _).trans (width z)) live
        refine Or.inr ⟨A,y,G,c,fun z hz => ?_⟩
        push_cast; linarith [e z hz, cap z (m.trans a (m.down l hz))]
      · refine Or.inl ⟨F,x,?_,m.finished live⟩
        have l : (k : ℝ) ≤ 2*t := by exact_mod_cast (show k ≤ 2*t by omega)
        nlinarith [h.paid F, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) t)]
  rcases go (2*t) le_rfl with d|⟨F,x,g,h,cap⟩
  · exact d
  refine ⟨F,x,?_,m.finished ?_⟩
  · have e := h.paid F; push_cast at e; linarith
  · rintro ⟨y,hy⟩
    have e := cap y hy.1; push_cast at e
    linarith [h.lower (m.W y),r.unit hy.2]

theorem avoidance {Y J : Type} (b : X) (width : ∀ x, r.d (m.W x) ≤ t)
    (readRow : X → J → Y) (out : K → Y) (N : ℕ)
    (plant : ∀ A x y, r.d A < N → ∃ z j, m.same A x z ∧ readRow z j = y)
    (sound : ∀ z j, readRow z j ≠ out (m.key z)) : N ≤ 42 * t^2 := by
  obtain ⟨A,x,h,f⟩ := m.stabilize b width
  by_contra! e
  obtain ⟨z,j,hz,q⟩ := plant A x (out (m.key x)) (h.trans_lt (by exact_mod_cast e))
  exact sound z j (q.trans (congrArg out (f z hz).symm))

#print axioms stabilize
#print axioms avoidance
end Model
end
end AffineOrders
