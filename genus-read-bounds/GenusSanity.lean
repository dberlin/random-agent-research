import Mathlib
import Circuit

/-!
# Sanity checks for the combinatorial definition of the genus

* `orientableGenus_bot`: a graph without edges has genus `0`;
* `LCircuit.segGenus_single_row`: a single row of a layered circuit has genus `0`;
* `orientableGenus_top_fin_two`: the graph with one edge on two vertices has genus `0`;
* `triangleRotation_genus`, `orientableGenus_top_fin_three`: the triangle `K₃` has an explicit
  rotation system of genus `0`, hence genus `0`.
* `RotationSystem.one_le_genus_top_fin7`, `one_le_orientableGenus_top_fin7`: every rotation
  system of the complete graph `K₇` has genus at least `1` (faces have at least three darts),
  so `K₇` is not planar: the combinatorial genus is not identically `0`.
-/

namespace GenusReadBounds

/-! ## General helpers -/

/-- A rotation system of genus `0` witnesses that the graph has genus `0`. -/
theorem orientableGenus_eq_zero_of_genus_eq_zero {V : Type} {G : SimpleGraph V}
    (R : RotationSystem G) (h : R.genus = 0) : orientableGenus G = 0 :=
  Nat.eq_zero_of_le_zero
    ((ciInf_le' (fun R' : RotationSystem G => R'.genus) R).trans h.le)

/-- Euler-formula criterion for a rotation system to have genus `0`. -/
theorem RotationSystem.genus_eq_zero_of_le {V : Type} {G : SimpleGraph V} (R : RotationSystem G)
    (h : 2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet ≤ Nat.card V + R.faces + 1) :
    R.genus = 0 := by
  unfold RotationSystem.genus
  omega

/-! ## Graphs without edges -/

/-- Every rotation system of the edgeless graph has genus `0`: there are `|V|` components,
no edges, and `|V|` faces (one for each isolated vertex). -/
theorem RotationSystem.genus_bot {V : Type} (R : RotationSystem (⊥ : SimpleGraph V)) :
    R.genus = 0 := by
  have hE : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := by
    rw [SimpleGraph.edgeSet_bot]
    simp
  have hC : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
    refine (Nat.card_congr
      (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩)).symm
    · intro u v h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h)
    · intro c
      exact SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  have hI : Nat.card {v : V // ∀ u, ¬ (⊥ : SimpleGraph V).Adj v u} = Nat.card V :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h => h)
  apply RotationSystem.genus_eq_zero_of_le
  unfold RotationSystem.faces
  rw [hE, hC, hI]
  omega

/-- A graph without edges has genus `0`. -/
theorem orientableGenus_bot (V : Type) [Finite V] :
    orientableGenus (⊥ : SimpleGraph V) = 0 := by
  have : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d => d.adj⟩
  obtain ⟨R⟩ : Nonempty (RotationSystem (⊥ : SimpleGraph V)) :=
    ⟨{ σ := 1
       fst_σ := fun _ => rfl
       transitive := fun d => isEmptyElim d }⟩
  exact orientableGenus_eq_zero_of_genus_eq_zero R (RotationSystem.genus_bot R)

/-- A graph in which no two vertices are adjacent has genus `0`. -/
theorem orientableGenus_eq_zero_of_forall_not_adj {V : Type} [Finite V] (G : SimpleGraph V)
    (h : ∀ u v, ¬ G.Adj u v) : orientableGenus G = 0 := by
  have hG : G = ⊥ := eq_bot_iff.mpr fun u v huv => absurd huv (h u v)
  rw [hG]
  exact orientableGenus_bot V

/-- The subgraph induced on a single vertex has genus `0`. -/
theorem genusOn_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    genusOn G ({v} : Set V) = 0 := by
  have : Finite ({v} : Set V) := (Set.finite_singleton v).to_subtype
  show orientableGenus (G.induce ({v} : Set V)) = 0
  apply orientableGenus_eq_zero_of_forall_not_adj
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
  have hxy : G.Adj x y := hadj
  have hx' : x = v := hx
  have hy' : y = v := hy
  exact hxy.ne (hx'.trans hy'.symm)

/-! ## Rows of a layered circuit -/

/-- At most one row of a layered circuit: the induced graph has no edges, hence genus `0`. -/
theorem LCircuit.segGenus_eq_zero_of_le {Γ : Type} {n w : ℕ} (C : LCircuit Γ n w) {a b : ℕ}
    (hab : b ≤ a + 1) : C.segGenus a b = 0 := by
  have : Finite ((LCircuit.rows w a b : Finset (ℕ × Fin w)) : Set (ℕ × Fin w)) :=
    (Finset.finite_toSet _).to_subtype
  show orientableGenus
    (C.graph.induce ((LCircuit.rows w a b : Finset (ℕ × Fin w)) : Set (ℕ × Fin w))) = 0
  apply orientableGenus_eq_zero_of_forall_not_adj
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
  have hu1 : u ∈ Finset.Ico a b ×ˢ (Finset.univ : Finset (Fin w)) := hu
  have hv1 : v ∈ Finset.Ico a b ×ˢ (Finset.univ : Finset (Fin w)) := hv
  have hu2 := Finset.mem_Ico.mp (Finset.mem_product.mp hu1).1
  have hv2 := Finset.mem_Ico.mp (Finset.mem_product.mp hv1).1
  have h1 : C.graph.Adj u v := hadj
  have h2 : u ≠ v ∧ ((v.1 = u.1 + 1 ∧ u.2 ∈ (C.gate v.1 v.2).preds) ∨
      (u.1 = v.1 + 1 ∧ v.2 ∈ (C.gate u.1 u.2).preds)) := h1
  obtain ⟨-, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := h2
  · omega
  · omega

/-- A single row of a layered circuit is planar (it has no edges). -/
theorem LCircuit.segGenus_single_row {Γ : Type} {n w : ℕ} (C : LCircuit Γ n w) (a : ℕ) :
    C.segGenus a (a + 1) = 0 :=
  LCircuit.segGenus_eq_zero_of_le C le_rfl

/-- The empty range of rows has genus `0`. -/
theorem LCircuit.segGenus_self {Γ : Type} {n w : ℕ} (C : LCircuit Γ n w) (a : ℕ) :
    C.segGenus a a = 0 :=
  LCircuit.segGenus_eq_zero_of_le C (Nat.le_succ a)

/-! ## The single edge `K₂` and the triangle `K₃` -/

/-- The complete graph on `Fin m` has `m.choose 2` edges. -/
theorem card_edgeSet_top_fin (m : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin m)).edgeSet = m.choose 2 := by
  have h1 : Nat.card (⊤ : SimpleGraph (Fin m)).edgeSet
      = Fintype.card (⊤ : SimpleGraph (Fin m)).edgeSet := Nat.card_eq_fintype_card
  have h2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin m)
  rw [SimpleGraph.edgeFinset_card, Fintype.card_fin] at h2
  rw [h1]
  convert h2

/-- The complete graph on `Fin (m + 1)` has exactly one connected component. -/
theorem card_connectedComponent_top_fin (m : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin (m + 1))).ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr SimpleGraph.connected_top

theorem fin2_snd_unique : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide

/-- The (unique) rotation system of the graph with one edge on two vertices. -/
def edgeRotation : RotationSystem (⊤ : SimpleGraph (Fin 2)) where
  σ := 1
  fst_σ := fun _ => rfl
  transitive := fun d d' h => ⟨0, by
    rw [pow_zero, Equiv.Perm.one_apply]
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h
      (fin2_snd_unique d.fst d.snd d'.snd ((SimpleGraph.top_adj _ _).mp d.adj)
        (fun e => (SimpleGraph.top_adj _ _).mp d'.adj (h.symm.trans e))))⟩

/-- The rotation system of the single edge has genus `0`. -/
theorem edgeRotation_genus : edgeRotation.genus = 0 := by
  apply RotationSystem.genus_eq_zero_of_le
  have hC : Nat.card (⊤ : SimpleGraph (Fin 2)).ConnectedComponent = 1 :=
    card_connectedComponent_top_fin 1
  have hE : Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 :=
    (card_edgeSet_top_fin 2).trans (by decide)
  have hV : Nat.card (Fin 2) = 2 := Nat.card_fin 2
  omega

/-- The graph with one edge on two vertices has genus `0`. -/
theorem orientableGenus_top_fin_two : orientableGenus (⊤ : SimpleGraph (Fin 2)) = 0 :=
  orientableGenus_eq_zero_of_genus_eq_zero edgeRotation edgeRotation_genus

theorem fin3_ne_third : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b) := by decide

theorem fin3_third_third : ∀ a b : Fin 3, -(a + -(a + b)) = b := by decide

theorem fin3_eq_or_third : ∀ a b c : Fin 3, a ≠ b → a ≠ c → c = b ∨ c = -(a + b) := by
  decide

/-- In the triangle on `Fin 3`: the other dart with the same tail (`-(a + b)` is the third
vertex). -/
def triangleNext (d : (⊤ : SimpleGraph (Fin 3)).Dart) : (⊤ : SimpleGraph (Fin 3)).Dart :=
  ⟨(d.fst, -(d.fst + d.snd)),
    (SimpleGraph.top_adj _ _).mpr
      (fin3_ne_third d.fst d.snd ((SimpleGraph.top_adj _ _).mp d.adj))⟩

theorem triangleNext_involutive : Function.Involutive triangleNext := fun d =>
  SimpleGraph.Dart.ext _ _ (Prod.ext rfl (fin3_third_third d.fst d.snd))

/-- The rotation system of the triangle `K₃`: at each vertex the two darts are swapped. -/
def triangleRotation : RotationSystem (⊤ : SimpleGraph (Fin 3)) where
  σ := triangleNext_involutive.toPerm triangleNext
  fst_σ := fun _ => rfl
  transitive := fun d d' h => by
    have hd : d.fst ≠ d.snd := (SimpleGraph.top_adj _ _).mp d.adj
    have hd' : d.fst ≠ d'.snd := fun e => (SimpleGraph.top_adj _ _).mp d'.adj (h.symm.trans e)
    rcases fin3_eq_or_third d.fst d.snd d'.snd hd hd' with hc | hc
    · refine ⟨0, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply]
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h hc.symm)
    · refine ⟨1, ?_⟩
      rw [pow_one]
      show triangleNext d = d'
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h hc.symm)

/-- The rotation system of the triangle has genus `0` (it is the planar embedding). -/
theorem triangleRotation_genus : triangleRotation.genus = 0 := by
  apply RotationSystem.genus_eq_zero_of_le
  have hC : Nat.card (⊤ : SimpleGraph (Fin 3)).ConnectedComponent = 1 :=
    card_connectedComponent_top_fin 2
  have hE : Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 :=
    (card_edgeSet_top_fin 3).trans (by decide)
  have hV : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  have hF : 0 < triangleRotation.faces := by
    have d0 : (⊤ : SimpleGraph (Fin 3)).Dart :=
      ⟨(0, 1), (SimpleGraph.top_adj _ _).mpr (by decide)⟩
    have hq : 0 < Nat.card (Quot fun d d' : (⊤ : SimpleGraph (Fin 3)).Dart =>
        d' = triangleRotation.σ d.symm) :=
      Nat.card_pos_iff.mpr ⟨⟨Quot.mk _ d0⟩, inferInstance⟩
    unfold RotationSystem.faces
    exact Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  omega

/-- The triangle `K₃` has genus `0`. -/
theorem orientableGenus_top_fin_three : orientableGenus (⊤ : SimpleGraph (Fin 3)) = 0 :=
  orientableGenus_eq_zero_of_genus_eq_zero triangleRotation triangleRotation_genus

/-! ## A lower bound: the complete graph `K₇` is not planar -/

/-- The face permutation `d ↦ σ (reverse d)` of a rotation system. -/
def RotationSystem.faceMap {V : Type} {G : SimpleGraph V} (R : RotationSystem G)
    (d : G.Dart) : G.Dart :=
  R.σ d.symm

/-- The face permutation has no fixed point: a face is not bounded by a single dart. -/
theorem RotationSystem.faceMap_ne {V : Type} {G : SimpleGraph V} (R : RotationSystem G)
    (d : G.Dart) : R.faceMap d ≠ d := by
  intro h
  have h1 : d.snd = d.fst :=
    (R.fst_σ d.symm).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  exact d.adj.ne h1.symm

/-- If the rotation `σ` fixes no dart (no vertex of degree `1`), then no face is bounded by
exactly two darts. -/
theorem RotationSystem.faceMap_faceMap_ne {V : Type} {G : SimpleGraph V} (R : RotationSystem G)
    (hfix : ∀ d, R.σ d ≠ d) (d : G.Dart) : R.faceMap (R.faceMap d) ≠ d := by
  intro h
  have h1 : (R.σ d.symm).snd = d.symm.snd :=
    (R.fst_σ (R.σ d.symm).symm).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  have h2 : (R.σ d.symm).fst = d.symm.fst := R.fst_σ d.symm
  exact hfix d.symm (SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1))

/-- Darts in the same orbit of the face permutation bound the same face. -/
theorem RotationSystem.mk_faceMap_iterate {V : Type} {G : SimpleGraph V} (R : RotationSystem G)
    (k : ℕ) (d : G.Dart) :
    Quot.mk (fun d d' : G.Dart => d' = R.σ d.symm) (R.faceMap^[k] d) = Quot.mk _ d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs : Quot.mk (fun d d' : G.Dart => d' = R.σ d.symm) (R.faceMap^[k] d)
        = Quot.mk _ (R.faceMap (R.faceMap^[k] d)) := Quot.sound rfl
    exact hs.symm.trans ih

/-- If `σ` fixes no dart, every face is bounded by at least three darts:
`3 * (number of faces) ≤ number of darts`. -/
theorem RotationSystem.three_mul_card_faceQuot_le {V : Type} {G : SimpleGraph V}
    [Finite G.Dart] (R : RotationSystem G) (hfix : ∀ d, R.σ d ≠ d) :
    3 * Nat.card (Quot fun d d' : G.Dart => d' = R.σ d.symm) ≤ Nat.card G.Dart := by
  have key : ∀ (x : G.Dart) (i j : ℕ), i < j → j < 3 →
      R.faceMap^[i] x ≠ R.faceMap^[j] x := by
    intro x i j hij hj h
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have hj' : j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl
      · exact R.faceMap_ne x h.symm
      · exact R.faceMap_faceMap_ne hfix x h.symm
    · have hj' : j = 2 := by omega
      subst hj'
      exact R.faceMap_ne (R.faceMap x) h.symm
  have hinj : Function.Injective
      (fun p : Quot (fun d d' : G.Dart => d' = R.σ d.symm) × Fin 3 =>
        R.faceMap^[p.2.val] p.1.out) := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have h' : R.faceMap^[i.val] q.out = R.faceMap^[j.val] q'.out := h
    have e1 : Quot.mk (fun d d' : G.Dart => d' = R.σ d.symm) (R.faceMap^[i.val] q.out) = q :=
      (R.mk_faceMap_iterate i.val q.out).trans (Quot.out_eq q)
    have e2 : Quot.mk (fun d d' : G.Dart => d' = R.σ d.symm) (R.faceMap^[j.val] q'.out) = q' :=
      (R.mk_faceMap_iterate j.val q'.out).trans (Quot.out_eq q')
    have hqq : q = q' := e1.symm.trans ((congrArg (Quot.mk _) h').trans e2)
    subst hqq
    have hij : i = j := by
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact key q.out i.val j.val hlt j.isLt h'
      · exact key q.out j.val i.val hgt i.isLt h'.symm
    rw [hij]
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin] at hle
  omega

/-- The complete graph on `Fin m` has `2 * m.choose 2` darts. -/
theorem card_dart_top_fin (m : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin m)).Dart = 2 * m.choose 2 := by
  have h1 : Nat.card (⊤ : SimpleGraph (Fin m)).Dart
      = Fintype.card (⊤ : SimpleGraph (Fin m)).Dart := Nat.card_eq_fintype_card
  have h2 := SimpleGraph.dart_card_eq_twice_card_edges (⊤ : SimpleGraph (Fin m))
  have h3 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin m)
  rw [Fintype.card_fin] at h3
  rw [h1, h2, h3]

theorem fin7_third : ∀ a b : Fin 7, ∃ c : Fin 7, a ≠ c ∧ b ≠ c := by decide

theorem fin7_ne_succ : ∀ v : Fin 7, v ≠ v + 1 := by decide

/-- In `K₇` no rotation system fixes a dart (every vertex has degree `6`). -/
theorem RotationSystem.σ_ne_self_top_fin7 (R : RotationSystem (⊤ : SimpleGraph (Fin 7)))
    (d : (⊤ : SimpleGraph (Fin 7)).Dart) : R.σ d ≠ d := by
  intro h
  obtain ⟨c, hc1, hc2⟩ := fin7_third d.fst d.snd
  obtain ⟨k, hk⟩ := R.transitive d ⟨(d.fst, c), (SimpleGraph.top_adj _ _).mpr hc1⟩ rfl
  rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h k] at hk
  exact hc2 (congrArg (fun e : (⊤ : SimpleGraph (Fin 7)).Dart => e.snd) hk)

theorem card_isolated_top_fin7 :
    Nat.card {v : Fin 7 // ∀ u, ¬ (⊤ : SimpleGraph (Fin 7)).Adj v u} = 0 := by
  have : IsEmpty {v : Fin 7 // ∀ u, ¬ (⊤ : SimpleGraph (Fin 7)).Adj v u} :=
    ⟨fun ⟨v, hv⟩ => hv (v + 1) ((SimpleGraph.top_adj _ _).mpr (fin7_ne_succ v))⟩
  exact Nat.card_of_isEmpty

/-- **Every** rotation system of `K₇` has genus at least `1`: `V = 7`, `E = 21`, one
component, and at most `42 / 3 = 14` faces, so `(2 + 21 - 7 - F) / 2 ≥ 1`. -/
theorem RotationSystem.one_le_genus_top_fin7 (R : RotationSystem (⊤ : SimpleGraph (Fin 7))) :
    1 ≤ R.genus := by
  have hC : Nat.card (⊤ : SimpleGraph (Fin 7)).ConnectedComponent = 1 :=
    card_connectedComponent_top_fin 6
  have hE : Nat.card (⊤ : SimpleGraph (Fin 7)).edgeSet = 21 :=
    (card_edgeSet_top_fin 7).trans (by decide)
  have hV : Nat.card (Fin 7) = 7 := Nat.card_fin 7
  have hD : Nat.card (⊤ : SimpleGraph (Fin 7)).Dart = 42 :=
    (card_dart_top_fin 7).trans (by decide)
  have hQ := R.three_mul_card_faceQuot_le R.σ_ne_self_top_fin7
  have hI := card_isolated_top_fin7
  unfold RotationSystem.genus RotationSystem.faces
  omega

/-- The next vertex after `u` in the cyclic order of `Fin 7 \ {v}`. -/
def fin7Next (v u : Fin 7) : Fin 7 := if u + 1 = v then u + 2 else u + 1

/-- The previous vertex before `u` in the cyclic order of `Fin 7 \ {v}`. -/
def fin7Prev (v u : Fin 7) : Fin 7 := if u - 1 = v then u - 2 else u - 1

theorem fin7Next_ne : ∀ v u : Fin 7, v ≠ u → v ≠ fin7Next v u := by decide

theorem fin7Prev_ne : ∀ v u : Fin 7, v ≠ u → v ≠ fin7Prev v u := by decide

theorem fin7Prev_next : ∀ v u : Fin 7, v ≠ u → fin7Prev v (fin7Next v u) = u := by decide

theorem fin7Next_prev : ∀ v u : Fin 7, v ≠ u → fin7Next v (fin7Prev v u) = u := by decide

theorem fin7Next_cycle : ∀ v u u' : Fin 7, v ≠ u → v ≠ u' →
    ∃ k, k < 6 ∧ (fin7Next v)^[k] u = u' := by
  decide +kernel

/-- The rotation of the darts of `K₇` around their tails. -/
def k7Perm : Equiv.Perm (⊤ : SimpleGraph (Fin 7)).Dart where
  toFun d := ⟨(d.fst, fin7Next d.fst d.snd),
    (SimpleGraph.top_adj _ _).mpr
      (fin7Next_ne d.fst d.snd ((SimpleGraph.top_adj _ _).mp d.adj))⟩
  invFun d := ⟨(d.fst, fin7Prev d.fst d.snd),
    (SimpleGraph.top_adj _ _).mpr
      (fin7Prev_ne d.fst d.snd ((SimpleGraph.top_adj _ _).mp d.adj))⟩
  left_inv d := SimpleGraph.Dart.ext _ _
    (Prod.ext rfl (fin7Prev_next d.fst d.snd ((SimpleGraph.top_adj _ _).mp d.adj)))
  right_inv d := SimpleGraph.Dart.ext _ _
    (Prod.ext rfl (fin7Next_prev d.fst d.snd ((SimpleGraph.top_adj _ _).mp d.adj)))

theorem k7Perm_pow_toProd (k : ℕ) (d : (⊤ : SimpleGraph (Fin 7)).Dart) :
    ((k7Perm ^ k) d).toProd = (d.fst, (fin7Next d.fst)^[k] d.snd) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
    exact congrArg (fun p : Fin 7 × Fin 7 => (p.1, fin7Next p.1 p.2)) ih

/-- A rotation system of `K₇` (so that the infimum defining its genus is over a nonempty
family). -/
def k7Rotation : RotationSystem (⊤ : SimpleGraph (Fin 7)) where
  σ := k7Perm
  fst_σ := fun _ => rfl
  transitive := fun d d' h => by
    have hd : d.fst ≠ d.snd := (SimpleGraph.top_adj _ _).mp d.adj
    have hd' : d.fst ≠ d'.snd := fun e => (SimpleGraph.top_adj _ _).mp d'.adj (h.symm.trans e)
    obtain ⟨k, -, hk⟩ := fin7Next_cycle d.fst d.snd d'.snd hd hd'
    exact ⟨k, SimpleGraph.Dart.ext _ _ ((k7Perm_pow_toProd k d).trans (Prod.ext h hk))⟩

/-- The complete graph `K₇` is not planar: its genus is at least `1`.  (So the combinatorial
genus is not identically `0`.) -/
theorem one_le_orientableGenus_top_fin7 : 1 ≤ orientableGenus (⊤ : SimpleGraph (Fin 7)) := by
  have : Nonempty (RotationSystem (⊤ : SimpleGraph (Fin 7))) := ⟨k7Rotation⟩
  show 1 ≤ ⨅ R : RotationSystem (⊤ : SimpleGraph (Fin 7)), R.genus
  exact le_ciInf fun R => R.one_le_genus_top_fin7

/-! ## Every finite graph has a rotation system -/

/-- A finite type has a permutation acting on it as a single cycle: every element is reached
from every other one by a natural power. -/
theorem exists_perm_forall_pow_eq (F : Type) [Finite F] :
    ∃ τ : Equiv.Perm F, ∀ x y : F, ∃ k : ℕ, (τ ^ k) x = y := by
  obtain ⟨τ, hτ, -⟩ := (Set.finite_univ (α := F)).countable.exists_cycleOn
  exact ⟨τ, fun x y =>
    Equiv.Perm.IsCycleOn.exists_pow_eq' Set.finite_univ hτ (Set.mem_univ x) (Set.mem_univ y)⟩

/-- Glue permutations of the fibres of `f` into one permutation of the total space. -/
def fibrePerm {α β : Type} (f : α → β) (τ : ∀ b, Equiv.Perm {a : α // f a = b}) :
    Equiv.Perm α :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv f))

theorem fibrePerm_apply_coe {α β : Type} (f : α → β) (τ : ∀ b, Equiv.Perm {a : α // f a = b})
    (b : β) (x : {a : α // f a = b}) : fibrePerm f τ x.1 = (τ b x).1 := by
  obtain ⟨a, rfl⟩ := x
  rfl

theorem fibrePerm_pow_apply_coe {α β : Type} (f : α → β)
    (τ : ∀ b, Equiv.Perm {a : α // f a = b}) (k : ℕ) (b : β) (x : {a : α // f a = b}) :
    (fibrePerm f τ ^ k) x.1 = ((τ b ^ k) x).1 := by
  induction k with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, fibrePerm_apply_coe, pow_succ',
      Equiv.Perm.mul_apply]

/-- Every finite graph has a rotation system, so `orientableGenus` is a genuine minimum. -/
theorem nonempty_rotationSystem {V : Type} [Finite V] (G : SimpleGraph V) :
    Nonempty (RotationSystem G) := by
  have hfin : Finite G.Dart :=
    Finite.of_injective (SimpleGraph.Dart.toProd : G.Dart → V × V)
      SimpleGraph.Dart.toProd_injective
  choose τ hτ using fun v : V => exists_perm_forall_pow_eq {d : G.Dart // d.fst = v}
  refine ⟨{ σ := fibrePerm (fun d : G.Dart => d.fst) τ, fst_σ := ?_, transitive := ?_ }⟩
  · intro d
    have h := fibrePerm_apply_coe (fun d : G.Dart => d.fst) τ d.fst ⟨d, rfl⟩
    exact (congrArg (fun e : G.Dart => e.fst) h).trans (τ d.fst ⟨d, rfl⟩).2
  · intro d d' h
    obtain ⟨k, hk⟩ := hτ d'.fst ⟨d, h⟩ ⟨d', rfl⟩
    have h2 := fibrePerm_pow_apply_coe (fun d : G.Dart => d.fst) τ k d'.fst ⟨d, h⟩
    exact ⟨k, h2.trans (congrArg Subtype.val hk)⟩

/-- The orientable genus of a finite graph is attained by some rotation system. -/
theorem exists_rotationSystem_genus_eq {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ R : RotationSystem G, R.genus = orientableGenus G := by
  have hne : Nonempty (RotationSystem G) := nonempty_rotationSystem G
  obtain ⟨R, hR⟩ := Nat.sInf_mem (Set.range_nonempty fun R : RotationSystem G => R.genus)
  exact ⟨R, hR⟩

end GenusReadBounds
