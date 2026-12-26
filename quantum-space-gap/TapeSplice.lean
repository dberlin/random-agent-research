module
public import WordPencil
public import BoundaryCuts

/-! Splicing nearest-neighbor tape equations. At the cut after `x`, the
blocks at positions `|x|+1` and `|x|+2` (one-based) and the scalar at `none`
are shared. The two endmarkers therefore belong to opposite halves even
when either word is empty. -/

@[expose] public section
namespace QuantumSpaceGap.Tape
open Module
noncomputable section

variable {α : Type} {D : ℕ}

private abbrev Edge (D : ℕ) := Block D × Block D × Scalar
private abbrev Vars (n D : ℕ) := Fin (n * D) → Scalar
private abbrev Half (n D : ℕ) := Vars n D × Edge D

private def flatten {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n) :
    (ι → Scalar) ≃ₗ[Scalar] (Fin n → Scalar) :=
  LinearEquiv.funCongrLeft Scalar Scalar (Fintype.equivFinOfCardEq h).symm

private def blocks (n D : ℕ) : ((Fin n × Fin D) → Scalar) ≃ₗ[Scalar] Vars n D :=
  flatten (by simp)

private def pad (w : List α) (p : ℕ) : (Option (Index w D) → Scalar) →ₗ[Scalar] Block D where
  toFun v := padded w v p
  map_add' _ _ := by funext k; simp only [padded, Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext k; simp only [padded, Pi.smul_apply, RingHom.id_apply]; split <;> simp

private def segment (w : List α) (offset n : ℕ) :
    (Option (Index w D) → Scalar) →ₗ[Scalar] Vars n D :=
  (blocks n D).toLinearMap.comp (LinearMap.pi fun i : Fin n × Fin D =>
    (LinearMap.proj i.2).comp (pad w (offset + i.1.val)))

variable (x y : List α)

private def cut : (Option (Index (x ++ y) D) → Scalar) →ₗ[Scalar]
    Vars x.length D × Vars y.length D × Edge D :=
  (segment (x ++ y) 1 x.length).prod ((segment (x ++ y) (x.length + 3) y.length).prod
    ((pad (x ++ y) (x.length + 1)).prod
      ((pad (x ++ y) (x.length + 2)).prod (LinearMap.proj none))))

private def inside {n : ℕ} (i : Fin n) : Half n D →ₗ[Scalar] Block D :=
  LinearMap.pi fun k => (LinearMap.proj (i, k)).comp
    ((blocks n D).symm.toLinearMap.comp (LinearMap.fst _ _ _))

private def first {n : ℕ} : Half n D →ₗ[Scalar] Block D :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)

private def second {n : ℕ} : Half n D →ₗ[Scalar] Block D :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

-- Left coordinates start at the exterior zero; right coordinates at the last left block.
private def leftAt (n p : ℕ) : Half n D →ₗ[Scalar] Block D :=
  if p = 0 then 0 else if h : p - 1 < n then inside ⟨p-1, h⟩
  else if p = n + 1 then first else second

private def rightAt (n q : ℕ) : Half n D →ₗ[Scalar] Block D :=
  if q = 0 then first else if q = 1 then second
  else if h : q - 2 < n then inside ⟨q-2, h⟩ else 0

private theorem inside_segment (w : List α) (v : Option (Index w D) → Scalar)
    (offset n : ℕ) (i : Fin n) (e : Edge D) :
    inside i (segment w offset n v, e) = padded w v (offset + i.val) := by
  funext k
  simp only [inside, segment, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.proj_apply]
  rfl

variable (v : Option (Index (x ++ y) D) → Scalar)

private theorem leftAt_cut (p : ℕ) (hp : p ≤ x.length + 2) :
    leftAt x.length p ((cut x y v).1, (cut x y v).2.2) = padded (x ++ y) v p := by
  unfold leftAt
  split
  · subst p; funext k; simp [padded]
  split
  · change inside _ (segment (x ++ y) 1 x.length v, _) = _
    rw [inside_segment]
    congr 1
    simp only; omega
  split
  · subst p; rfl
  · have : p = x.length + 2 := by omega
    subst p; rfl

private theorem rightAt_cut (q : ℕ) :
    rightAt y.length q ((cut x y v).2.1, (cut x y v).2.2) =
      padded (x ++ y) v (x.length + 1 + q) := by
  unfold rightAt
  split
  · subst q; rfl
  split
  · subst q; rfl
  split
  · change inside _ (segment (x ++ y) (x.length + 3) y.length v, _) = _
    rw [inside_segment]
    congr 1
    simp only; omega
  · have h : ¬ x.length + 1 + q ≤ x.length + y.length + 2 := by omega
    funext k
    simp [padded, h]

private theorem cut_injective : Function.Injective (cut (D := D) x y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  funext a
  rcases a with _ | ⟨i, k⟩
  · exact congrArg (fun t => t.2.2.2.2) hu
  rw [← padded_at (x ++ y) u i k]
  by_cases h : i.val ≤ x.length
  · rw [← leftAt_cut x y u _ (by omega), hu]
    exact congrFun (map_zero (leftAt (D := D) x.length (i.val+1))) k
  · have he : i.val + 1 = x.length + 1 + (i.val - x.length) := by omega
    rw [he, ← rightAt_cut, hu]
    exact congrFun (map_zero (rightAt (D := D) y.length (i.val-x.length))) k

private theorem edge_dim : finrank Scalar (Edge D) = 2 * D + 1 := by
  simp only [Edge, Block, finrank_prod, finrank_pi, Fintype.card_fin, finrank_self]
  omega

private theorem cut_surjective : Function.Surjective (cut (D := D) x y) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (cut_injective x y)
  simp only [Vars, Index, finrank_prod, finrank_pi, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, List.length_append, Block, Edge, finrank_self, Nat.add_mul]
  omega

private def form (a : Fin D → ℝ) : Block D →ₗ[Scalar] Scalar where
  toFun := transfer a
  map_add' _ _ := by simp [transfer, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [transfer, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (T : Tape α D)

private def row {n : ℕ} (atPos : ℕ → Half n D →ₗ[Scalar] Block D)
    (s : Cell α) (i : ℕ) (k : Fin D) : Half n D →ₗ[Scalar] Scalar :=
  let b : Half n D →ₗ[Scalar] Scalar :=
    (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  coeffR (T.out s k) • b + ((LinearMap.proj k).comp (atPos (i+1)) -
    embed PowerSeries.X • ((form (T.left s k)).comp (atPos i) +
      (form (T.stay s k)).comp (atPos (i+1)) + (form (T.right s k)).comp (atPos (i+2))))

private theorem row_apply {n : ℕ} (atPos : ℕ → Half n D →ₗ[Scalar] Block D)
    (s : Cell α) (i : ℕ) (k : Fin D) (u : Half n D) :
    T.row atPos s i k u = T.localRow s u.2.2.2 (atPos i u) (atPos (i+1) u) (atPos (i+2) u) k :=
  rfl

private def leftSystem (w : List α) :
    Half w.length D →ₗ[Scalar] (Fin (w.length * D + D + 1) → Scalar) :=
  let rows : Half w.length D →ₗ[Scalar] (Option (Fin (w.length + 1) × Fin D) → Scalar) :=
    LinearMap.pi fun
      | none => (form T.start).comp (leftAt w.length 1)
      | some (i,k) => T.row (leftAt w.length) (symbol w i.val) i.val k
  (flatten (by simp [Nat.add_mul])).toLinearMap.comp rows

private def rightSystem (w : List α) :
    Half w.length D →ₗ[Scalar] (Fin (w.length * D + D) → Scalar) :=
  let rows : Half w.length D →ₗ[Scalar] (Fin (w.length + 1) × Fin D → Scalar) :=
    LinearMap.pi fun (i,k) => T.row (rightAt w.length) (symbol w (i.val+1)) i.val k
  (flatten (by simp [Nat.add_mul])).toLinearMap.comp rows

private def residual (w : List α) (u : Option (Index w D) → Scalar) (i : ℕ) : Block D :=
  T.localRow (symbol w i) (u none) (padded w u i) (padded w u (i+1)) (padded w u (i+2))

private theorem left_row (i : Fin (x.length + 1)) (k : Fin D) :
    T.row (leftAt x.length) (symbol x i.val) i.val k ((cut x y v).1, (cut x y v).2.2) =
      T.residual (x ++ y) v i.val k := by
  have hs : symbol x i.val = symbol (x ++ y) i.val := by
    cases h : i.val with
    | zero => rfl
    | succ j => rw [symbol, symbol, List.getElem?_append_left (by omega)]
  rw [row_apply, hs, leftAt_cut x y v _ (by omega), leftAt_cut x y v _ (by omega),
    leftAt_cut x y v _ (by omega)]
  rfl

private theorem right_row (i : Fin (y.length + 1)) (k : Fin D) :
    T.row (rightAt y.length) (symbol y (i.val+1)) i.val k ((cut x y v).2.1, (cut x y v).2.2) =
      T.residual (x ++ y) v (x.length + 1 + i.val) k := by
  have hs : symbol y (i.val+1) = symbol (x ++ y) (x.length + 1 + i.val) := by
    rw [show x.length + 1 + i.val = x.length + i.val + 1 by omega, symbol, symbol,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [row_apply, hs, rightAt_cut, rightAt_cut, rightAt_cut, ← Nat.add_assoc, ← Nat.add_assoc]
  rfl

private theorem left_zero :
    T.leftSystem x ((cut x y v).1, (cut x y v).2.2) = 0 ↔
      transfer T.start (padded (x ++ y) v 1) = 0 ∧
      ∀ i : Fin (x.length + 1), T.residual (x ++ y) v i.val = 0 := by
  simp only [leftSystem, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  have start : (form T.start).comp (leftAt x.length 1) ((cut x y v).1, (cut x y v).2.2) =
      transfer T.start (padded (x ++ y) v 1) := by
    rw [LinearMap.comp_apply, leftAt_cut x y v _ (by omega)]
    rfl
  constructor
  · intro h
    refine ⟨start.symm.trans (congrFun h none), fun i => ?_⟩
    funext k
    exact (T.left_row x y v i k).symm.trans (congrFun h (some (i,k)))
  · rintro ⟨hs, hr⟩
    funext a
    rcases a with _ | ⟨i,k⟩
    · exact start.trans hs
    · exact (T.left_row x y v i k).trans (congrFun (hr i) k)

private theorem right_zero :
    T.rightSystem y ((cut x y v).2.1, (cut x y v).2.2) = 0 ↔
      ∀ i : Fin (y.length + 1), T.residual (x ++ y) v (x.length + 1 + i.val) = 0 := by
  simp only [rightSystem, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h i
    funext k
    exact (T.right_row x y v i k).symm.trans (congrFun h (i,k))
  · intro h
    funext a
    exact (T.right_row x y v a.1 a.2).trans (congrFun (h a.1) a.2)

private theorem detected_splice :
    T.detected (x ++ y) ↔ good T.leftSystem T.rightSystem x y := by
  rw [detected_iff]
  have len : (x ++ y).length = x.length + y.length := List.length_append
  constructor
  · intro uniq l r e hl hr
    obtain ⟨u, hu⟩ := cut_surjective x y (l, r, e)
    have left := (T.left_zero x y u).mp (by rw [hu]; exact hl)
    have right := (T.right_zero x y u).mp (by rw [hu]; exact hr)
    have hz : u = 0 := by
      apply uniq u left.1
      intro i
      by_cases h : i.val ≤ x.length
      · exact left.2 ⟨i.val, by omega⟩
      · let j : Fin (y.length + 1) := ⟨i.val - (x.length + 1), by omega⟩
        have eq : x.length + 1 + j.val = i.val := by dsimp [j]; omega
        have rowEq := right j
        rw [eq] at rowEq
        exact rowEq
    rw [hz, map_zero] at hu
    simpa only [Prod.mk_eq_zero] using hu.symm
  · intro joint u hs hr
    have left := (T.left_zero x y u).mpr ⟨hs, fun i => hr ⟨i.val, by omega⟩⟩
    have right := (T.right_zero x y u).mpr (fun i => hr ⟨x.length + 1 + i.val, by omega⟩)
    obtain ⟨hl, hr', he⟩ := joint _ _ _ left right
    apply cut_injective x y
    rw [map_zero]
    exact Prod.ext hl (Prod.ext hr' he)

/-- After any fixed prefix that can be detected with some continuation,
one with fewer than `choose (2*D+1) D` additional letters suffices. -/
theorem short_continuation (z : List α) (success : ∃ w, T.detected (z ++ w)) :
    ∃ w, T.detected (z ++ w) ∧ w.length < (2 * D + 1).choose D :=
  boundary_continuation T.leftSystem T.rightSystem edge_dim T.detected
    (fun a b => T.detected_splice a b) z success

end
end QuantumSpaceGap.Tape
