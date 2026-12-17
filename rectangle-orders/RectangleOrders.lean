module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Large constant-winner rectangles for separately gathered records. -/

namespace RectangleOrders

open Finset

variable {I X R : Type*}

/-- The relation `allows v w` says that w may win while v is active.
It need not be complete on distinct records, nor transitive. -/
structure Model (I X R : Type*) where
  side : R → I → Finset X
  win : (I → X) → R
  active : ∀ x i, x i ∈ side (win x) i
  allows : R → R → Prop
  refl : ∀ v, allows v v
  antisymm : ∀ v w, allows v w → allows w v → v = w
  consistent : ∀ x v, (∀ i, x i ∈ side v i) → allows v (win x)

namespace Model

variable (M : Model I X R)

/-- The list need only contain every winner in the current box. -/
def Covers (D : I → Finset X) (S : Finset R) : Prop :=
  ∀ x, (∀ i, x i ∈ D i) → M.win x ∈ S

private theorem pivot (S : Finset R) (hs : S.Nonempty) :
    ∃ v ∈ S, ∃ T : Finset R, T.Nonempty ∧ 2 * T.card ≤ S.card + 1 ∧
      ∀ w ∈ S, M.allows v w → w ∈ T := by
  classical
  let a (v w : R) : ℕ := if M.allows v w then 1 else 0
  have pair (v w : R) : a v w + a w v ≤ 1 + if v = w then 1 else 0 := by
    unfold a
    by_cases h : M.allows v w
    · by_cases g : M.allows w v
      · rw [ite_eq_left h, ite_eq_left g, ite_eq_left (M.antisymm v w h g)]
      · rw [ite_eq_left h, ite_eq_right g]; omega
    · rw [ite_eq_right h]; split <;> omega
  have total : (∑ v ∈ S, 2 * ∑ w ∈ S, a v w) ≤ ∑ _v ∈ S, (S.card + 1) := by
    simp only [two_mul, sum_add_distrib]
    rw [sum_comm (f := a)] -- switch one copy in the double count below
    calc
      _ = ∑ v ∈ S, ∑ w ∈ S, (a v w + a w v) := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := a)]
      _ ≤ ∑ v ∈ S, ∑ w ∈ S, (1 + if v = w then 1 else 0) :=
        sum_le_sum fun v _ => sum_le_sum fun w _ => pair v w
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v hv
        rw [sum_add_distrib, sum_ite_eq_of_mem S v (fun _ => 1) hv]
        simp
  obtain ⟨v, hv, ht⟩ := exists_le_of_sum_le hs total
  refine ⟨v, hv, S.filter (M.allows v), ⟨v, mem_filter.mpr ⟨hv, M.refl v⟩⟩, ?_,
    fun w hw h => mem_filter.mpr ⟨hw, h⟩⟩
  rw [card_filter]
  exact ht

private theorem thin_cost {s d c b f : ℕ} (hs : 0 < s)
    (thin : s * c < d) (split : b + c = d)
    (recur : b ≤ (s - 1) * f) : d ≤ s * f := by
  have he : s - 1 + 1 = s := by omega
  rw [← he, add_mul, one_mul] at thin ⊢
  have hcf : c ≤ f := by
    by_contra! lt
    have := Nat.mul_le_mul_left (s - 1) lt.le
    omega
  omega

/-- One phase: a factor s in each side length suffices to halve s, rounded up. -/
theorem halve (D : I → Finset X) (S : Finset R) (hs : S.Nonempty) (hc : M.Covers D S) :
    ∃ (B : I → Finset X) (T : Finset R), T.Nonempty ∧ 2 * T.card ≤ S.card + 1 ∧
      M.Covers B T ∧ ∀ i, B i ⊆ D i ∧ (D i).card ≤ S.card * (B i).card := by
  classical
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    have hp := card_pos.mpr hs
    by_cases small : S.card ≤ 1
    · refine ⟨D, S, hs, by omega, hc, fun i => ⟨Subset.rfl, ?_⟩⟩
      simp [show S.card = 1 by omega]
    obtain ⟨v, hv, T, ht, half, keep⟩ := M.pivot S hs
    by_cases thick : ∀ i, (D i).card ≤ S.card * (D i ∩ M.side v i).card
    · refine ⟨fun i => D i ∩ M.side v i, T, ht, half, ?_,
        fun i => ⟨inter_subset_left, thick i⟩⟩
      intro x hx
      exact keep _ (hc x fun i => (mem_inter.mp (hx i)).1)
        (M.consistent x v fun i => (mem_inter.mp (hx i)).2)
    push Not at thick
    obtain ⟨j, thin⟩ := thick
    let A (i : I) := if i = j then D i \ M.side v i else D i
    have sub (i : I) : A i ⊆ D i := by
      unfold A
      split
      · exact sdiff_subset
      · exact Subset.rfl
    have cov : M.Covers A (S.erase v) := by
      intro x hx
      refine mem_erase.mpr ⟨?_, hc x fun i => sub i (hx i)⟩
      intro he
      have bad := M.active x j
      rw [he] at bad
      have hh : x j ∈ D j \ M.side v j := by simpa [A] using hx j
      exact (mem_sdiff.mp hh).2 bad
    have he := card_erase_of_mem hv
    have hn : (S.erase v).Nonempty := card_pos.mp (by omega)
    obtain ⟨B, U, hu, size, cover, sides⟩ := ih _ (erase_ssubset hv) A hn cov
    refine ⟨B, U, hu, by omega, cover, fun i => ⟨(sides i).1.trans (sub i), ?_⟩⟩
    have bound := (sides i).2
    rw [he] at bound
    by_cases eq : i = j
    · subst i
      simp only [A, ite_eq_left rfl] at bound
      exact thin_cost hp thin (card_sdiff_add_card_inter _ _) bound
    · simp only [A, ite_eq_right eq] at bound
      exact bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Side-length loss after h halvings. -/
def loss : ℕ → ℕ
  | 0 => 1
  | h + 1 => 2 ^ (h + 1) * loss h

theorem loss_sq (h : ℕ) : loss h * loss h = 2 ^ (h * (h + 1)) := by
  induction h with
  | zero => simp [loss]
  | succ h ih =>
    rw [loss, mul_mul_mul_comm, ih, ← pow_add, ← pow_add]
    congr 1
    ring

theorem stabilize (h : ℕ) (D : I → Finset X) (S : Finset R) (hs : S.Nonempty)
    (size : S.card ≤ 2 ^ h) (hc : M.Covers D S) :
    ∃ (B : I → Finset X) (v : R), (∀ x, (∀ i, x i ∈ B i) → M.win x = v) ∧
      ∀ i, B i ⊆ D i ∧ (D i).card ≤ loss h * (B i).card := by
  induction h generalizing D S with
  | zero =>
    obtain ⟨v, hv⟩ := hs
    rw [pow_zero] at size
    exact ⟨D, v, fun x hx => card_le_one.mp size _ (hc x hx) v hv,
      fun i => ⟨Subset.rfl, by simp [loss]⟩⟩
  | succ h ih =>
    obtain ⟨A, T, hn, half, cov, sides⟩ := M.halve D S hs hc
    have size' : T.card ≤ 2 ^ h := by rw [pow_succ] at size; omega
    obtain ⟨B, v, hw, cost⟩ := ih A T hn size' cov
    refine ⟨B, v, hw, fun i => ⟨(cost i).1.trans (sides i).1, ?_⟩⟩
    rw [loss, mul_assoc]
    exact (sides i).2.trans (Nat.mul_le_mul size (cost i).2)

end Model

section Projection

variable {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- Cross-avoidance of a matching in an alphabet. -/
private theorem match_bound (A B : Finset W) (p : W → W) (inj : Function.Injective p)
    (avoid : ∀ a ∈ A, ∀ b ∈ B, p a ≠ b) :
    4 * (A.card * B.card) ≤ Fintype.card W * Fintype.card W := by
  have dis : Disjoint (A.image p) B := by
    refine disjoint_left.mpr ?_
    intro b h hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact avoid a ha _ hb rfl
  have h := card_le_univ (A.image p ∪ B)
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at h
  have sq : 4 * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
    rcases le_total A.card B.card with hab | hba
    · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le hab
      rw [e]
      nlinarith
    · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le hba
      rw [e]
      nlinarith
  exact sq.trans (Nat.mul_le_mul h h)

omit [Fintype W] in
private theorem projected (A : Finset (Fin N → W)) :
    A.card ≤ ∏ i, (A.image fun a => a i).card := by
  let f : ↥A → ((i : Fin N) → ↥(A.image fun a => a i)) :=
    fun a i => ⟨a.val i, mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_pi, Fintype.card_coe] using hc

/-- No independence of the coordinates within either side is assumed. -/
theorem avoidance_volume (A B : Finset (Fin N → W)) (p : Fin N → W → W)
    (inj : ∀ i, Function.Injective (p i))
    (avoid : ∀ a ∈ A, ∀ b ∈ B, ∀ i, p i (a i) ≠ b i) :
    4 ^ N * (A.card * B.card) ≤ Fintype.card (Fin N → W) * Fintype.card (Fin N → W) := by
  let L (i : Fin N) := A.image fun a => a i
  let U (i : Fin N) := B.image fun b => b i
  have coord (i : Fin N) : 4 * ((L i).card * (U i).card) ≤ Fintype.card W * Fintype.card W := by
    apply match_bound _ _ (p i) (inj i)
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact avoid a ha b hb i
  have h := Finset.prod_le_prod (s := univ) (fun i _ => coord i)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ,
    Fintype.card_fin, Nat.mul_pow] at h
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (projected A) (projected B))).trans h

end Projection

abbrev Word (b : ℕ) := Fin b → Bool

def xorWord {b : ℕ} (x y : Word b) : Word b := fun i => x i ^^ y i

/-- Two-party XOR avoidance, counting only records supplied in S. -/
theorem xor_bound {b N m t : ℕ} (M : Model Bool (Fin N → Word b) R)
    (out : R → Word b) (S : Finset R) (hc : M.Covers (fun _ => univ) S)
    (size : S.card ≤ 2 ^ m * 2 ^ t)
    (correct : ∀ x i, xorWord (x false i) (x true i) ≠ out (M.win x)) :
    2 * N ≤ (m + t) * (m + t + 1) := by
  let z : Bool → Fin N → Word b := fun _ _ _ => false
  have hn : S.Nonempty := ⟨M.win z, hc z fun _ => mem_univ _⟩
  rw [← pow_add] at size
  obtain ⟨D, v, hw, sides⟩ := M.stabilize (m + t) _ S hn size hc
  let p (a : Word b) : Word b := xorWord a (out v)
  have inj : Function.Injective p := by
    intro a c eq
    funext j
    exact Bool.xor_left_inj.mp (congrFun eq j)
  have avoid : ∀ a ∈ D false, ∀ c ∈ D true, ∀ i, p (a i) ≠ c i := by
    intro a ha c hc' i eq
    let x (k : Bool) := if k then c else a
    have hx : ∀ k, x k ∈ D k := by
      intro k
      cases k
      · exact ha
      · exact hc'
    have bad := correct x i
    rw [hw x hx] at bad
    apply bad
    change xorWord (a i) (c i) = out v
    rw [← eq]
    funext j
    simp [p, xorWord]
  have vol := avoidance_volume _ _ (fun _ => p) (fun _ => inj) avoid
  have len := Nat.mul_le_mul (sides false).2 (sides true).2
  rw [card_univ, mul_mul_mul_comm, Model.loss_sq] at len
  have hpos (k : Bool) : 0 < (D k).card := by
    have h := (sides k).2
    rw [card_univ] at h
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at h
    exact Nat.not_le_of_lt Fintype.card_pos h
  have power := Nat.le_of_mul_le_mul_right (vol.trans len) (Nat.mul_pos (hpos false) (hpos true))
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [Nat.pow_mul]
  exact power

end RectangleOrders
