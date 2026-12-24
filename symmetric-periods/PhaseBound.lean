module

public import Placement
public import Switching
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace SymmetricPeriods
open Finset Polynomial
noncomputable section

variable {K I J : Type*} [Field K] [DecidableEq K]

omit [Field K] in
private def fiber (l : List K) (b : K) {n : ℕ} (num : l.count b = n) :
    Fin n ≃ {p : Fin l.length // l.get p = b} := by
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype, ← List.count_ofFn l.get b, List.ofFn_get, num]

variable [DecidableEq I] [Fintype I] [Fintype J]

/-- A nonvanishing order-`r` test forces at least the radius-`r` ball's worth of
    summands. There is no symmetry assumption on their coefficients or labels. -/
theorem phase_bound {q r h : ℕ} {ζ : K} (root : IsPrimitiveRoot ζ q) (pos : 0 < q)
    (hr : r ≤ h) (fit : q*h ≤ Fintype.card I)
    {f : ℕ → K} {c : J → K} {w : J → I → K}
    (rep : Expansion f c w) (roots : ∀ j i, w j i ^ q = 1)
    (test : Detects f (Fintype.card I) q r) :
    (∑ k ∈ range (r+1), h.choose k) ≤ Fintype.card J := by
  obtain ⟨a, ha, l, _, room, count, cover⟩ := root_cover root pos hr fit rep test
  let B := {b : K // b ∈ nthRootsFinset q (1 : K) ∧ b ≠ a}
  let A := fiber l a (n := r) (by simp [count, ha])
  let F := fun b : B => fiber l b.val (n := h) (by simp [count, b.property.1, b.property.2])
  let special : Fin r ↪ Fin l.length := ⟨fun i => (A i).val,
    fun _ _ eq => A.injective (Subtype.ext eq)⟩
  let board : (Fin h × B) ↪ Fin l.length := by
    refine ⟨fun z => (F z.2 z.1).val, ?_⟩
    rintro ⟨i,b⟩ ⟨j,d⟩ eq
    change (F b i).val = (F d j).val at eq
    have bd : b = d := Subtype.ext ((F b i).property.symm.trans
      ((congrArg l.get eq).trans (F d j).property))
    subst d
    rw [(F b).injective (Subtype.ext eq)]
  have sep (i : Fin r) (z : Fin h × B) : special i ≠ board z := by
    intro eq
    exact z.2.property.2 ((F z.2 z.1).property.symm.trans
      ((congrArg l.get eq.symm).trans (A i).property))
  apply Switching.bound (I := I) (by simpa using room) special board sep
    (fun j i b => w j i = b.val)
  intro e
  let t := List.ofFn fun i => (e i, l.get i)
  have labels : t.map Prod.snd = l := by
    rw [show t = List.ofFn (fun i => (e i, l.get i)) from rfl, List.map_ofFn]
    exact List.ofFn_get l
  have fresh : (t.map Prod.fst).Nodup := by
    unfold t
    rw [List.map_ofFn, List.nodup_ofFn]
    exact e.injective
  obtain ⟨j, _, miss⟩ := cover t labels fresh
  have avoid (p : Fin l.length) : w j (e p) ≠ l.get p :=
    miss (e p, l.get p) (List.mem_ofFn.mpr ⟨p, rfl⟩)
  refine ⟨j, fun i => ?_, fun z => ?_⟩
  · have mem := (mem_nthRootsFinset pos (1 : K)).mpr (roots j (e (special i)))
    exact ⟨⟨_, mem, fun eq => avoid (special i) (eq.trans (A i).property.symm)⟩, rfl⟩
  · exact fun eq => avoid (board z) (eq.trans (F z.2 z.1).property.symm)

/-- Failure of period `q p^j` anywhere, including at the last fitting
    pair of weights, implies the binomial lower bound. -/
theorem failed_period {p q j : ℕ} [Fact p.Prime] [CharP K p] {ζ : K}
    (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (fit : q*p^j ≤ Fintype.card I)
    {f : ℕ → K} {c : J → K} {w : J → I → K}
    (rep : Expansion f c w) (roots : ∀ u i, w u i ^ q = 1)
    (fail : ∃ i, i + q*p^j ≤ Fintype.card I ∧ f (i+q*p^j) ≠ f i) :
    (∑ k ∈ range (p^j+1), (Fintype.card I / q).choose k) ≤ Fintype.card J := by
  apply phase_bound root pos _ (Nat.mul_div_le _ _) rep roots
    ((detects_power f _ q p j).mpr fail)
  exact (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])

private lemma power_choose (x y n r : ℕ) (xy : y ≤ x) (fit : r*x ≤ n*y) (rn : r ≤ n) :
    x^r ≤ n.choose r * y^r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    obtain _ | n := n
    · omega
    have small : r*x ≤ n*y := by
      rw [Nat.succ_mul, Nat.succ_mul] at fit
      omega
    have prev := ih n small (by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    calc
      x^(r+1) * (r+1) = x^r * ((r+1)*x) := by ring
      _ ≤ (n.choose r * y^r) * ((n+1)*y) := Nat.mul_le_mul prev fit
      _ = ((n+1) * n.choose r) * y^(r+1) := by ring
      _ = (n+1).choose (r+1) * y^(r+1) * (r+1) := by
        rw [Nat.add_one_mul_choose_eq]; ring

/-- Denominator-free power form, with `2q` in place of `2q(q-1)`. -/
theorem phase_power {q r : ℕ} {ζ : K} (root : IsPrimitiveRoot ζ q) (pos : 0 < q)
    (pr : 0 < r) (fit : q*r ≤ Fintype.card I)
    {f : ℕ → K} {c : J → K} {w : J → I → K}
    (rep : Expansion f c w) (roots : ∀ u i, w u i ^ q = 1)
    (test : Detects f (Fintype.card I) q r) :
    Fintype.card I ^ r ≤ (2*q*r)^r * Fintype.card J := by
  let h := Fintype.card I / q
  have hr : r ≤ h := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have ball := phase_bound root pos hr (Nat.mul_div_le _ _) rep roots test
  have one : h.choose r ≤ Fintype.card J := by
    rw [sum_range_succ] at ball
    exact (Nat.le_add_left _ _).trans ball
  have base : Fintype.card I ≤ 2*q*h := by
    have small : Fintype.card I < (h+1)*q := (Nat.div_lt_iff_lt_mul pos).mp (by exact Nat.lt_succ_self h)
    calc
      _ ≤ (h+1)*q := small.le
      _ ≤ (2*h)*q := Nat.mul_le_mul_right q (by omega)
      _ = _ := by ring
  calc
    _ ≤ (2*q*h)^r := Nat.pow_le_pow_left base _
    _ = (2*q)^r * h^r := mul_pow _ _ _
    _ ≤ (2*q)^r * (h.choose r * r^r) := Nat.mul_le_mul_left _
      (power_choose h r h r hr (by rw [Nat.mul_comm]) hr)
    _ ≤ (2*q)^r * (Fintype.card J * r^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ one)
    _ = _ := by rw [mul_pow (2*q) r]; ring

end
end SymmetricPeriods
