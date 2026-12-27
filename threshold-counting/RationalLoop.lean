module

public import RationalStep

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

variable {I U : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    {m d : ℕ}

/-- Coordinates may be empty, unlike the panel and the alphabet lists. -/
structure Order (I : Type) where
  items : List I
  unique : items.Nodup
  all : ∀ i, i ∈ items

def count (n h : ℕ) (ρ : ℚ) : ℕ := ⌈4 * (h : ℚ) * (max 1 (n : ℚ))^2 / ρ^2⌉₊

def budget (n h : ℕ) (ρ : ℚ) : ℚ := (ρ / max 1 (n : ℚ))^2 / (16 * h)

lemma count_pos {n h : ℕ} {ρ : ℚ} (hh : 0 < h) (hp : 0 < ρ) : 0 < count n h ρ := by
  unfold count; apply Nat.ceil_pos.mpr; positivity

lemma roster_pos (us : Roster U) : 0 < us.items.length := Nat.succ_pos _

lemma budget_pos {n h : ℕ} {ρ : ℚ} (hh : 0 < h) (hp : 0 < ρ) : 0 < budget n h ρ := by
  unfold budget; positivity

def loop (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → Test A) (estimate : Test A → ℚ × ℕ) (hm : 0 < m) :
    List I → (Fin m → Word A) × ℕ
  | [] => (fun _ i => (letters i).head, 0)
  | i :: is =>
    let D := loop w letters us tests estimate hm is
    let next := step w letters us tests estimate is.toFinset i hm D.1
    (next.1, D.2 + next.2)

def single : Roster Unit := ⟨(),[],by simp,by simp⟩

/-- Recursive means use singleton panels. After substitution, even the empty
scope case returns a nonempty sample; no step is needed for that case. -/
def compress (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → Test A) :
    (Fin (count order.items.length us.items.length ρ) → Word A) × ℕ :=
  match d with
  | 0 => (fun _ i => (letters i).head, 1)
  | d+1 =>
    let estimate := fun l : Test A =>
      let sub := compress w letters order d (budget order.items.length us.items.length ρ)
        (budget_pos (roster_pos us) hp) single (fun _ => l)
      (realMean l sub.1, sub.2)
    let result := loop w letters us tests estimate (count_pos (roster_pos us) hp) order.items
    (result.1, 1 + result.2)

variable [Fintype I] [∀ i, Fintype (A i)] [Fintype U] [Nonempty U]

lemma Order.complete (order : Order I) : order.items.toFinset = univ := by
  ext i; simp only [List.mem_toFinset,order.all i,mem_univ]

lemma Order.length (order : Order I) : order.items.length = Fintype.card I := by
  rw [← List.toFinset_card_of_nodup order.unique, order.complete, card_univ]

omit [Nonempty U] in
lemma count_eq (order : Order I) (us : Roster U) (ρ : ℚ) :
    count order.items.length us.items.length ρ = trials I U ρ := by
  rw [order.length,us.length,count,trials]
  refine (show ∀ a b : ℕ, (∀ n, a ≤ n ↔ b ≤ n) → a = b from
    fun a b h => le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)) _ _ fun n => ?_
  rw [Nat.ceil_le,Nat.ceil_le]
  rw [← Rat.cast_le (K := ℝ)]; push_cast; rfl

omit [Nonempty U] in
lemma budget_eq (order : Order I) (us : Roster U) (ρ : ℚ) :
    (budget order.items.length us.items.length ρ : ℝ) =
      ((ρ : ℝ) / max 1 (Fintype.card I : ℝ))^2 / (16 * Fintype.card U) := by
  rw [budget,order.length,us.length]; push_cast; rfl

lemma loop_error (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (us : Roster U) (tests : U → Test A) (ht : ∀ u, Valid (tests u) (d+1))
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    {γ δ : ℝ} (hg : 0 ≤ γ) (hd : 0 ≤ δ) (hm : 0 < m)
    (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2)
    {estimate : Test A → ℚ × ℕ}
    (he : Estimates (law (fun i a => (w i a : ℝ))) d γ (fun l => (estimate l).1))
    (is : List I) (hn : is.Nodup) (u : U) :
    let μ := fun i a => (w i a : ℝ)
    ‖hybrid μ is.toFinset (loop w letters us tests estimate hm is).1 (value (tests u)) -
      mix (law μ) (value (tests u))‖ ≤ is.length * δ := by
  intro μ
  induction is with
  | nil =>
    have e (x y : Word A) : pin ∅ x y = y := by funext i; simp [pin]
    simp only [List.toFinset_nil,hybrid,e,mix_const (uniform_mass hm),sub_self,norm_zero,
      List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons i is ih =>
    obtain ⟨hi,tail⟩ := List.nodup_cons.mp hn
    let D := (loop w letters us tests estimate hm is).1
    have a := step_error (estimate := estimate) w letters us tests ht hw total hg hd size prec he is.toFinset i
      (by simpa using hi) hm D u
    rw [List.toFinset_cons,loop]
    rw [← dist_eq_norm_sub]
    refine (dist_triangle _ (hybrid μ is.toFinset D (value (tests u))) _).trans ?_
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    refine (add_le_add a (ih tail)).trans_eq ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]

/-- Simultaneous guarantee on exactly the list that the executable recursion returns. -/
theorem compress_error (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Test A)
    (ht : ∀ u, Valid (tests u) d) (u : U) :
    let D := (compress w letters order d ρ hp us tests).1
    ‖mix (uniform _) (fun j => value (tests u) (D j)) -
        mix (law (fun i a => (w i a : ℝ))) (value (tests u))‖ ≤ (ρ : ℝ) := by
  let μ := fun i a => (w i a : ℝ)
  induction d generalizing U ρ with
  | zero =>
    let x := fun i => (letters i).head
    have h (y : Word A) : value (tests u) y = value (tests u) x :=
      (factors (ht u)).constant _ _
    have hm := count_pos (n := order.items.length) (roster_pos us) hp
    rw [show value (tests u) = (fun _ => value (tests u) x) from funext h]
    dsimp only
    rw [mix_const (uniform_mass hm),mix_const (law_mass total),sub_self,norm_zero]
    exact_mod_cast hp.le
  | succ d ih =>
    let n := order.items.length
    let h := us.items.length
    let V := max 1 (Fintype.card I : ℝ)
    let H : ℝ := Fintype.card U
    let δ := (ρ : ℝ) / V
    let b := budget n h ρ
    let m := count n h ρ
    have hb : 0 < b := budget_pos (roster_pos us) hp
    have hm : 0 < m := count_pos (roster_pos us) hp
    have hv : 0 < V := by unfold V; positivity
    have hh : 0 < H := by unfold H; positivity
    have hp' : (0 : ℝ) < ρ := by exact_mod_cast hp
    have hd : 0 < δ := div_pos hp' hv
    let estimate := fun l : Test A =>
      let sub := compress w letters order d b hb single (fun _ => l)
      (realMean l sub.1, sub.2)
    have he : Estimates (law μ) d b (fun l => (estimate l).1) := by
      intro l hl
      exact ⟨_, realMean_cast l _, ih b hb single (fun _ => l) (fun _ => hl) ()⟩
    have size : 4 * H ≤ (m : ℝ) * δ ^ 2 := by
      rw [← div_le_iff₀ (sq_pos_of_pos hd)]
      have a : m = trials I U (ρ : ℝ) := count_eq order us ρ
      rw [a,trials]
      unfold δ V H
      rw [div_pow,div_div_eq_mul_div]
      exact Nat.le_ceil _
    have prec : 16 * H * (b : ℝ) ≤ δ ^ 2 := by
      change 16 * H * (budget order.items.length us.items.length ρ : ℝ) ≤ δ ^ 2
      rw [budget_eq]; exact le_of_eq (mul_div_cancel₀ _ (by positivity : 16 * H ≠ 0))
    have a := loop_error (estimate := estimate) w letters us tests ht hw total (Rat.cast_nonneg.mpr hb.le) hd.le hm
      size prec he order.items order.unique u
    have e (x y : Word A) : pin univ x y = x := by funext i; simp [pin]
    simp only [order.complete,hybrid,e,mix_const (law_mass total)] at a
    rw [order.length] at a
    rw [compress]
    exact a.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le).trans_eq
      (mul_div_cancel₀ _ hv.ne'))

omit [Fintype I] [Nonempty U] [Fintype U] in
lemma loop_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → Test A) (estimate : Test A → ℚ × ℕ) {k : ℕ} (hk : ∀ l, (estimate l).2 = k)
    (hm : 0 < m) (is : List I) (hn : is.Nodup) :
    (loop w letters us tests estimate hm is).2 =
      (∑ i ∈ is.toFinset, (m * Fintype.card (A i)) ^ 2 * us.items.length) * k := by
  induction is with
  | nil => simp [loop]
  | cons i is ih =>
    obtain ⟨hi,tail⟩ := List.nodup_cons.mp hn
    rw [loop,List.toFinset_cons,sum_insert (by simpa using hi)]
    simp only [step_cost w letters us tests estimate hk,ih tail,add_mul,add_comm]

omit [Nonempty U] in
/-- Count the root and each recursive invocation made in constructing each
cache. This is a statement about the returned counter, not a bit-cost model. -/
theorem compress_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Test A) :
    (compress w letters order d ρ hp us tests).2 = calls A U (ρ : ℝ) d := by
  induction d generalizing U ρ with
  | zero => rw [compress,calls]
  | succ d ih =>
    let b := budget order.items.length us.items.length ρ
    have hb : 0 < b := budget_pos (roster_pos us) hp
    let estimate := fun l : Test A =>
      let sub := compress w letters order d b hb single (fun _ => l)
      (realMean l sub.1, sub.2)
    have hk (l) : (estimate l).2 = calls A Unit b d := ih b hb single (fun _ => l)
    let m := count order.items.length us.items.length ρ
    have hm : 0 < m := count_pos (roster_pos us) hp
    rw [compress,calls]
    change 1 + (loop w letters us tests estimate hm order.items).2 = _
    rw [loop_cost w letters us tests estimate hk hm order.items order.unique,order.complete]
    have me : m = trials I U ρ := count_eq order us ρ
    have be : (b : ℝ) = _ := budget_eq order us ρ
    rw [me,us.length,be]

theorem compress_cost_bound (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (hr : ρ ≤ 1) (us : Roster U) (tests : U → Test A)
    {M : ℝ} (hm : 1 ≤ M) (ha : ∀ i, (Fintype.card (A i) : ℝ) ≤ M) :
    ((compress w letters order d ρ hp us tests).2 : ℝ) ≤
      (16 * Fintype.card U * (max 1 (Fintype.card I : ℝ)) ^ 2 * M / (ρ : ℝ)) ^
        (9 * (2 ^ d - 1)) := by
  let : ∀ i, Nonempty (A i) := fun i => ⟨(letters i).head⟩
  rw [compress_cost]
  exact calls_bound d (by exact_mod_cast hp) (by exact_mod_cast hr) hm ha

end ThresholdCounting.ProductPanel
