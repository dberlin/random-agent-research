import Mathlib
import Words
import WordsLocal
import Layout
import Kinds
import Cylinder

/-!
# The cell layout of the smaller exponent

Section 8 of the paper.  Every one of `K` *cells* has its own buffers.  A cell consists of six
*paid* positions, each spread over `ρ` slots of which only the slot `r` is active, and of two
copies of an interval of `q` blocks; block `j` of cell `s` evaluates to the involution `A` when
all parties have a one at place `(s, j)` and to the identity otherwise, so the interval evaluates
to `A ^ λ_s`, where `λ_s` is the label of cell `s`.  The six paid positions carry a *payload*
`pay s : Fin 6 → G`, which is arbitrary; the payload of a *programmed* cell is
`v, v ^ x_i, l, T, T⁻¹, l⁻¹` and makes the cell evaluate to `v ^ [x_i = λ_s]` (the *switch*,
`switch_val`), the payload of every other cell is trivial and the cell evaluates to `A ^ λ_s A ^ λ_s = 1`.

For `A₅` the switch uses `A = (1,0,3,2,4)`, `T = (1,2,0,3,4)` and `U = A T A T⁻¹ = (2,3,0,1,4)`;
every five-cycle is a product of two conjugates of `U` (`split_switch`).
-/

namespace DepthThree

open Finset

/-! ### The switch in `A₅` -/

namespace A5Switch

open Equiv Equiv.Perm A5Data

def pT : Perm (Fin 5) := mk5 ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4] (by decide) (by decide)
def pU : Perm (Fin 5) := mk5 ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4] (by decide) (by decide)
def pl1 : Perm (Fin 5) := mk5 ![2, 3, 1, 4, 0] ![4, 2, 0, 1, 3] (by decide) (by decide)
def pt : Perm (Fin 5) := mk5 ![2, 1, 0, 3, 4] ![2, 1, 0, 3, 4] (by decide) (by decide)

theorem switch_perm : pv * pT * pv * pT⁻¹ = pU := by decide
theorem conj_v : pT * pU * pT⁻¹ = pv := by decide
theorem conj_w : pl1 * pU * pl1⁻¹ = pw := by decide
theorem conj_t : pt * pU * pt⁻¹ = pU := by decide
theorem pU_sq : pU * pU = 1 := by decide

theorem sign_pT : sign pT = 1 := by decide
theorem sign_pU : sign pU = 1 := by decide
theorem sign_pt : sign pt = -1 := by decide

/-- The letter `T` of the switch. -/
def T0 := mkA pT sign_pT
/-- The involution `U = A T A T⁻¹`. -/
def U0 := mkA pU sign_pU

theorem switch0 : v0 * T0 * v0 * T0⁻¹ = U0 := Subtype.ext switch_perm
theorem U0_sq : U0 * U0 = 1 := Subtype.ext pU_sq

/-- Every conjugate of `U` under `S₅` is a conjugate of `U` under `A₅`. -/
theorem exists_conj (σ : Perm (Fin 5)) :
    ∃ l : alternatingGroup (Fin 5),
      ((l * U0 * l⁻¹ : alternatingGroup (Fin 5)) : Perm (Fin 5)) = σ * pU * σ⁻¹ := by
  rcases Int.units_eq_one_or (sign σ) with h | h
  · exact ⟨mkA σ h, rfl⟩
  · refine ⟨mkA (σ * pt) (by rw [Perm.sign_mul, h, sign_pt]; rfl), ?_⟩
    show σ * pt * pU * (σ * pt)⁻¹ = σ * pU * σ⁻¹
    calc σ * pt * pU * (σ * pt)⁻¹ = σ * (pt * pU * pt⁻¹) * σ⁻¹ := by group
      _ = σ * pU * σ⁻¹ := by rw [conj_t]

/-- Every five-cycle of `A₅` is the product of two `A₅`-conjugates of `U`. -/
theorem split_switch (u : alternatingGroup (Fin 5))
    (hu : (u : Perm (Fin 5)).cycleType = {5}) :
    ∃ l₁ l₂ : alternatingGroup (Fin 5), u = (l₁ * U0 * l₁⁻¹) * (l₂ * U0 * l₂⁻¹) := by
  have hconj : IsConj pc (u : Perm (Fin 5)) :=
    isConj_iff_cycleType_eq.2 (by rw [hu]; exact cycleType_pc)
  obtain ⟨π, hπ⟩ := isConj_iff.1 hconj
  obtain ⟨l₁, h₁⟩ := exists_conj (π * pT)
  obtain ⟨l₂, h₂⟩ := exists_conj (π * pl1)
  refine ⟨l₁, l₂, Subtype.ext ?_⟩
  show (u : Perm (Fin 5)) = ((l₁ * U0 * l₁⁻¹ : alternatingGroup (Fin 5)) : Perm (Fin 5)) *
    ((l₂ * U0 * l₂⁻¹ : alternatingGroup (Fin 5)) : Perm (Fin 5))
  rw [h₁, h₂, ← hπ, psplit, ← conj_v, ← conj_w]
  group

end A5Switch

/-! ### Cells -/

/-- A position of the layout: a constant, slot `τ` of paid position `t` of cell `s`, or a buffer
bit of party `l` at place `(s, j)` carrying the letter `u`. -/
inductive SCell (G : Type) (h K q : ℕ) : Type
  | const (g : G)
  | paid (s : Fin K) (t : Fin 6) (τ : ℕ)
  | bit (l : Fin h) (s : Fin K) (j : Fin q) (u : G)

namespace SCell

variable {G : Type} {h K q : ℕ}

/-- The letter at a position, given the offset `r`, the payload and the buffers. -/
def eval [One G] (r : ℕ) (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool) :
    SCell G h K q → G
  | .const g => g
  | .paid s t τ => if τ = r then pay s t else 1
  | .bit l s j u => if y l s j = true then u else 1

/-- The kind of a position. -/
def cls : SCell G h K q → PKind h K q
  | .const _ => PKind.const
  | .paid _ _ τ => PKind.row τ
  | .bit l s j _ => PKind.bit l s j

theorem eval_of_const [One G] {c : SCell G h K q} (hc : c.cls = PKind.const) (r : ℕ)
    (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool) (pay' : Fin K → Fin 6 → G)
    (y' : Fin h → Fin K → Fin q → Bool) : c.eval r pay y = c.eval r pay' y' := by
  cases c with
  | const g => rfl
  | paid s t τ => simp [cls] at hc
  | bit l s j u => simp [cls] at hc

theorem eval_of_row [One G] {c : SCell G h K q} {τ : ℕ} (hc : c.cls = PKind.row τ) (r : ℕ)
    (pay : Fin K → Fin 6 → G) (y y' : Fin h → Fin K → Fin q → Bool) :
    c.eval r pay y = c.eval r pay y' := by
  cases c with
  | const g => rfl
  | paid s t τ' => rfl
  | bit l s j u => simp [cls] at hc

theorem eval_of_row_ne [One G] {c : SCell G h K q} {τ : ℕ} (hc : c.cls = PKind.row τ) (r : ℕ)
    (hτ : τ ≠ r) (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool)
    (pay' : Fin K → Fin 6 → G) (y' : Fin h → Fin K → Fin q → Bool) :
    c.eval r pay y = c.eval r pay' y' := by
  cases c with
  | const g => rfl
  | paid s t τ' =>
    simp only [cls, PKind.row.injEq] at hc
    subst hc
    simp [eval, hτ]
  | bit l s j u => simp [cls] at hc

theorem eval_of_bit [One G] {c : SCell G h K q} {l : Fin h} {s : Fin K} {j : Fin q}
    (hc : c.cls = PKind.bit l s j) (r : ℕ) (pay : Fin K → Fin 6 → G)
    (y : Fin h → Fin K → Fin q → Bool) (pay' : Fin K → Fin 6 → G)
    (y' : Fin h → Fin K → Fin q → Bool) (hy : y l s j = y' l s j) :
    c.eval r pay y = c.eval r pay' y' := by
  cases c with
  | const g => rfl
  | paid s' t τ' => simp [cls] at hc
  | bit l' s' j' u =>
    simp only [cls, PKind.bit.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp [eval, hy]

end SCell

/-! ### The skeleton -/

section Skeleton

variable {G : Type} {h K q : ℕ}

/-- The `ρ` slots of paid position `t` of cell `s`. -/
def spaid (ρ : ℕ) (s : Fin K) (t : Fin 6) : List (SCell G h K q) :=
  (List.range ρ).map (fun τ => SCell.paid s t τ)

/-- The interval of cell `s`: block `j` is the party word `wA` on the bits at place `(s, j)`. -/
def sintv (wA : List (G × Fin h)) (s : Fin K) : List (SCell G h K q) :=
  (List.finRange q).flatMap (fun j => wA.map (fun p => SCell.bit p.2 s j p.1))

/-- Cell `s`: three paid positions, the interval, one paid position, the interval again, two paid
positions. -/
def scell (ρ : ℕ) (wA : List (G × Fin h)) (s : Fin K) : List (SCell G h K q) :=
  spaid ρ s 0 ++ spaid ρ s 1 ++ spaid ρ s 2 ++ sintv wA s ++ spaid ρ s 3 ++ sintv wA s ++
    spaid ρ s 4 ++ spaid ρ s 5

/-- The word: the letter `g`, the `K` cells in order, and `pad` identities. -/
def sskel [One G] (ρ : ℕ) (g : G) (wA : List (G × Fin h)) (pad : ℕ) : List (SCell G h K q) :=
  SCell.const g :: ((List.finRange K).flatMap (scell ρ wA) ++ List.replicate pad (SCell.const 1))

theorem length_spaid (ρ : ℕ) (s : Fin K) (t : Fin 6) :
    (spaid ρ s t : List (SCell G h K q)).length = ρ := by
  simp [spaid]

theorem length_sintv (wA : List (G × Fin h)) (s : Fin K) :
    (sintv wA s : List (SCell G h K q)).length = q * wA.length := by
  unfold sintv
  rw [length_flatMap_const _ _ wA.length (fun _ => List.length_map _), List.length_finRange]

theorem length_scell (ρ : ℕ) (wA : List (G × Fin h)) (s : Fin K) :
    (scell ρ wA s : List (SCell G h K q)).length = 6 * ρ + 2 * (q * wA.length) := by
  unfold scell
  simp only [List.length_append, length_spaid, length_sintv]
  ring

theorem length_sskel [One G] (ρ : ℕ) (g : G) (wA : List (G × Fin h)) (pad : ℕ) :
    (sskel ρ g wA pad : List (SCell G h K q)).length =
      1 + K * (6 * ρ + 2 * (q * wA.length)) + pad := by
  unfold sskel
  rw [List.length_cons, List.length_append,
    length_flatMap_const _ _ _ (fun s => length_scell ρ wA s), List.length_finRange,
    List.length_replicate]
  ring

variable [Group G]

theorem prod_spaid_aux (ρ r : ℕ) (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool)
    (s : Fin K) (t : Fin 6) :
    ((spaid ρ s t : List (SCell G h K q)).map (SCell.eval r pay y)).prod =
      if r < ρ then pay s t else 1 := by
  induction ρ with
  | zero => simp [spaid]
  | succ ρ ih =>
    unfold spaid at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
    by_cases h1 : r < ρ
    · have h2 : ρ ≠ r := by omega
      have h3 : r < ρ + 1 := by omega
      simp [SCell.eval, h1, h2, h3]
    · by_cases h2 : ρ = r
      · simp [SCell.eval, h2]
      · have h3 : ¬ r < ρ + 1 := by omega
        simp [SCell.eval, h1, h2, h3]

theorem prod_spaid {ρ r : ℕ} (hr : r < ρ) (pay : Fin K → Fin 6 → G)
    (y : Fin h → Fin K → Fin q → Bool) (s : Fin K) (t : Fin 6) :
    ((spaid ρ s t : List (SCell G h K q)).map (SCell.eval r pay y)).prod = pay s t := by
  rw [prod_spaid_aux, ite_eq_left hr]

theorem prod_sintv (r : ℕ) (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool)
    (s : Fin K) (A : G) (hA : A * A = 1) (wA : List (G × Fin h))
    (hwA : ∀ y' : Fin h → Bool, evalWord y' wA = if (∀ l, y' l = true) then A else 1) :
    ((sintv wA s : List (SCell G h K q)).map (SCell.eval r pay y)).prod =
      if glabel (fun _ _ => true) y s = true then A else 1 := by
  have h1 : ((sintv wA s : List (SCell G h K q))).map (SCell.eval r pay y) =
      (List.finRange q).flatMap (fun j =>
        wA.map (fun p => if y p.2 s j = true then p.1 else 1)) := by
    unfold sintv
    rw [List.map_flatMap]
    refine congrArg (fun f => List.flatMap f (List.finRange q)) (funext (fun j => ?_))
    rw [List.map_map]
    rfl
  rw [h1, prod_flatMap']
  have h2 : (List.finRange q).map (fun j =>
      (wA.map (fun p => if y p.2 s j = true then p.1 else 1)).prod) =
      (List.finRange q).map (fun j => if (∀ l, y l s j = true) then A else 1) := by
    refine List.map_congr_left (fun j _ => ?_)
    exact hwA (fun l => y l s j)
  rw [h2, prod_map_ite_sq _ _ A hA, ← card_filter_univ_fin]
  simp [glabel]

/-- The value of a cell. -/
def cellVal (A : G) (pay : Fin K → Fin 6 → G) (y : Fin h → Fin K → Fin q → Bool) (s : Fin K) :
    G :=
  pay s 0 * pay s 1 * pay s 2 * (if glabel (fun _ _ => true) y s = true then A else 1) *
    pay s 3 * (if glabel (fun _ _ => true) y s = true then A else 1) * pay s 4 * pay s 5

theorem prod_scell {ρ r : ℕ} (hr : r < ρ) (pay : Fin K → Fin 6 → G)
    (y : Fin h → Fin K → Fin q → Bool) (s : Fin K) (A : G) (hA : A * A = 1)
    (wA : List (G × Fin h))
    (hwA : ∀ y' : Fin h → Bool, evalWord y' wA = if (∀ l, y' l = true) then A else 1) :
    ((scell ρ wA s : List (SCell G h K q)).map (SCell.eval r pay y)).prod =
      cellVal A pay y s := by
  unfold scell
  simp only [List.map_append, List.prod_append, prod_spaid hr,
    prod_sintv r pay y s A hA wA hwA]
  rfl

theorem prod_sskel {ρ r : ℕ} (hr : r < ρ) (pay : Fin K → Fin 6 → G)
    (y : Fin h → Fin K → Fin q → Bool) (g A : G) (hA : A * A = 1) (wA : List (G × Fin h))
    (hwA : ∀ y' : Fin h → Bool, evalWord y' wA = if (∀ l, y' l = true) then A else 1)
    (pad : ℕ) :
    ((sskel ρ g wA pad : List (SCell G h K q)).map (SCell.eval r pay y)).prod =
      g * ((List.finRange K).map (cellVal A pay y)).prod := by
  unfold sskel
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_flatMap,
    prod_flatMap']
  have h1 : (List.finRange K).map (fun s => ((scell ρ wA s : List (SCell G h K q)).map
      (SCell.eval r pay y)).prod) = (List.finRange K).map (cellVal A pay y) :=
    List.map_congr_left (fun s _ => prod_scell hr pay y s A hA wA hwA)
  rw [h1]
  simp [SCell.eval]

end Skeleton

/-! ### The switch and programmed cells -/

section Program

variable {G : Type} [Group G]

/-- **The switch.**  With `A T A T⁻¹ = U`, `l U l⁻¹ = v` and `v` an involution, the payload
`v, v ^ bx, l, T, T⁻¹, l⁻¹` around two copies of `A ^ bλ` evaluates to `v ^ [bx = bλ]`. -/
theorem switch_val (A T U v l : G) (hsw : A * T * A * T⁻¹ = U)
    (hl : l * U * l⁻¹ = v) (hv : v * v = 1) (bx bl : Bool) :
    v * (if bx = true then v else 1) * l * (if bl = true then A else 1) * T *
      (if bl = true then A else 1) * T⁻¹ * l⁻¹ = if bx = bl then v else 1 := by
  have key : l * A * T * A * T⁻¹ * l⁻¹ = v := by
    rw [← hl, ← hsw]
    group
  cases bx <;> cases bl
  · simp only [Bool.false_eq_true, ite_false, mul_one, ite_true]
    group
  · simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
    calc v * l * A * T * A * T⁻¹ * l⁻¹ = v * (l * A * T * A * T⁻¹ * l⁻¹) := by group
      _ = 1 := by rw [key, hv]
  · simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
    calc v * v * l * T * T⁻¹ * l⁻¹ = v * v := by group
      _ = 1 := hv
  · simp only [ite_true]
    calc v * v * l * A * T * A * T⁻¹ * l⁻¹ = (v * v) * (l * A * T * A * T⁻¹ * l⁻¹) := by group
      _ = v := by rw [key, hv, one_mul]

/-- The payload of a programming: the `σ`-th cell of `S` (in increasing order) gets
`v, v ^ x_i, l, T, T⁻¹, l⁻¹` for `(v, l, i) = prog σ`; the other cells get the identity. -/
noncomputable def progPay {K k L : ℕ} (T : G) (S : Finset (Fin K)) (hS : S.card = L)
    (prog : Fin L → G × G × Fin k) (x : Fin k → Bool) : Fin K → Fin 6 → G :=
  fun s t => if hs : s ∈ S then
      ![(prog ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).1,
        if x (prog ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).2.2 = true then
          (prog ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).1 else 1,
        (prog ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).2.1, T, T⁻¹,
        (prog ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).2.1⁻¹] t
    else 1

theorem index_orderEmbOfFin {K L : ℕ} (S : Finset (Fin K)) (hS : S.card = L) (σ : Fin L) :
    (S.orderIsoOfFin hS).symm ⟨S.orderEmbOfFin hS σ, S.orderEmbOfFin_mem hS σ⟩ = σ := by
  have : (⟨S.orderEmbOfFin hS σ, S.orderEmbOfFin_mem hS σ⟩ : S) = S.orderIsoOfFin hS σ :=
    Subtype.ext rfl
  rw [this, OrderIso.symm_apply_apply]

theorem cellVal_out {K k L h q : ℕ} (A T : G) (hA : A * A = 1) (S : Finset (Fin K))
    (hS : S.card = L) (prog : Fin L → G × G × Fin k) (x : Fin k → Bool)
    (y : Fin h → Fin K → Fin q → Bool) (s : Fin K) (hs : s ∉ S) :
    cellVal A (progPay T S hS prog x) y s = 1 := by
  unfold cellVal progPay
  simp only [dite_eq_right hs, one_mul, mul_one]
  split_ifs
  · exact hA
  · exact one_mul 1

theorem cellVal_in {K k L h q : ℕ} (A T U : G) (_hA : A * A = 1) (hsw : A * T * A * T⁻¹ = U)
    (S : Finset (Fin K)) (hS : S.card = L) (prog : Fin L → G × G × Fin k)
    (hprog : ∀ σ, (prog σ).2.1 * U * (prog σ).2.1⁻¹ = (prog σ).1)
    (hinv : ∀ σ, (prog σ).1 * (prog σ).1 = 1) (x : Fin k → Bool)
    (y : Fin h → Fin K → Fin q → Bool) (σ : Fin L) :
    cellVal A (progPay T S hS prog x) y (S.orderEmbOfFin hS σ) =
      if x (prog σ).2.2 = glabel (fun _ _ => true) y (S.orderEmbOfFin hS σ) then
        (prog σ).1 else 1 := by
  unfold cellVal progPay
  simp only [dite_eq_left (S.orderEmbOfFin_mem hS σ), index_orderEmbOfFin]
  exact switch_val A T U _ _ hsw (hprog σ) (hinv σ) _ _

/-- Removing identities from a product. -/
theorem prod_map_filter_of_one {α M : Type} [Monoid M] (p : α → Prop) [DecidablePred p]
    (f : α → M) : ∀ l : List α, (∀ a ∈ l, ¬ p a → f a = 1) →
      (l.map f).prod = ((l.filter (fun a => decide (p a))).map f).prod
  | [], _ => by simp
  | a :: l, hl => by
    have ih := prod_map_filter_of_one p f l (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    by_cases ha : p a
    · simp [ha, ih]
    · simp [ha, ih, hl a List.mem_cons_self ha]

/-- A product over `Fin K` of a function that is trivial off `S` is the product over the elements
of `S` in increasing order. -/
theorem prod_finRange_sub {M : Type} [Monoid M] {K L : ℕ} (S : Finset (Fin K)) (hS : S.card = L)
    (f : Fin K → M) (hf : ∀ s, s ∉ S → f s = 1) :
    ((List.finRange K).map f).prod =
      (List.ofFn (fun σ : Fin L => f (S.orderEmbOfFin hS σ))).prod := by
  classical
  have h1 := prod_map_filter_of_one (fun s => s ∈ S) f (List.finRange K)
    (fun s _ hs => hf s hs)
  have h2 : (List.finRange K).filter (fun s => decide (s ∈ S)) = S.sort := by
    refine List.SortedLT.eq_of_mem_iff
      (List.Pairwise.sortedLT ((List.sortedLT_finRange K).pairwise.filter _))
      (Finset.sortedLT_sort S) (fun a => ?_)
    simp [Finset.mem_sort]
  have h3 : List.ofFn (fun σ : Fin L => f (S.orderEmbOfFin hS σ)) = S.sort.map f := by
    apply List.ext_getElem
    · simp [Finset.length_sort, hS]
    · intro i h1 h2
      simp [Finset.orderEmbOfFin_apply]
  rw [h1, h2, h3]

theorem prod_cells_prog {K k L h q : ℕ} (A T U : G) (hA : A * A = 1)
    (hsw : A * T * A * T⁻¹ = U) (S : Finset (Fin K)) (hS : S.card = L)
    (prog : Fin L → G × G × Fin k)
    (hprog : ∀ σ, (prog σ).2.1 * U * (prog σ).2.1⁻¹ = (prog σ).1)
    (hinv : ∀ σ, (prog σ).1 * (prog σ).1 = 1) (x : Fin k → Bool)
    (y : Fin h → Fin K → Fin q → Bool) :
    ((List.finRange K).map (cellVal A (progPay T S hS prog x) y)).prod =
      (List.ofFn (fun σ : Fin L =>
        if x (prog σ).2.2 = glabel (fun _ _ => true) y (S.orderEmbOfFin hS σ) then
          (prog σ).1 else 1)).prod := by
  rw [prod_finRange_sub S hS _ (fun s hs => cellVal_out A T hA S hS prog x y s hs)]
  congr 1
  exact List.ofFn_inj.2 (funext (fun σ => cellVal_in A T U hA hsw S hS prog hprog hinv x y σ))

end Program

end DepthThree

#print axioms DepthThree.A5Switch.split_switch
#print axioms DepthThree.prod_sskel
#print axioms DepthThree.prod_cells_prog
