module

public import Verifier
public import MaskProg

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical

namespace Check

structure Data where
  D : Type
  finite : Fintype D
  b : ℕ
  idx : D ≃ Fin b
  out : List (Bits D)
  s : ℕ
  l : List (Bits D)

attribute [instance] Data.finite

namespace Data
variable (v : Data)

abbrev count := v.b + 1 + v.l.length
abbrev Wire := Fin v.count

def allowed (t : ℕ) (k : v.Wire) := k.val ≤ v.b ∨ v.b + 1 + t ≤ k.val

def wire (k : v.Wire) : Table v.D := fun g r =>
  (k.val = 0 ∧ g = true) ∨
  (∃ i : Fin v.b, k.val = i.val + 1 ∧ v.idx.symm i ∈ r) ∨
  (∃ i : Fin v.l.length, k.val = v.b + 1 + i.val ∧ readBits (v.l.get i) g r)

private theorem wires (t : ℕ) (f : Table v.D) :
    f ∈ sources (v.l.drop t) ↔ ∃ k : v.Wire, v.allowed t k ∧ v.wire k = f := by
  have guardEq (k : v.Wire) (h : k.val = 0) : v.wire k = guard v.D := by
    funext g r; simp [wire, h, guard, show ∀ i : ℕ, 0 ≠ v.b + 1 + i by intros; omega]
  have dataEq (k : v.Wire) (i : Fin v.b) (h : k.val = i.val + 1) :
      v.wire k = mono {v.idx.symm i} := by
    funext g r
    simp [wire, h, mono, show ∀ j : ℕ, i.val + 1 ≠ v.b + 1 + j by intros; omega,
      ← Fin.ext_iff]
  have gateEq (k : v.Wire) (i : Fin v.l.length) (h : k.val = v.b + 1 + i.val) :
      v.wire k = readBits (v.l.get i) := by
    funext g r
    simp [wire, h,
      show ∀ j : Fin v.b, v.b + 1 + i.val ≠ j.val + 1 by intros; omega, ← Fin.ext_iff]
  simp only [sources, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, List.mem_drop_iff_getElem]
  constructor
  · rintro (rfl | ⟨d, rfl⟩ | ⟨u, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨⟨0, by unfold count; omega⟩, .inl (Nat.zero_le _), guardEq _ rfl⟩
    · refine ⟨⟨(v.idx d).val + 1, by unfold count; omega⟩, .inl (v.idx d).isLt, ?_⟩
      simpa using dataEq ⟨(v.idx d).val + 1, by unfold count; omega⟩ (v.idx d) rfl
    · refine ⟨⟨v.b + 1 + (t + j), by unfold count; omega⟩, .inr ?_, gateEq _ ⟨t+j, by omega⟩ rfl⟩
      simp
  · rintro ⟨k, hk, rfl⟩
    unfold allowed at hk
    have hk' : k.val < v.b + 1 + v.l.length := k.isLt
    by_cases z : k.val = 0
    · exact .inl (guardEq _ z)
    by_cases d : k.val ≤ v.b
    · exact .inr (.inl ⟨_, (dataEq k ⟨k.val-1, by omega⟩ (by simp; omega)).symm⟩)
    · let j := k.val - (v.b + 1 + t)
      have hj : j + t < v.l.length := by unfold j; omega
      exact .inr (.inr ⟨_, ⟨j, hj, rfl⟩, (gateEq k ⟨t+j, by omega⟩ (by dsimp [j]; omega)).symm⟩)

private theorem anyWire (t : ℕ) (p : Table v.D → Prop) :
    (∃ f ∈ sources (v.l.drop t), p f) ↔ ∃ k, v.allowed t k ∧ p (v.wire k) := by
  simp only [wires]
  constructor
  · rintro ⟨_, ⟨k,hk,rfl⟩,h⟩; exact ⟨k,hk,h⟩
  · rintro ⟨k,hk,h⟩; exact ⟨_,⟨k,hk,rfl⟩,h⟩

def gate (i : Fin v.l.length) :=
  ∃ k, v.allowed (i.val+1) k ∧
    (readBits (v.l.get i) = neg (v.wire k) ∨
    ∃ j, v.allowed (i.val+1) j ∧
      (readBits (v.l.get i) = both (v.wire k) (v.wire j) ∨
       readBits (v.l.get i) = either (v.wire k) (v.wire j)))

def output (i : Fin v.out.length) :=
  ∃ k, v.allowed 0 k ∧ readBits (v.out.get i) = v.wire k

private theorem checkAll {D : Type} [Fintype D] (l : List (Bits D)) :
    checkProgram l = true ↔ ∀ i : Fin l.length, checkGate (l.get i) (l.drop (i.val+1)) = true := by
  induction l with
  | nil => simp [checkProgram]
  | cons u l ih =>
    rw [checkProgram, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,h'⟩ i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact h' j
    · intro h; exact ⟨h 0, fun j => h j.succ⟩

theorem correct : verify v.out v.s v.l = true ↔
    (v.l.length ≤ v.s ∧ ∀ i, v.gate i) ∧ ∀ i, v.output i := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, checkAll, checkGate,
    List.any_eq_true, Bool.or_eq_true, matches_iff, List.all_eq_true]
  refine and_congr (and_congr Iff.rfl (forall_congr' fun i => ?_)) ?_
  · simp only [gate, anyWire]
  · have aux (u : Bits v.D) := v.anyWire 0 (fun f => readBits u = f)
    simp only [List.drop_zero] at aux
    simp only [aux, output]
    simp only [List.mem_iff_get]
    constructor
    · exact fun h i => h _ ⟨i,rfl⟩
    · rintro h _ ⟨i,rfl⟩; exact h i

abbrev height := 2 * 2^v.b
abbrev Row := Bool × Finset v.D
def row (i : Fin v.height) : v.Row := (rowEquiv v.idx).symm i

/-- Column-major storage, with zero outside the array. -/
def array (a : List (Bits v.D)) (i : ℕ) : ℕ :=
  if h : i / v.height < a.length then
    (a[i / v.height] (v.row ⟨i % v.height, Nat.mod_lt _ (by unfold height; positivity)⟩)).toNat
  else 0

theorem array_get (a : List (Bits v.D)) (i : Fin a.length) (r : Fin v.height) :
    v.array a (r.val + v.height * i.val) = 1 ↔
      readBits (a.get i) (v.row r).1 (v.row r).2 := by
  have h : (r.val + v.height * i.val) / v.height = i.val := by
    rw [Nat.add_mul_div_left _ _ (by unfold height; positivity), Nat.div_eq_of_lt r.isLt,
      Nat.zero_add]
  simp [array, h, i.isLt, Nat.mod_eq_of_lt r.isLt, readBits]
  have getEq (n : ℕ) (hn : n < a.length) (e : n = i.val) :
      a[n] (v.row r) = a[i.val] (v.row r) := by subst n; rfl
  exact getEq _ (by rw [h]; exact i.isLt) h

def env : Env
  | 0, 0 => v.b
  | 1, 0 => v.out.length
  | 2, 0 => v.s
  | 3, 0 => v.l.length
  | 4, 0 => v.height
  | 5, i => v.array v.out i
  | 6, i => v.array v.l i
  | _, _ => 0

theorem bound (ho : v.out ≠ []) (hl : v.l.length ≤ v.s) (j i : ℕ) :
    v.env j i ≤ inputSize v.out v.s := by
  have hb : Fintype.card v.D = v.b := by simpa using Fintype.card_congr v.idx
  have hr : rows v.D = v.height := by simpa [rows] using Fintype.card_congr (rowEquiv v.idx)
  have hlo : 1 ≤ v.out.length := List.length_pos_iff.mpr ho
  have hh : v.height ≤ v.out.length * v.height := Nat.le_mul_of_pos_left _ hlo
  have ha (a : List (Bits v.D)) : v.array a i ≤ 1 := by
    unfold array
    split
    · exact Bool.toNat_le _
    · omega
  rw [inputSize, hb, hr]
  unfold env
  split <;> first | omega | exact (ha _).trans (by omega)

end Data

variable {X : Type 1} {Γ : X → Env} {v : X → Data}

/-- Location of the original input under the current loop stack. -/
def Access (Γ : X → Env) (v : X → Data) : Prop :=
  ∃ d : ℕ, ∀ x j i, Γ x (d + j) i = (v x).env j i

namespace Access
theorem up (h : Access Γ v) (a : X → ℕ) :
    Access (ext Γ a) (fun y => v y.1) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d+1, fun y j i => ?_⟩
  rw [Nat.succ_add]
  exact hd y.1 j i

theorem read (h : Access Γ v) (j : ℕ) {a : X → ℕ} (ha : N Γ a) :
    N Γ (fun x => (v x).env j (a x)) := by
  obtain ⟨d,hd⟩ := h
  exact (N.read (d+j) ha).congr fun x => hd x j _

theorem b (h : Access Γ v) : N Γ (fun x => (v x).b) := h.read 0 (N.const 0)
theorem outs (h : Access Γ v) : N Γ (fun x => (v x).out.length) := h.read 1 (N.const 0)
theorem size (h : Access Γ v) : N Γ (fun x => (v x).s) := h.read 2 (N.const 0)
theorem len (h : Access Γ v) : N Γ (fun x => (v x).l.length) := h.read 3 (N.const 0)
theorem height (h : Access Γ v) : N Γ (fun x => (v x).height) := h.read 4 (N.const 0)
theorem count (h : Access Γ v) : N Γ (fun x => (v x).count) :=
  (h.b.add (N.const 1)).add h.len

theorem allowed (h : Access Γ v) {t : X → ℕ} (ht : N Γ t) (k : ∀ x, (v x).Wire)
    (hk : N Γ (fun x => (k x).val)) : P Γ (fun x => (v x).allowed (t x) (k x)) :=
  (hk.le h.b).or (((h.b.add (N.const 1)).add ht).le hk)

theorem gateBit (h : Access Γ v) (i : ∀ x, Fin (v x).l.length)
    (hi : N Γ (fun x => (i x).val)) (r : ∀ x, Fin (v x).height)
    (hr : N Γ (fun x => (r x).val)) :
    P Γ (fun x => readBits ((v x).l.get (i x)) ((v x).row (r x)).1 ((v x).row (r x)).2) :=
  ((h.read 6 (hr.add (h.height.mul hi))).eq (N.const 1)).congr fun x =>
    (v x).array_get _ (i x) (r x)

theorem wireBit (h : Access Γ v) (k : ∀ x, (v x).Wire)
    (hk : N Γ (fun x => (k x).val)) (r : ∀ x, Fin (v x).height)
    (hr : N Γ (fun x => (r x).val)) :
    P Γ (fun x => (v x).wire (k x) ((v x).row (r x)).1 ((v x).row (r x)).2) := by
  have hm : N Γ (fun x => 2^(v x).b) := by
    refine (h.height.div (N.const 2)).congr fun x => ?_
    simp [Data.height]
  have hd : P Γ (fun x => ((v x).row (r x)).1 = true) := by
    refine ((hr.div hm).eq (N.const 1)).congr fun x => ?_
    have eq := rowDiv (v x).idx ((v x).row (r x))
    rw [Data.row, Equiv.apply_symm_apply] at eq
    simp [eq, Data.row]
  have ha : N Γ (fun x => (maskEquiv (v x).idx ((v x).row (r x)).2).val) := by
    refine (hr.mod hm).congr fun x => ?_
    simpa [Data.row] using rowMod (v x).idx ((v x).row (r x))
  unfold Data.wire
  refine ((hk.eq (N.const 0)).and hd).or (P.or ?_ ?_)
  · refine h.b.ex _ (P.and ((hk.up _).eq ((N.idx _ _).add (N.const 1))) ?_)
    refine maskBit (Γ := ext Γ (fun x => (v x).b))
      (fun y => (v y.1).idx) (fun y => ((v y.1).row (r y.1)).2)
      (fun y => (v y.1).idx.symm y.2) (ha.up _) ?_ (hm.up _)
    exact (N.idx Γ (fun x => (v x).b)).congr fun y => by simp
  · refine h.len.ex _ (P.and ?_ ?_)
    · exact (hk.up _).eq (((h.b.up _).add (N.const 1)).add (N.idx _ _))
    · exact (h.up (fun x => (v x).l.length)).gateBit (fun y => y.2) (N.idx _ _)
        (fun y => r y.1) (hr.up _)

def Column (Γ : X → Env) (v : X → Data) (f : ∀ x, Table (v x).D) :=
  P (ext Γ (fun x => (v x).height)) (fun y =>
    f y.1 ((v y.1).row y.2).1 ((v y.1).row y.2).2)

theorem eqCol (h : Access Γ v) {f g : ∀ x, Table (v x).D}
    (hf : Column Γ v f) (hg : Column Γ v g) : P Γ (fun x => f x = g x) := by
  refine (h.height.all (fun x i =>
    f x ((v x).row i).1 ((v x).row i).2 ↔ g x ((v x).row i).1 ((v x).row i).2)
    (P.iff hf hg)).congr fun x => ?_
  constructor
  · intro he
    funext b r
    simpa [Data.row] using propext (he (rowEquiv (v x).idx (b,r)))
  · intro he i; rw [he]

theorem wireCol (h : Access Γ v) (k : ∀ x, (v x).Wire) (hk : N Γ (fun x => (k x).val)) :
    Column Γ v (fun x => (v x).wire (k x)) :=
  (h.up (fun x => (v x).height)).wireBit (fun y => k y.1) (hk.up _) (fun y => y.2) (N.idx _ _)

theorem gateCol (h : Access Γ v) (i : ∀ x, Fin (v x).l.length)
    (hi : N Γ (fun x => (i x).val)) :
    Column Γ v (fun x => readBits ((v x).l.get (i x))) :=
  (h.up (fun x => (v x).height)).gateBit (fun y => i y.1) (hi.up _) (fun y => y.2) (N.idx _ _)

theorem outCol (h : Access Γ v) (i : ∀ x, Fin (v x).out.length)
    (hi : N Γ (fun x => (i x).val)) :
    Column Γ v (fun x => readBits ((v x).out.get (i x))) := by
  let a := fun x => (v x).height
  refine (((h.up a).read 5 ((N.idx Γ a).add ((h.height.up a).mul (hi.up a)))).eq
    (N.const 1)).congr fun y => ?_
  exact (v y.1).array_get _ (i y.1) y.2

theorem binary (h : Access Γ v) (i : ∀ x, Fin (v x).l.length)
    (hi : N Γ (fun x => (i x).val)) (k j : ∀ x, (v x).Wire)
    (hk : N Γ (fun x => (k x).val)) (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x =>
      readBits ((v x).l.get (i x)) = both ((v x).wire (k x)) ((v x).wire (j x)) ∨
      readBits ((v x).l.get (i x)) = either ((v x).wire (k x)) ((v x).wire (j x))) := by
  have a := h.wireCol k hk
  have b := h.wireCol j hj
  refine P.or (h.eqCol (h.gateCol i hi) ?_) (h.eqCol (h.gateCol i hi) ?_)
  · exact P.and a b
  · exact P.or a b

theorem unaryOrBinary (h : Access Γ v) (i : ∀ x, Fin (v x).l.length)
    (hi : N Γ (fun x => (i x).val)) (k : ∀ x, (v x).Wire) (hk : N Γ (fun x => (k x).val)) :
    P Γ (fun x =>
      readBits ((v x).l.get (i x)) = neg ((v x).wire (k x)) ∨
      ∃ j, (v x).allowed ((i x).val+1) j ∧
        (readBits ((v x).l.get (i x)) = both ((v x).wire (k x)) ((v x).wire j) ∨
         readBits ((v x).l.get (i x)) = either ((v x).wire (k x)) ((v x).wire j))) := by
  let a := fun x => (v x).count
  refine P.or (h.eqCol (h.gateCol i hi) ?_) (h.count.ex _ (P.and ?_ ?_))
  · exact P.not (h.wireCol k hk)
  · exact (h.up a).allowed ((hi.up a).add (N.const 1)) (fun y => y.2) (N.idx _ _)
  · exact (h.up a).binary (fun y => i y.1) (hi.up a) (fun y => k y.1) (fun y => y.2)
      (hk.up a) (N.idx _ _)

theorem gate (h : Access Γ v) (i : ∀ x, Fin (v x).l.length)
    (hi : N Γ (fun x => (i x).val)) : P Γ (fun x => (v x).gate (i x)) := by
  let a := fun x => (v x).count
  unfold Data.gate
  refine h.count.ex _ (P.and ?_ ?_)
  · exact (h.up a).allowed ((hi.up a).add (N.const 1)) (fun y => y.2) (N.idx _ _)
  · exact (h.up a).unaryOrBinary (fun y => i y.1) (hi.up a) (fun y => y.2) (N.idx _ _)

theorem output (h : Access Γ v) (i : ∀ x, Fin (v x).out.length)
    (hi : N Γ (fun x => (i x).val)) : P Γ (fun x => (v x).output (i x)) := by
  let a := fun x => (v x).count
  unfold Data.output
  refine h.count.ex _ (P.and ?_ ?_)
  · exact (h.up a).allowed (N.const 0) (fun y => y.2) (N.idx _ _)
  · exact (h.up a).eqCol ((h.up a).outCol (fun y => i y.1) (hi.up a))
      ((h.up a).wireCol (fun y => y.2) (N.idx _ _))

theorem run (h : Access Γ v) :
    P Γ (fun x => verify (v x).out (v x).s (v x).l = true) := by
  have hg := h.len.all (fun x => (v x).gate)
    ((h.up (fun x => (v x).l.length)).gate (fun y => y.2) (N.idx _ _))
  have ho := h.outs.all (fun x => (v x).output)
    ((h.up (fun x => (v x).out.length)).output (fun y => y.2) (N.idx _ _))
  exact (((h.len.le h.size).and hg).and ho).congr fun x => (v x).correct.symm

end Access
end Check

/-- Ports 0–4 contain width, output count, budget, witness length and row count
    at address zero. Ports 5 and 6 are the output and witness bit arrays. -/
def verifyInput {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ) (l : List (Bits D)) : Env :=
  Check.Data.env ⟨D, inferInstance, b, idx, out, s, l⟩

theorem verifyInput_bound {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ) (l : List (Bits D))
    (ho : out ≠ []) (hl : l.length ≤ s) (j i : ℕ) :
    verifyInput idx out s l j i ≤ inputSize out s :=
  Check.Data.bound ⟨D, inferInstance, b, idx, out, s, l⟩ ho hl j i

theorem verifyProg :
    ∃ e : Expr, ∀ (D : Type) [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
      (out : List (Bits D)) (s : ℕ) (l : List (Bits D)), out ≠ [] → l.length ≤ s →
      e.eval (verifyInput idx out s l) = (verify out s l).toNat := by
  have h : Check.Access Check.Data.env id := ⟨0, fun x j i => by simp⟩
  obtain ⟨e,he⟩ := h.run
  refine ⟨e, fun D inst b idx out s l _ _ => ?_⟩
  have eq := he ⟨D, inst, b, idx, out, s, l⟩
  refine eq.trans ?_
  dsimp only [id]
  by_cases hv : verify out s l = true <;> simp [hv]

end
end Multi.Exec
