module

public import Tape
public import Ports
public import BitCost

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open Check

namespace Check.Data

/-- Certificates contain only consecutive columns, not their dimensions. -/
def pack (v : Data) := (List.range (v.l.length * v.height)).map fun i => decide (v.array v.l i = 1)

def unpack (v : Data) (c : List Bool) : List (Bits v.D) :=
  List.ofFn fun i : Fin (c.length / v.height) => fun p =>
    decide (bitAt c ((rowEquiv v.idx p).val + v.height * i.val) = 1)

@[simp] theorem unpack_length (v : Data) (c : List Bool) :
    (v.unpack c).length = c.length / v.height := by simp [unpack]

@[simp] theorem pack_length (v : Data) : v.pack.length = v.l.length * v.height := by simp [pack]

private theorem unpack_at (v : Data) (c : List Bool) (i : ℕ) (h : i < (v.unpack c).length)
    (p : v.Row) : (v.unpack c)[i] p =
      decide (bitAt c ((rowEquiv v.idx p).val + v.height * i) = 1) := by
  unfold unpack at h ⊢
  rw [List.getElem_ofFn]

theorem unpack_pack (v : Data) : v.unpack v.pack = v.l := by
  have hp : 0 < v.height := by unfold height; positivity
  have len : (v.unpack v.pack).length = v.l.length := by simp [Nat.mul_div_cancel _ hp]
  apply List.ext_getElem len
  intro i hi hj
  funext p
  have h : (rowEquiv v.idx p).val + v.height * i < v.l.length * v.height := by
    have h1 := (rowEquiv v.idx p).isLt
    have h2 := Nat.mul_le_mul_left v.height hj
    rw [Nat.mul_succ] at h2
    rw [Nat.mul_comm v.l.length]; unfold height at *; omega
  have a := v.array_get v.l ⟨i,hj⟩ (rowEquiv v.idx p)
  rw [unpack_at]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simpa [pack,bitAt,h,row,readBits] using a

theorem unpack_array (v : Data) (c : List Bool) (i : ℕ) :
    v.array (v.unpack c) i = if i / v.height < c.length / v.height then bitAt c i else 0 := by
  unfold array
  split
  · rename_i h
    rw [unpack_length] at h
    rw [ite_eq_left h]
    rw [unpack_at,row,Equiv.apply_symm_apply]
    rw [Nat.mod_add_div]
    unfold bitAt; cases c[i]?.getD false <;> rfl
  · rename_i h
    rw [unpack_length] at h
    exact (ite_eq_right h).symm

end Check.Data

private abbrev Sample := {v : Data // v.out ≠ []} × List Bool
private def data (x : Sample) := x.1.val
private def raw (x : Sample) := tapeEnv (encode (data x).idx (data x).out (data x).s) x.2
private def virtual (x : Sample) :=
  verifyInput (data x).idx (data x).out (data x).s ((data x).unpack x.2)

private theorem fields : N raw (fun x => (data x).b) ∧ N raw (fun x => (data x).out.length) ∧
    N raw (fun x => (data x).s) ∧ N raw (fun x => (data x).height) := by
  obtain ⟨eb,em,es,h⟩ := parseHeader
  have b : N raw (fun x => (data x).b) := ⟨eb,fun x => (h (data x) x.2).1⟩
  have m : N raw (fun x => (data x).out.length) := ⟨em,fun x => (h (data x) x.2).2.1⟩
  have s : N raw (fun x => (data x).s) := ⟨es,fun x => (h (data x) x.2).2.2⟩
  refine ⟨b,m,s,?_⟩
  have len : N raw (fun x => inputSize (data x).out (data x).s) :=
    (N.read (Γ := raw) 0 (N.const 0)).congr fun x => encode_length ..
  refine ((len.sub (((b.add m).add s).add (N.const 3))).div m).congr fun x => ?_
  let v := data x
  have hb : Fintype.card v.D = v.b := by simpa using Fintype.card_congr v.idx
  have hr : rows v.D = v.height := by simpa [rows] using Fintype.card_congr (rowEquiv v.idx)
  have hm : 0 < v.out.length := List.length_pos_iff.mpr x.1.property
  unfold inputSize
  rw [hb,hr,show v.b+v.s+3+v.out.length = v.b+v.out.length+v.s+3 by omega,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hm]

private theorem certSize : N raw (fun x => x.2.length) := N.read 2 (N.const 0)

private theorem scalar {Y : Type 1} {ρ : Y → Env} {i a : Y → ℕ} (hi : N ρ i) (ha : N ρ a) :
    N ρ (fun y => Nat.casesOn (i y) (a y) (fun _ => 0)) := by
  refine ((hi.eq (N.const 0)).ite ha (N.const 0)).congr fun y => ?_
  cases i y <;> simp

private theorem read_under {Y : Type 1} {ρ : Y → Env} {f : Y → Sample} {k : ℕ}
    (h : Under ρ raw f k) (j : ℕ) {i : Y → ℕ} (hi : N ρ i) :
    N ρ (fun y => raw (f y) j (i y)) :=
  (N.read (k+j) hi).congr fun y => congrFun (h y j) _

/-- The apparent scalar and array ports are expressions over just two tapes.
    Row count is the remaining payload length divided by the output count. -/
private theorem parsePorts : Ports raw virtual := by
  obtain ⟨hb,hm,hs,hr⟩ := fields
  intro j Y f ρ k h i hi
  have hc := h.lift certSize
  have height := h.lift hr
  have hl := hc.div height
  match j with
  | 0 => exact (scalar hi (h.lift hb)).congr fun y => by cases i y <;> rfl
  | 1 => exact (scalar hi (h.lift hm)).congr fun y => by cases i y <;> rfl
  | 2 => exact (scalar hi (h.lift hs)).congr fun y => by cases i y <;> rfl
  | 3 =>
    refine (scalar hi hl).congr fun y => ?_
    cases i y with
    | zero => exact (Data.unpack_length ..).symm
    | succ => rfl
  | 4 => exact (scalar hi height).congr fun y => by cases i y <;> rfl
  | 5 =>
    have start := h.lift (((hb.add hm).add hs).add (N.const 3))
    exact (read_under h 1 (start.add hi)).congr fun y => payload (data (f y)) (i y)
  | 6 =>
    refine (((hi.div height).lt hl).ite (read_under h 3 hi) (N.const 0)).congr fun y => ?_
    rw [show virtual (f y) 6 (i y) = (data (f y)).array ((data (f y)).unpack (f y).2) (i y)
      from rfl,Data.unpack_array]
    congr
  | _ + 7 => exact (N.const 0).congr fun y => by cases i y <;> rfl

private def valid (x : Sample) :=
  x.2.length / (data x).height * (data x).height = x.2.length ∧
  x.2.length / (data x).height ≤ (data x).s

/-- The guard rejects a partial last column and an excessive number of gates. -/
private theorem tapeProg : ∃ e : Expr, ∀ x : Sample,
    (e.run (raw x)).1 = 1 ↔ valid x ∧ verify (data x).out (data x).s ((data x).unpack x.2) = true := by
  obtain ⟨_,_,hs,hr⟩ := fields
  have len := certSize.div hr
  have check : P raw valid := ((len.mul hr).eq certSize).and (len.le hs)
  obtain ⟨e,he⟩ := verifyProg
  have test := (parsePorts.eval e).eq (N.const 1)
  obtain ⟨a,ha⟩ := check.and test
  refine ⟨a,fun x => ?_⟩
  rw [Expr.correct,ha]
  by_cases hv : valid x
  · have hl : ((data x).unpack x.2).length ≤ (data x).s := by rw [Data.unpack_length]; exact hv.2
    have ne : (data x).out ≠ [] := x.1.property
    simp [hv,virtual,he _ (data x).idx _ _ _ ne hl]
  · simp [hv]

private theorem small_raw (x : Sample) (z : ℕ) (hz : inputSize (data x).out (data x).s = z)
    (hc : x.2.length ≤ z^2) : Small (raw x) (z + z^2 + 1) := by
  intro j i
  unfold raw tapeEnv
  have h (l : List Bool) (i : ℕ) : bitAt l i ≤ 1 := Bool.toNat_le _
  split <;> first | rw [encode_length,hz]; omega | omega | exact (h _ _).trans (by omega)

end
end Multi.Exec

namespace Multi
open Exec
open SignedRepair (Poly)

/-- Certificate NP on the word machine. The program reads only the lengths
    and bits of the exact instance tape emitted by the reduction and a raw
    certificate tape. Its clock is uniform in all widths and gate budgets. -/
def InNP : Prop :=
  ∃ e : Expr, ∃ q, Poly q ∧ ∀ (D : Type) [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ), out ≠ [] →
    let t := encode idx out s
    (realizes out s ↔ ∃ c : List Bool, c.length ≤ t.length^2 ∧ (e.run (tapeEnv t c)).1 = 1) ∧
    ∀ c : List Bool, c.length ≤ t.length^2 →
      let ρ := tapeEnv t c
      (e.run ρ).2 ≤ q t.length ∧ bitCost (e.words ρ) ≤ q t.length ∧
        ∀ n ∈ e.words ρ, n ≤ q t.length

theorem inNP : InNP := by
  obtain ⟨e,he⟩ := tapeProg
  have p := (Poly.arg.add (Poly.arg.pow 2)).add (.const 1)
  obtain ⟨q,hq,H⟩ := e.polynomial p
  obtain ⟨r,hr,R⟩ := e.bit_polynomial p
  refine ⟨e,_,hq.add hr,?_⟩
  intro D inst b idx out s ne t
  let v (l : List (Bits D)) : Check.Data := ⟨D,inst,b,idx,out,s,l⟩
  constructor
  · rw [verify_iff]
    constructor
    · rintro ⟨l,hl,h⟩
      let u := v l
      have hp : 0 < u.height := by unfold Check.Data.height; positivity
      have height : u.height = rows D := by simpa [rows] using (Fintype.card_congr (rowEquiv idx)).symm
      refine ⟨u.pack,?_,(he (⟨u,ne⟩,u.pack)).mpr ⟨?_,?_⟩⟩
      · rw [Check.Data.pack_length,height,show t.length = inputSize out s from encode_length ..,sq]
        have hh : rows D ≤ out.length * rows D := Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne)
        change l.length * _ ≤ _
        unfold inputSize; exact Nat.mul_le_mul (by omega) (by omega)
      · change u.pack.length / u.height * u.height = u.pack.length ∧ u.pack.length / u.height ≤ u.s
        rw [Check.Data.pack_length,Nat.mul_div_cancel _ hp]; exact ⟨rfl,hl⟩
      · change verify out s (u.unpack u.pack) = true
        rw [Check.Data.unpack_pack]; exact h
    · rintro ⟨c,_,hc⟩
      obtain ⟨ok,h⟩ := (he (⟨v [],ne⟩,c)).mp hc
      refine ⟨(v []).unpack c,?_,h⟩
      rw [Check.Data.unpack_length]; exact ok.2
  · intro c hc ρ
    have small : Small ρ (t.length + t.length^2 + 1) :=
      small_raw (⟨v [],ne⟩,c) t.length (encode_length idx out s).symm hc
    obtain ⟨hb,hw⟩ := R _ _ small
    exact ⟨(H _ _ small).2.trans (Nat.le_add_right ..),hb.trans (Nat.le_add_left ..),
      fun n hn => (hw n hn).trans (Nat.le_add_left ..)⟩

end Multi
