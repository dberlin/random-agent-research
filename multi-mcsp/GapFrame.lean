module

public import CoverPayload
import all Tape

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec

def frame (b m s : ℕ) (p : List Bool) := TM.unary b ++ false ::
  (TM.unary m ++ false :: (TM.unary s ++ false :: p))

private lemma unary_read (b i : ℕ) (p : List Bool) :
    bitAt (TM.unary b ++ false :: p) i = 1 ↔ i < b ∨ b < i ∧ bitAt p (i-(b+1)) = 1 := by
  rcases lt_trichotomy i b with h|rfl|h
  · rw [bitAt,List.getElem?_append_left (by simpa using h)]
    simp [TM.unary,h]
  · simp [bitAt]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitAt,List.getElem?_append_right (by rw [TM.unary_length]; omega),TM.unary_length,
    show b.succ+j-b = j+1 by omega,List.getElem?_cons_succ,show b.succ+j-(b+1) = j by omega,
    or_iff_right (by omega : ¬b.succ+j < b),and_iff_right h]
  rfl

lemma frame_read (b m s i : ℕ) (p : List Bool) : bitAt (frame b m s p) i = 1 ↔
    unaryBit b m s i ∨ (header b m s ≤ i ∧ bitAt p (i-header b m s) = 1) := by
  rw [frame,unary_read,unary_read,unary_read,
    show i-(b+1)-(m+1)-(s+1) = i-header b m s by unfold header; omega]
  unfold unaryBit header
  omega

/-- Test a proposed serialized payload on the actual coordinate order.
    A bound on the payload length alone would not suffice. -/
lemma encode_frame (v : Check.Data) (p : List Bool) (len : p.length = v.out.length * v.height)
    (bits : ∀ i : Fin v.out.length, ∀ r : Fin v.height,
      bitAt p (r.val+v.height*i.val) = 1 ↔ v.out.get i (v.row r) = true) :
    frame v.b v.out.length v.s p = encode v.idx v.out v.s := by
  have size : (encode v.idx v.out v.s).length = header v.b v.out.length v.s + v.out.length*v.height :=
    (encode_length ..).trans (Exec.size_eq v)
  refine List.ext_getElem ?_ ?_
  · simp only [frame,List.length_append,TM.unary_length,List.length_cons,len,size,header]
    omega
  intro i hi hj
  apply Bool.eq_iff_iff.mpr
  suffices bitAt (frame v.b v.out.length v.s p) i = 1 ↔ bitAt (encode v.idx v.out v.s) i = 1 by
    simpa [bitAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using this
  rw [frame_read]
  by_cases h : i < header v.b v.out.length v.s
  · rw [or_iff_left (by exact fun t => h.not_ge t.1)]
    exact (Exec.read_header v i h).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
  have lt : j < v.out.length*v.height := Nat.lt_of_add_lt_add_left (hj.trans_eq size)
  let k := finProdFinEquiv.symm (⟨j,lt⟩ : Fin (v.out.length*v.height))
  have addr : k.2.val + v.height*k.1.val = j :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨j,lt⟩ : Fin (v.out.length*v.height)))
  have u : ¬unaryBit v.b v.out.length v.s (header v.b v.out.length v.s+j) := by
    unfold unaryBit header; omega
  rw [or_iff_right u,and_iff_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,← addr,
    bits,Exec.payload,v.array_get]
  rfl

end Multi.CoverScan.Gap
