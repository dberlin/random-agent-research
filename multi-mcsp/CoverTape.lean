module

public import CoverMatrix
public import TMResult

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Classical Exec

/-- Fixed-width matrix payload, also covering zero columns or zero rows. -/
def block {r c : ℕ} (f : Fin r → Fin c → Prop) :=
  List.ofFn fun i : Fin (r*c) => decide (f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

lemma block_length {r c : ℕ} (f : Fin r → Fin c → Prop) : (block f).length = r*c := List.length_ofFn

lemma read_block {r c : ℕ} (f : Fin r → Fin c → Prop) (i : Fin r) (j : Fin c)
    (a b : List Bool) :
    bitAt (a ++ (block f ++ b)) (a.length + (j.val + c*i.val)) = 1 ↔ f i j := by
  let k := finProdFinEquiv (i,j)
  have e : j.val+c*i.val = k.val := rfl
  have h : k.val < (block f).length := by rw [block_length]; exact k.isLt
  rw [e,bitAt,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left h]
  unfold block at h ⊢
  rw [List.getElem?_eq_getElem h,List.getElem_ofFn]
  change (decide (f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).toNat = 1 ↔ f i j
  simp only [k,Equiv.symm_apply_apply,Bool.toNat_eq_one,decide_eq_true_eq]

/-- Exactly five unary fields, then the incidence matrix and the three
    truth-table arrays. In particular no gate is labelled as extra. -/
def fields (n a e g h : ℕ) := TM.unary n ++ false :: (TM.unary a ++ false ::
  (TM.unary e ++ false :: (TM.unary g ++ false :: (TM.unary h ++ [false]))))

namespace MatrixInput
variable (z : MatrixInput)

def start := z.n + z.a + z.e + z.g + z.h + 5

def tape := fields z.n z.a z.e z.g z.h ++ (block z.incidence ++ (block z.edgeAt ++
  (block z.auxAt ++ block z.gateAt)))

theorem tape_length : z.tape.length = z.start + z.e*z.n + z.e*z.h + z.a*z.h + z.g*z.h := by
  simp only [tape,fields,start,List.length_append,List.length_cons,List.length_nil,TM.unary_length,block_length]
  omega

lemma field_length : (fields z.n z.a z.e z.g z.h).length = z.start := by
  simp only [fields,start,List.length_append,List.length_cons,List.length_nil,TM.unary_length]
  omega

lemma incidence_bit (i : Fin z.e) (j : Fin z.n) :
    bitAt z.tape (z.start+(j.val+z.n*i.val)) = 1 ↔ z.incidence i j := by
  unfold tape
  rw [← field_length]
  exact read_block _ _ _ _ _

lemma edge_bit (i : Fin z.e) (j : Fin z.h) :
    bitAt z.tape (z.start+z.e*z.n+(j.val+z.h*i.val)) = 1 ↔ z.edgeAt i j := by
  unfold tape
  rw [← List.append_assoc,← field_length,← block_length z.incidence,← List.length_append]
  exact read_block _ _ _ _ _

lemma aux_bit (i : Fin z.a) (j : Fin z.h) :
    bitAt z.tape (z.start+z.e*z.n+z.e*z.h+(j.val+z.h*i.val)) = 1 ↔ z.auxAt i j := by
  unfold tape
  rw [← List.append_assoc,← List.append_assoc,← field_length,← block_length z.incidence,
    ← block_length z.edgeAt,← List.length_append,← List.length_append]
  exact read_block _ _ _ _ _

lemma gate_bit (i : Fin z.g) (j : Fin z.h) :
    bitAt z.tape (z.start+z.e*z.n+z.e*z.h+z.a*z.h+(j.val+z.h*i.val)) = 1 ↔ z.gateAt i j := by
  unfold tape
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc,← field_length,← block_length z.incidence,
    ← block_length z.edgeAt,← block_length z.auxAt,← List.length_append,← List.length_append,
    ← List.length_append]
  simpa only [List.append_nil] using read_block z.gateAt i j
    (((fields z.n z.a z.e z.g z.h ++ block z.incidence) ++ block z.edgeAt) ++ block z.auxAt) []

end MatrixInput
end Multi.CoverScan
