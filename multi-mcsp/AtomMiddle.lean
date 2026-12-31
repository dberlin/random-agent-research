module

public import AtomWriter
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec

/-- An explicit search ceiling. The actual dictionary can use the least
    admissible width as stated in the paper. -/
def limit (R : ℕ) := Nat.clog 2 R + Nat.clog 2 (Nat.clog 2 R + 2) + 2

lemma room (R : ℕ) : R ≤ (limit R).choose (limit R/2) := by
  let l := Nat.clog 2 R
  let t := Nat.clog 2 (l+2)
  have small : limit R + 1 ≤ 2^(t+2) := by
    have a : l+2 ≤ 2^t := Nat.le_pow_clog (by decide) _
    have b : t ≤ l+2 := clog_le_self _
    change l+t+2+1 ≤ _
    rw [pow_add]
    omega
  have z := Nat.mul_le_mul small (Nat.le_pow_clog (by decide : 1 < 2) R)
  rw [← pow_add,show t+2+Nat.clog 2 R = limit R by unfold limit; unfold t l; omega] at z
  exact Nat.le_of_mul_le_mul_left (z.trans (middle_choose_ge _)) (Nat.succ_pos _)

lemma enough (R : ℕ) : ∃ d : ℕ, R ≤ d.choose (d/2) := ⟨_,room R⟩

def middle (R : ℕ) := Nat.find (enough R)

lemma least (R : ℕ) : IsLeast {d : ℕ | R ≤ d.choose (d/2)} (middle R) :=
  ⟨Nat.find_spec (enough R),fun _ h => Nat.find_min' (enough R) h⟩

lemma affordable (R : ℕ) : 2^limit R ≤ 16*(R+1)*(R+2) := by
  have p (x : ℕ) : 2^Nat.clog 2 x ≤ 2*(x+1) := by
    cases h : Nat.clog 2 x with
    | zero => simp; omega
    | succ k =>
      have := Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 x by omega)
      rw [pow_succ]; omega
  have a := p R
  have b : 2^Nat.clog 2 (Nat.clog 2 R + 2) ≤ 2*(R+2) := by
    have h := Nat.clog_pos (by decide : 1 < 2) (show 1 < Nat.clog 2 R + 2 by omega)
    have j := Nat.pow_lt_of_lt_clog (Nat.sub_lt h Nat.one_pos)
    have bound := clog_le_self R
    let k := Nat.clog 2 (Nat.clog 2 R + 2)
    have decomp : k = k - 1 + 1 := (Nat.sub_add_cancel h).symm
    change 2^(k-1) < Nat.clog 2 R + 2 at j
    change 2^k ≤ 2*(R+2)
    rw [decomp,pow_succ]
    omega
  unfold limit
  rw [pow_add,pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)).trans_eq (by ring)

variable {X : Type} {Γ : X → Env} {R : X → ℕ}

lemma limit_code (hr : N Γ R) : N Γ (fun x => limit (R x)) :=
  ((ceiling hr).add (ceiling ((ceiling hr).add (N.const 2)))).add (N.const 2)

lemma cube_code (hr : N Γ R) : N Γ (fun x => 2^limit (R x)) :=
  ((limit_code hr).pow2 (((N.const 16).mul (hr.add (N.const 1))).mul (hr.add (N.const 2)))).congr
    fun x => min_eq_left (affordable (R x))

lemma middle_code (hr : N Γ R) : N Γ (fun x => middle (R x)) := by
  let u := fun x => limit (R x)
  have i := N.idx Γ u
  have full : N (ext Γ u) (fun y => 2^y.2.val) :=
    (i.pow2 ((cube_code hr).up u)).congr fun y => min_eq_left (Nat.pow_le_pow_right (by decide) y.2.isLt.le)
  have half := i.div (N.const 2)
  have bin := (lengths i half half full).congr (fun y => middle_size y.2.val)
  exact first_code (limit_code hr) (fun x d => R x ≤ d.choose (d/2)) ((hr.up u).le bin)
    (fun x => (least _).2 (room (R x))) (fun x => (least _).1) (fun _ _ h => (least _).2 h)

lemma addresses_code (hr : N Γ R) : N Γ (fun x => 2^middle (R x)) :=
  ((middle_code hr).pow2 (cube_code hr)).congr fun x => min_eq_left
    (Nat.pow_le_pow_right (by decide) ((least _).2 (room (R x))))

end Multi.UnorderedGap.Atoms
