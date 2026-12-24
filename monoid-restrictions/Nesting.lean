module

public import Aligned

@[expose] public section
namespace MonoidRestrictions.Physical
open RankScale Finset

variable {I M : Type} [DecidableEq I] [Fintype I] [Monoid M]
  (owner : ℕ → I) (active : Finset ℕ) (u : ℕ → Bool → M)
  {N R D : ℕ}

theorem address {p h j : ℕ} (hr : j < R)
    (lo : h*(R*D)+j*D ≤ p) (hi : p < h*(R*D)+(j+1)*D) :
    p / D % R = j ∧ origin D p = h*(R*D)+j*D ∧ origin (R*D) p = h*(R*D) := by
  have hd : p / D = h*R+j := Nat.div_eq_of_lt_le
    (by rw [Nat.add_mul,Nat.mul_assoc]; exact lo)
    (by rw [Nat.add_assoc,Nat.add_mul,Nat.mul_assoc]; exact hi)
  have hb : h*R+j < (h+1)*R := by rw [Nat.succ_mul]; omega
  have div : (h*R+j)/R = h := Nat.div_eq_of_lt_le (Nat.le_add_right _ _) hb
  have m := Nat.div_add_mod (h*R+j) R
  rw [div,mul_comm R h] at m
  unfold origin
  rw [show p/(R*D) = h by rw [mul_comm R D, ← Nat.div_div_eq_div_mul,hd,div], hd,
    Nat.add_mul, Nat.mul_assoc]
  exact ⟨by omega,rfl,rfl⟩

theorem interval_add (x : I → Bool) (a b c : ℕ) :
    interval owner active u x a (b+c) =
      interval owner active u x a b * interval owner active u x (a+b) c := by
  simp only [interval,piece,Nat.add_sub_cancel_left,← List.range'_append_1,
    List.map_append,List.prod_append]

theorem nesting (J : ℕ) (hr : 0 < R) :
    Nested (block (N := N) owner active u R) J := by
  intro x j _ p
  let D := R^j
  let k := p.val / D % R
  have step : R^(j+1) = R*D := pow_succ' R j
  have small := Nat.mul_le_mul_right D (show k+1 ≤ R from Nat.mod_lt _ hr)
  rw [Nat.succ_mul] at small
  have align : origin D p.val = origin (R*D) p.val + k*D := by
    have eq := Nat.div_add_mod (p.val/D) R
    rw [mul_comm R] at eq
    unfold origin
    rw [show p.val/(R*D) = p.val/D/R by rw [mul_comm R D, Nat.div_div_eq_div_mul],
      ← Nat.mul_assoc, ← Nat.add_mul, show p.val/D/R*R+k = p.val/D from eq]
  let a := origin (R*D) p.val
  refine ⟨interval owner active u x a (k*D),
    interval owner active u x (a+k*D+D) (R*D-(k*D+D)),?_⟩
  simp only [block, step, show R^j = D from rfl, align]
  rw [← interval_add, Nat.add_assoc a, ← interval_add, Nat.add_sub_of_le small]

omit [Monoid M] in
theorem rebased (x : I → Bool) (B : Finset I) :
    siteFactor owner (· ∈ active) (rebase owner active u x) B =
    siteFactor owner (· ∈ active) u (bits (toggle x B)) := by
  funext p
  by_cases hp : p ∈ active <;> by_cases hb : owner p ∈ B <;>
    simp [siteFactor,rebase,bits,toggle,hp,hb]

theorem rebased_child (x : I → Bool) (B : Finset I) (a D j : ℕ) :
    childValue owner (· ∈ active) (rebase owner active u x) a D B j =
      interval owner active u (toggle x B) (a+j*D) D := by
  unfold childValue interval piece
  rw [rebased,Nat.succ_mul,← Nat.add_assoc]

theorem rebased_parent (x : I → Bool) (B : Finset I) (a D R : ℕ) :
    piece (childValue owner (· ∈ active) (rebase owner active u x) a D) B 0 R =
      interval owner active u (toggle x B) a (R*D) := by
  rw [piece_childValue]
  unfold interval piece
  rw [rebased]

#print axioms nesting
#print axioms address
#print axioms rebased_parent
end MonoidRestrictions.Physical
