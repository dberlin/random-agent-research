module

public import PrimaryCapacity

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

abbrev Axis (n : ℕ) := Fin (n+1)
abbrev Late (n : ℕ) := {i : Axis n // 3 ≤ i.val}
abbrev Alphabet (C k n s : ℕ) (i : Axis n) := Fin (side C k n s i.val)

def widthFactor (n B : ℕ) := (Fintype.card (Late n) + 1) * B

variable {n B k s : ℕ}

theorem packed (hn : 3 ≤ n) (hb : 0 < B) (hs : 0 < s)
    (hk : widthFactor n B ^ 2 + 1 ≤ k)
    (systems : ∀ d : Late n, Prefix (I := Axis n) Fin.val k B d.val.val) :
    let C := widthFactor n B
    let X := Alphabet C k n s
    let a : Axis n := ⟨0,by omega⟩
    let b : Axis n := ⟨1,by omega⟩
    let c : Axis n := ⟨2,by omega⟩
    let o := Fin.last n
    ∃ M : Layout X (Fin s) (Late n) a b c o,
      Nonempty (∀ d, Copy (M.sector d) M.star) ∧
      (∀ d, (M.sector d).n ≤ C*k^2) ∧
      Fintype.card (X a) ≤ C*k^2 ∧ Fintype.card (X b) ≤ C*k^2 ∧
      Nonempty (X o ≃ Fin s × Fin (points k n)) ∧
      ∀ i, C*k^increment i.val ≤ Fintype.card (X i) := by
  intro C X a b c o
  have bc : B ≤ C := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
  have ck : C ≤ k := by change C^2+1 ≤ k at hk; nlinarith
  have kp : 0 < k := by omega
  have bp : 0 < C := by omega
  let : NeZero s := ⟨hs.ne'⟩
  have size (i : Axis n) : Fintype.card (X i) = side C k n s i.val := Fintype.card_fin _
  have wide (i : Axis n) : C*k^increment i.val ≤ Fintype.card (X i) :=
    (side_le kp ck hn hs i.val).trans_eq (size i).symm
  have early (i : Axis n) (hi : i.val < n) : Fintype.card (X i) = C*k^increment i.val := by
    rw [size,side,ite_eq_right hi.ne]
  have xa : Fintype.card (X a) = C*k^2 := early a (by change 0 < n; omega)
  have xb : Fintype.card (X b) = C*k^2 := early b (by change 1 < n; omega)
  have xc : Fintype.card (X c) = C*k^3 := early c hn
  have xo : Fintype.card (X o) = s * points k n := by rw [size,side,ite_eq_left (Fin.val_last _)]
  have grp : Nonempty (X o ≃ Fin s × Fin (points k n)) := Fintype.card_eq.mp (by simp [xo])
  have space (i : Axis n) : Nonempty ((Option (Late n) × Fin (B*k^increment i.val)) ↪ X i) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,← mul_assoc]
    exact wide i
  have key : Fintype.card (X c) ≤ B*k^increment a.val * Fintype.card (X b) := by
    rw [xc,xb]
    change C*k^3 ≤ B*k^2*(C*k^2)
    calc
      _ ≤ C*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right kp (by decide))
      _ ≤ B*(C*k^4) := Nat.le_mul_of_pos_left _ hb
      _ = _ := by ring
  have lbl : Fintype.card (X a) * Fintype.card (X b) + 1 ≤ Fintype.card (X o) := by
    rw [xa,xb,xo]
    exact (output_room hk hn).trans (Nat.le_mul_of_pos_left _ hs)
  have room (d : Late n) : Fintype.card (X d.val) ≤ points k d.val.val ∨
      Nonempty (X d.val ≃ Fin s × Fin (points k d.val.val)) := by
    by_cases h : d.val = o
    · right; rw [h]; exact grp
    · have l : d.val.val < n := by
        have ne : d.val.val ≠ n := fun e => h (Fin.ext e)
        have := d.val.isLt
        omega
      left; rw [early _ l]; exact prefix_room ck kp (le_trans (by decide : 2 ≤ 3) d.property)
  obtain ⟨M,copies,cost⟩ := place_prefixes (X := X) (J := Fin s) (a := a) (b := b)
    (c := c) (o := o) Fin.val (fun d : Late n => d.val)
    (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
    (by simp [a,o,Fin.ext_iff]; omega) (by simp [b,o,Fin.ext_iff]; omega)
    (by simp [c,o,Fin.ext_iff]; omega)
    (by
      intro i
      by_cases h : 3 ≤ i.val
      · exact .inr (.inr (.inr ⟨⟨i,h⟩,rfl⟩))
      · simp only [a,b,c,Fin.ext_iff]; omega)
    (by intro d; have := d.property; unfold a c; simp only; omega)
    systems (fun i => (space i).some) (by positivity) key lbl room
  exact ⟨M,copies,fun d => (cost d).trans (Nat.mul_le_mul_right _ bc),xa.le,xb.le,grp,wide⟩

#check packed
#print axioms packed
end SliceCore.Block.Joint.TwoList
