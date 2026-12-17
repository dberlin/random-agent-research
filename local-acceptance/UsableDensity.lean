import LocalRestriction

/-! Integer arithmetic for the local restriction. The loss in marking one
schedule and the loss from deleting the short rows are paid by the row size. -/
namespace LocalAcceptance.Sparse
noncomputable section
variable {K r m g L a b M n z e H q v u R colors : ℕ}

/-- Marking the cut vertices and lengths costs at most `4rL` binary digits. -/
theorem schedule_density (hm : max (K+2) 2 ≤ m)
    (hl : Nat.clog 2 g + Nat.clog 2 m ≤ L)
    (hn : 2^m ≤ (g*g*(width K m r+1))^r*n*2^L) :
    2^m ≤ 2^(4*r*L+L)*n := by
  have hg : g ≤ 2^L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  have hx : m ≤ 2^L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  have hw : width K m r + 1 ≤ 2^L*2^L := by
    apply le_trans _ (Nat.mul_le_mul hx hx)
    unfold width
    have hk : K + 2 ≤ m := by omega
    nlinarith [Nat.div_le_self (K*m) r]
  calc
    _ ≤ _ := hn
    _ ≤ (2^L * 2^L * (2^L * 2^L))^r*n*2^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul hg hg) hw) _))
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul, mul_right_comm, ← pow_add]; ring_nf

theorem exception_size (ha : a ≤ m) (hl : 4*r*L+L+1+q ≤ a)
    (hn : 2^m ≤ 2^(4*r*L+L)*n) : 2 * 2^q * 2^(m-a) ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*r*L+L))
  apply le_trans _ hn
  rw [← pow_succ', ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A power-of-two comparison after taking fourth powers, using `3⁴ ≤ 2⁷`. -/
theorem far_margin (hl : Nat.clog 2 m ≤ L) (ha : 32*L+32 ≤ a)
    (hr : 2^(255*a) ≤ R^256) : 12*m*m*(2^L*3^a) < R*2^a := by
  have hm : m ≤ 2^L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hl
  have hR : 2^(3*a+4*(4+3*L)) ≤ R^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul, ← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hr
  have hsmall : 12*m*m*2^L < 2^(4+3*L) := by
    calc
      _ ≤ 12*2^L*2^L*2^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hm)
      _ = 12*2^(3*L) := by rw [show 3*L = L+L+L by omega, pow_add, pow_add]; ring
      _ < _ := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  rw [← mul_assoc]
  apply lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _)
  calc
    _ = (12*m*m*2^L)^4 * (3^4)^a := by rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]
    _ < (2^(4+3*L))^4 * (3^4)^a := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hsmall (by decide)) (by positivity)
    _ ≤ (2^(4+3*L))^4 * (2^7)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) a)
    _ = 2^(3*a+4*(4+3*L)) * (2^a)^4 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      congr 1; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hR

/-- Pay the union over colors and row supports from the column tail. -/
theorem column_margin (ha : a ≤ m) (hc : colors ≤ 2^r) (hb : 3+r+a+b/256 ≤ b/64)
    (hw : (M-u).choose b ≤ 8*z)
    (h : M.choose b * M.choose a ≤ 2^(b/256) * (M-u).choose b) :
    M.choose b * (colors * (M.choose a * 2^m)) ≤ z*2^(m-a) * 2^(b/64) := by
  calc
    _ = M.choose b * M.choose a * colors * 2^m := by ring
    _ ≤ (2^(b/256)*(8*z)) * 2^r * 2^m := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (h.trans (Nat.mul_le_mul_left _ hw)) hc)
    _ = z * 2^(3 + b/256 + r + m) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ z * 2^(m-a+b/64) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add, mul_assoc]

end
end LocalAcceptance.Sparse
