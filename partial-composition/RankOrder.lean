module
public import RankPairs

@[expose] public section
namespace PartialComposition.Secret.Linear
namespace OrderedFiber

private theorem low {x y : ℕ} : (x ^^^ y) % 2 = x % 2 ^^^ y % 2 :=
  Nat.xor_mod_two_pow (n:=1)

private theorem neighbor {x y : ℕ} (lt : x < y) (eq : x/2 = y/2) : x ^^^ y = 1 := by
  have a : (x ^^^ y) / 2 = 0 := by rw [Nat.xor_div_two, eq, Nat.xor_self]
  have b : (x ^^^ y) % 2 = 1 := by
    rw [low, show x % 2 = 0 by omega, show y % 2 = 1 by omega, Nat.zero_xor]
  omega

/-- If the enumerated words are strictly increasing inside each bucket and
    XOR respects the bucket labels, it respects the numerical ranks too.
    The bucket length need not be specified as a power of two. -/
theorem ranked {k n : ℕ} (v : ℕ → ℕ → ℕ)
    (size : ∀ a i, i < n → v a i < 2^k)
    (inc : ∀ a i j, i < j → j < n → v a i < v a j)
    (closed : ∀ a b i j, i < n → j < n → ∃ r < n, v (a ^^^ b) r = v a i ^^^ v b j)
    (a b i j : ℕ) (hi : i < n) (hj : j < n) (hr : i ^^^ j < n) :
    v (a ^^^ b) (i ^^^ j) = v a i ^^^ v b j := by
  induction k generalizing n v i j with
  | zero =>
    have z (c l : ℕ) (hl : l < n) : v c l = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (size c l hl))
    rw [z _ _ hr, z _ _ hi, z _ _ hj, Nat.zero_xor]
  | succ k ih =>
    have small (c l : ℕ) (hl : l < n) : v c l / 2 < 2^k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact size c l hl)
    by_cases one : ∃ r < n, v 0 r = 1
    · obtain ⟨r,hr',er⟩ := one
      have paired (c l : ℕ) (hl : l < n) : v c l % 2 = l % 2 ∧
          v c l / 2 = v c (2*(l/2)) / 2 := by
        apply paired_order (v c) (inc c) _ l hl
        intro u hu
        simpa only [Nat.xor_zero, er] using closed c 0 u r hu hr'
      let w (c l : ℕ) := v c (2*l) / 2
      have sw (c l : ℕ) (hl : l < (n+1)/2) : w c l < 2^k := small _ _ (by omega)
      have iw (c x y : ℕ) (xy : x < y) (hy : y < (n+1)/2) : w c x < w c y := by
        have := inc c (2*x) (2*x+1) (by omega) (by omega)
        have := inc c (2*x+1) (2*y) (by omega) (by omega)
        unfold w; omega
      have cw (c d x y : ℕ) (hx : x < (n+1)/2) (hy : y < (n+1)/2) :
          ∃ z < (n+1)/2, w (c ^^^ d) z = w c x ^^^ w d y := by
        obtain ⟨z,hz,e⟩ := closed c d (2*x) (2*y) (by omega) (by omega)
        refine ⟨z/2, by omega, ?_⟩
        unfold w
        rw [← (paired _ _ hz).2, e, Nat.xor_div_two]
      have high : v (a ^^^ b) (i ^^^ j) / 2 = (v a i ^^^ v b j) / 2 := by
        rw [(paired _ _ hr).2, Nat.xor_div_two, Nat.xor_div_two,
          (paired a i hi).2, (paired b j hj).2]
        exact ih w sw iw cw (i/2) (j/2) (by omega) (by omega) (by rw [← Nat.xor_div_two]; omega)
      have lowEq : v (a ^^^ b) (i ^^^ j) % 2 = (v a i ^^^ v b j) % 2 := by
        rw [(paired _ _ hr).1, low, low, (paired a i hi).1, (paired b j hj).1]
      omega
    · let w (c l : ℕ) := v c l / 2
      have iw (c x y : ℕ) (xy : x < y) (hy : y < n) : w c x < w c y := by
        have lt := inc c x y xy hy
        unfold w
        by_contra bad
        obtain ⟨r,h,e⟩ := closed c c x y (xy.trans hy) hy
        rw [Nat.xor_self, neighbor lt (by omega)] at e
        exact one ⟨r,h,e⟩
      have cw (c d x y : ℕ) (hx : x < n) (hy : y < n) :
          ∃ z < n, w (c ^^^ d) z = w c x ^^^ w d y := by
        obtain ⟨z,hz,e⟩ := closed c d x y hx hy
        exact ⟨z,hz, by unfold w; rw [e,Nat.xor_div_two]⟩
      obtain ⟨z,hz,e⟩ := closed a b i j hi hj
      have eq := ih w small iw cw i j hi hj hr
      have same : w (a ^^^ b) z = w (a ^^^ b) (i ^^^ j) := by
        rw [eq]; unfold w; rw [e,Nat.xor_div_two]
      rcases lt_trichotomy z (i ^^^ j) with h|h|h
      · exact ((iw _ _ _ h hr).ne same).elim
      · exact h ▸ e
      · exact ((iw _ _ _ h hz).ne same.symm).elim

#check ranked
#print axioms ranked
end OrderedFiber
end PartialComposition.Secret.Linear
