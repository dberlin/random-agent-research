module
public import Asymptotic

@[expose] public section
namespace BooleanTransfer
open Finset Polynomial Module
variable {j m p : ℕ}

/-- Counter update: the accumulator is always reduced, even before the
first doubling. -/
def doubleMod (M l : ℕ) : ℕ → ℕ
  | 0 => l % M
  | k+1 => (doubleMod M l k * 2) % M

theorem doubleMod_eq (M l k : ℕ) : doubleMod M l k = l * 2^k % M := by
  induction k with
  | zero => simp [doubleMod]
  | succ k ih => rw [doubleMod, ih, Nat.mod_mul_mod, pow_succ, mul_assoc]

theorem doubleMod_lt {M : ℕ} (h : M > 0) (l k : ℕ) : doubleMod M l k < M := by
  rw [doubleMod_eq]; exact Nat.mod_lt _ h

def residueBit (H r q : ℕ) : Bit :=
  if r < 2*H then (if r = q then 1 else 0)
  else (if r-2*H = q then 1 else 0) + (if r-H = q then 1 else 0)

/-- The uniform monomial decision uses the half-dimension H, the five
indices, modular doubling and one two-term reduction. -/
def coefficient (H i b k q l : ℕ) : Bit :=
  residueBit H ((2*i+b+doubleMod (3*H) l k) % (3*H)) q

noncomputable section

abbrev theta (j : ℕ) := AdjoinRoot.root (modulus j)

theorem theta_step (j : ℕ) : theta j ^ (2*3^j) = theta j ^ (3^j) + 1 := by
  have he : aeval (theta j) (modulus j) = 0 := by
    unfold theta; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  replace he := (congrArg (aeval (theta j)) (modulus_eq j).symm).trans he
  rw [map_add, map_add, map_one, map_pow, map_pow, aeval_X, add_assoc] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)

theorem theta_period (j : ℕ) : theta j ^ (3*3^j) = 1 := by
  rw [show 3*3^j = 2*3^j + 3^j by omega, pow_add, theta_step, add_mul, one_mul,
    ← pow_add, ← two_mul, theta_step, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

theorem theta_mod (j n : ℕ) : theta j ^ n = theta j ^ (n % (3*3^j)) := by
  conv_lhs => rw [← Nat.mod_add_div n (3*3^j), pow_add, pow_mul, theta_period, one_pow, mul_one]

theorem theta_small (j r : ℕ) (hr : r < 2*3^j) (q : Fin (2*3^j)) :
    (powerCoords j).equivFun (theta j ^ r) q = if r = q.val then 1 else 0 := by
  have h := (powerCoords j).equivFun_self ⟨r,hr⟩ q
  simpa only [powerCoords_apply, Fin.ext_iff, theta] using h

theorem theta_bit (j n : ℕ) (q : Fin (2*3^j)) :
    (powerCoords j).equivFun (theta j ^ n) q = residueBit (3^j) (n % (3*3^j)) q.val := by
  rw [theta_mod j n]; unfold residueBit
  generalize hr : n % (3*3^j) = r
  have hr' := Nat.mod_lt n (show 0 < 3*3^j by positivity); rw [hr] at hr'
  split
  · rename_i h; exact theta_small j r h q
  · rename_i h
    have he : theta j ^ r = theta j ^ (r-2*3^j) + theta j ^ (r-3^j) := by
      calc
        _ = theta j ^ (r-2*3^j) * theta j ^ (2*3^j) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [theta_step, mul_add, mul_one, ← pow_add, add_comm (_^_),
          show r-2*3^j+3^j = r-3^j by omega]
    rw [he, map_add, Pi.add_apply, theta_small j _ (by omega), theta_small j _ (by omega)]

theorem coords_one (j : ℕ) (i : Fin (2*3^j)) :
    (powerCoords j).equivFun.symm (Pi.single i 1) = theta j ^ i.val := by
  rw [LinearEquiv.symm_apply_eq]; funext q
  rw [theta_small _ _ i.isLt, Pi.single_apply]
  exact if_congr (Fin.ext_iff.trans eq_comm) rfl rfl

theorem embed_one (hd : m ≤ 2*3^j) (i : Fin m) :
    (encoding hd).embed (Pi.single i 1) = theta j ^ i.val := by
  have h : extendBits m (2*3^j) (Pi.single i 1) = Pi.single (Fin.castLE hd i) 1 := by
    funext l; by_cases hl : l.val < m
    · simp [extendBits,hl,Pi.single_apply,Fin.ext_iff]
    · have hi : l ≠ Fin.castLE hd i := fun he => hl (he.symm ▸ i.isLt)
      simp [extendBits,hl,hi]
  change (powerCoords j).equivFun.symm (extendBits _ _ _) = _
  rw [h,coords_one]; rfl

theorem coefficient_correct (hd : m ≤ 2*3^j) (i b k : Fin m) (q l : Fin (2*3^j)) :
    tensor (encoding hd) (Pi.single i 1) (Pi.single b 1) (Pi.single k 1)
      (Pi.single q 1) (Pi.single l 1) = coefficient (3^j) i.val b.val k.val q.val l.val := by
  unfold tensor
  rw [embed_one,embed_one]
  have hl : (encoding hd).coords.symm (Pi.single l 1) = theta j ^ l.val := coords_one _ _
  have hk (t : Extension j) : lin (Pi.single k 1) t = t^(2^k.val) := by
    unfold lin; rw [sum_eq_single k]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  rw [hl, hk, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm i.val]
  have hout (x : Extension j) : pair (encoding hd) (Pi.single q 1) x = (powerCoords j).equivFun x q := by
    simp [pair, Pi.single_apply, encoding]
  rw [hout, theta_bit, coefficient, doubleMod_eq, Nat.add_mod_mod]

/-- The coefficient generator, not a choice of an abstract basis or seed,
computes the degree-five polynomial exactly. -/
theorem generated (hd : m ≤ 2*3^j) (x : Input m (2*3^j) p) :
    family (encoding hd) x = (∑ i, ∑ b, ∑ k, ∑ q, ∑ l,
      x.1 i * (x.1 b * (x.1 k * (x.2.1.1 q * (x.2.1.2 l *
        coefficient (3^j) i.val b.val k.val q.val l.val))))) + ∑ r, x.2.2 r := by
  rw [family_expand]; simp only [coefficient_correct]

#print axioms coefficient_correct
#print axioms generated
end
end BooleanTransfer
