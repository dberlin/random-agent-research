import ReferenceCount

/-! A finite alternative to concentration: for each requested gate, give
    weight p on a miss and q on a hit, p ≤ q. The sum of the products is
    bounded by the product of the marginal sums after clearing denominators.
    No independence of the hit indicators is assumed. -/
namespace SemanticCompression.References

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => sumN k f + f k

def prodN : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | k+1, f => prodN k f * f k

theorem sum_mono {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i ≤ g i) :
    sumN k f ≤ sumN k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h k (by omega))

theorem prod_mono {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i ≤ g i) :
    prodN k f ≤ prodN k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h k (by omega))

theorem sum_mul (k : Nat) (f : Nat → Nat) (a : Nat) :
    sumN k (fun x => a * f x) = a * sumN k f := by
  induction k <;> simp [sumN, *, Nat.mul_add]

theorem prod_mul (k : Nat) (f : Nat → Nat) (a : Nat) :
    prodN k (fun x => a * f x) = a ^ k * prodN k f := by
  induction k with
  | zero => simp [prodN]
  | succ k ih => rw [prodN, ih, prodN, Nat.pow_succ]; ac_rfl

theorem sum_const (k a : Nat) : sumN k (fun _ => a) = k * a := by
  induction k <;> simp [sumN, *, Nat.succ_mul]

private theorem sum_one_hit (w k b t : Nat) (A : Nat → Nat) (h : b ≤ t) :
    sumN w (fun x => A x * (if x = k then t else b)) =
      sumN w A * b + (if k < w then A k * (t-b) else 0) := by
  induction w with
  | zero => simp [sumN]
  | succ w ih =>
    rw [sumN, ih, sumN, Nat.add_mul]
    by_cases hw : w = k
    · subst w
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
      have hmul := Nat.mul_sub (A k) t b
      have hle := Nat.mul_le_mul_left (A k) h
      omega
    · simp only [ite_eq_right hw, show k < w+1 ↔ k < w by omega]
      omega

private theorem sum_hit (w k b t : Nat) (h : b ≤ t) :
    sumN w (fun x => if x = k then t else b) = w*b + (if k < w then t-b else 0) := by
  simpa [sum_const] using sum_one_hit w k b t (fun _ => 1) h

/-- A draw x can raise at most one factor, the one with n+i = x. -/
private theorem one_draw (w n m : Nat) (b t : Nat → Nat) (h : ∀ i, b i ≤ t i) :
    w ^ m * sumN w (fun x => prodN m (fun i => if x = n+i then t i else b i)) ≤
      w * prodN m (fun i => sumN w (fun x => if x = n+i then t i else b i)) := by
  induction m with
  | zero => simp [prodN, sum_const]
  | succ m ih =>
    let A := fun x => prodN m (fun i => if x = n+i then t i else b i)
    have ha : w * A (n+m) ≤ sumN w A := by
      rw [← sum_const]
      apply sum_mono
      intro x _
      apply prod_mono
      intro i hi
      rw [ite_eq_right (by omega : n+m ≠ n+i)]
      split
      · exact h i
      · exact Nat.le_refl _
    let D := if n+m < w then t m - b m else 0
    have hp : w * sumN w (fun x => A x * (if x = n+m then t m else b m)) ≤
        sumN w A * sumN w (fun x => if x = n+m then t m else b m) := by
      rw [sum_one_hit _ _ _ _ _ (h m), sum_hit _ _ _ _ (h m)]
      rw [show (if n+m < w then A (n+m) * (t m - b m) else 0) = A (n+m) * D by
        unfold D; split <;> simp]
      change w * (sumN w A * b m + A (n+m) * D) ≤ sumN w A * (w*b m + D)
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc w (A (n+m)) D,
        Nat.mul_left_comm w (sumN w A)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D ha) _
    rw [Nat.pow_succ, Nat.mul_assoc, prodN]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hp) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc w]
      exact Nat.mul_le_mul_right _ ih)

/-- `seen i` records a hit on gate i+1. The n primary symbols are 0,...,n-1. -/
def hit (n x : Nat) (seen : Nat → Bool) (i : Nat) : Bool :=
  if x = n+i then true else seen i

/-- Sum a statistic over every reference word of length r, starting at the
    largest alphabet. `seen` summarizes any positions already exposed. -/
def draw (n : Nat) (f : (Nat → Bool) → Nat) : Nat → (Nat → Bool) → Nat
  | 0, seen => f seen
  | r+1, seen => sumN (n+r) fun x => draw n f r (hit n x seen)

theorem draw_mono {f g : (Nat → Bool) → Nat} (h : ∀ seen, f seen ≤ g seen)
    (n r : Nat) (seen : Nat → Bool) : draw n f r seen ≤ draw n g r seen := by
  induction r generalizing seen with
  | zero => exact h seen
  | succ r ih => exact sum_mono fun x _ => ih (hit n x seen)

theorem draw_mul (n r a : Nat) (f : (Nat → Bool) → Nat) (seen : Nat → Bool) :
    draw n (fun s => a * f s) r seen = a * draw n f r seen := by
  induction r generalizing seen with
  | zero => rfl
  | succ r ih => simp only [draw, ih, sum_mul]

def weight (p q : Nat) (s : Bool) := if s then q else p

def marginal (n p q i : Nat) : Nat → Bool → Nat
  | 0, s => weight p q s
  | r+1, s => sumN (n+r) fun x => marginal n p q i r (if x = n+i then true else s)

private theorem marg_max (n p q i r : Nat) (h : p ≤ q) (s : Bool) :
    marginal n p q i r s ≤ marginal n p q i r true := by
  induction r generalizing s with
  | zero => cases s <;> simp [marginal, weight, h]
  | succ r ih =>
    rw [marginal, marginal]
    apply sum_mono
    intro x _
    split
    · exact Nat.le_refl _
    · exact ih s

/-- Product domination in denominator-cleared form, valid also for m=0. -/
theorem product_domination (n p q m r : Nat) (h : p ≤ q) (seen : Nat → Bool) :
    total n r ^ m * draw n (fun s => prodN m fun i => weight p q (s i)) r seen ≤
      total n r * prodN m (fun i => marginal n p q i r (seen i)) := by
  induction r generalizing seen with
  | zero => simp [total, words, draw, marginal]
  | succ r ih =>
    let b := fun i => marginal n p q i r (seen i)
    let t := fun i => marginal n p q i r true
    have step := one_draw (n+r) n m b t (fun i => marg_max n p q i r h (seen i))
    have change_arg (x i : Nat) : marginal n p q i r (hit n x seen i) =
        if x = n+i then t i else b i := by unfold hit; split <;> rfl
    have change_sum (i : Nat) : marginal n p q i (r+1) (seen i) =
        sumN (n+r) (fun x => if x = n+i then t i else b i) := by
      rw [marginal]
      congr 1
      exact funext fun x => change_arg x i
    have bound := sum_mono (k := n+r) (fun x _ => ih (hit n x seen))
    simp only [sum_mul, change_arg] at bound
    rw [show total n (r+1) = total n r * (n+r) from rfl, Nat.mul_pow, draw,
      Nat.mul_comm (total n r ^ m), Nat.mul_assoc]
    simp only [change_sum]
    apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
    rw [Nat.mul_left_comm, Nat.mul_assoc (total n r)]
    exact Nat.mul_le_mul_left _ step

/-- Evaluate a marginal against the same missing-word count as the exact
    expectation lemma. The additive form avoids truncated subtractions. -/
theorem marginal_value (n p q i r : Nat) (h : p ≤ q) (s : Bool) :
    marginal n p q i r s + missing n (i+1) r * (q - weight p q s) = total n r * q := by
  induction r generalizing s with
  | zero => cases s <;> simp [marginal, weight, total, missing, words] <;> omega
  | succ r ih =>
    let w := n+r
    let a := marginal n p q i r s
    let b := marginal n p q i r true
    have hs := ih s
    have ht := ih true
    simp [weight] at ht
    have hd : b - a = missing n (i+1) r * (q - weight p q s) := by
      unfold a b
      omega
    have step : marginal n p q i (r+1) s = w*a + (if n+i < w then b-a else 0) := by
      rw [marginal, ← sum_hit w (n+i) a b (marg_max n p q i r h s)]
      congr 1
      funext x
      split <;> rfl
    rw [step, hd]
    change _ + missing n (i+1) r * (if i+1 ≤ r then w-1 else w) * _ = total n r * w * q
    rw [Nat.mul_right_comm (total n r), ← hs, Nat.mul_right_comm (missing _ _ _)]
    by_cases hi : i+1 ≤ r
    · rw [ite_eq_left hi, ite_eq_left (show n+i < w by unfold w; omega)]
      have hw : w = (w-1).succ := by unfold w; omega
      rw [Nat.add_mul (marginal n p q i r s), Nat.mul_comm w a]
      have hd' := Nat.mul_succ (missing n (i+1) r * (q - weight p q s)) (w-1)
      rw [← hw] at hd'
      unfold a
      omega
    · rw [ite_eq_right hi, ite_eq_right (show ¬ n+i < w by unfold w; omega), Nat.add_zero,
        Nat.add_mul (marginal n p q i r s)]
      unfold a
      ac_rfl

private theorem prod_first (m : Nat) (f : Nat → Nat) :
    prodN (m+1) f = f 0 * prodN m (fun i => f (i+1)) := by
  induction m with
  | zero => simp [prodN]
  | succ m ih =>
    rw [prodN, ih, prodN, Nat.mul_assoc]

private theorem am_gm (x y : Nat) : 2^2 * (x*y) ≤ (x+y)^2 := by
  cases Nat.le_total x y with
  | inl h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.zero_le (d*d)
    grind
  | inr h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.zero_le (d*d)
    grind

/-- Pair the outermost terms, proceeding inward, so only the two-variable
    arithmetic-geometric mean inequality is needed. -/
private theorem paired (m k : Nat) (f : Nat → Nat)
    (h : ∀ i j, i+j+1 = m → f i + f j ≤ k) :
    2 ^ m * prodN m f ≤ k ^ m := by
  induction m using Nat.strongRecOn generalizing f with
  | ind m ih =>
    match m with
    | 0 => simp [prodN]
    | 1 => have := h 0 0 rfl; simp [prodN]; omega
    | m+2 =>
      have inner := ih m (by omega) (fun i => f (i+1)) (fun i j hij => h _ _ (by omega))
      have outer := Nat.le_trans (am_gm (f 0) (f (m+1)))
        (Nat.pow_le_pow_left (h 0 (m+1) (by omega)) 2)
      rw [prodN, prod_first m, Nat.pow_add 2 m, Nat.pow_add k m]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
        2 ^ m * 2 ^ 2 * (f 0 * prodN m (fun i => f (i+1)) * f (m+1)) =
        2 ^ m * prodN m (fun i => f (i+1)) * (2 ^ 2 * (f 0 * f (m+1)))))
        (Nat.mul_le_mul inner outer)

private theorem marg_pair (n s p q i j : Nat) (hn : 0 < n) (h : p ≤ q)
    (hij : i+j+1 = s) :
    marginal n p q i (s+1) false + marginal n p q j (s+1) false ≤
      total n (s+1) * (p+q) := by
  have hi := missing_fraction n (i+1) s (by omega)
  have hj := missing_fraction n (j+1) s (by omega)
  rw [show n+(i+1)-1 = n+i by omega] at hi
  rw [show n+(j+1)-1 = n+j by omega] at hj
  have miss : total n (s+1) ≤ missing n (i+1) (s+1) + missing n (j+1) (s+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+s by omega)
    rw [Nat.add_mul, hi, hj, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have a := marginal_value n p q i (s+1) h false
  have b := marginal_value n p q j (s+1) h false
  have c := Nat.mul_le_mul_right (q-p) miss
  rw [Nat.add_mul] at c
  simp only [weight, Bool.false_eq_true, ↓reduceIte] at a b
  have d := congrArg (fun u => total n (s+1) * u) (Nat.add_sub_of_le h)
  simp only [Nat.mul_add] at d ⊢
  omega

theorem total_pos (n r : Nat) (hn : 0 < n) : 0 < total n r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih => exact Nat.mul_pos ih (show 0 < n+r by omega)

/-- Including the root ID gives a symmetric bound even when n=1. -/
theorem weighted_words (n s p q : Nat) (hn : 0 < n) (h : p ≤ q) :
    2 ^ s * draw n (fun seen => prodN s fun i => weight p q (seen i)) (s+1) (fun _ => false)
      ≤ total n (s+1) * (p+q) ^ s := by
  have dom := product_domination n p q s (s+1) h (fun _ => false)
  have pairs := paired s _ (fun i => marginal n p q i (s+1) false)
    (fun i j hij => marg_pair n s p q i j hn h hij)
  rw [Nat.mul_pow] at pairs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := s) (total_pos n (s+1) hn))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ dom)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (total n (s+1) ^ s)]
  exact Nat.mul_le_mul_left _ pairs

end SemanticCompression.References
