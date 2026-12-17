module
public import PublicCounterexamples
public import Calibration
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace Public
abbrev Word (n : ℕ) := Fin n → Bool

variable {A B : Type}

theorem Law.ext {D E : Law A} (h : ∀ f, D.avg f = E.avg f) : D = E := by
  cases D; cases E; congr; exact funext h

theorem Law.congr (D : Law A) {f g : A → ℚ} (h : ∀ x, f x = g x) : D.avg f = D.avg g :=
  congrArg D.avg (funext h)

theorem Law.sub (D : Law A) (f g : A → ℚ) :
    D.avg (fun x => f x - g x) = D.avg f - D.avg g := by
  rw [sub_eq_add_neg, ← neg_one_mul (D.avg g), ← D.scale, ← D.add]
  simp [sub_eq_add_neg]

theorem Law.sum (D : Law A) [Fintype B] (f : A → B → ℚ) :
    D.avg (fun x => ∑ b, f x b) = ∑ b, D.avg (fun x => f x b) := by
  classical
  generalize (Finset.univ : Finset B) = s
  induction s using Finset.induction_on with
  | empty => simp [D.const]
  | insert a s ha ih => simp only [Finset.sum_insert ha, D.add, ih]

theorem Law.swap (D : Law A) [Fintype A] (E : Law B) (f : A → B → ℚ) :
    D.avg (fun a => E.avg (f a)) = E.avg (fun b => D.avg (fun a => f a b)) := by
  classical
  have expand (g : A → ℚ) : D.avg g = ∑ x, D.mass x * g x := by
    calc
      _ = D.avg (fun a => ∑ x, g x * (if a = x then 1 else 0)) := by simp
      _ = _ := by rw [D.sum]; simp only [D.scale, Law.mass, mul_comm]
  rw [expand]; simp only [expand (fun a => f a _), Law.sum, Law.scale]

theorem Law.compl (D : Law A) (f : A → ℚ) :
    D.avg (fun x => 1 - f x) = 1 - D.avg f := by rw [D.sub,D.const]

def coinLaw (A : Type) [Fintype A] [Nonempty A] : Law A where
  avg f := (∑ x, f x) / Fintype.card A
  const c := by
    have h := Fintype.card_pos (α := A)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  add f g := by rw [Finset.sum_add_distrib,add_div]
  scale c f := by rw [← Finset.mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem coin_mass [Fintype A] [Nonempty A] [DecidableEq A] (x : A) :
    (coinLaw A).mass x = 1 / Fintype.card A := by simp [coinLaw, Law.mass]

theorem coin_cons [Fintype A] [Nonempty A] {k : ℕ} (f : (Fin (k+1) → A) → ℚ) :
    (coinLaw _).avg f = (coinLaw A).avg (fun a => (coinLaw (Fin k → A)).avg
      (fun r => f (Fin.cons a r))) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
  simp only [coinLaw, ← e.sum_comp f, ← Fintype.card_congr e, Fintype.card_prod,
    Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div]
  change _ = (∑ a, ∑ r, f (e (a,r))) / _ / _
  rw [div_div, mul_comm]

def ind (b : Bool) : ℚ := if b then 1 else 0

theorem ind0 (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]
theorem ind1 (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]
theorem ind_and (b c : Bool) : ind (b && c) = ind b * ind c := by cases b <;> simp [ind]
theorem ind_not (b : Bool) : ind (!b) = 1 - ind b := by cases b <;> norm_num [ind]

def chance (D : Law A) (P : A → Bool) := D.avg (fun a => ind (P a))

theorem chance0 (D : Law A) (P : A → Bool) : 0 ≤ chance D P := D.nonneg fun _ => ind0 _
theorem chance1 (D : Law A) (P : A → Bool) : chance D P ≤ 1 := D.upper fun _ => ind1 _

theorem chance_all [Fintype A] [Nonempty A] (P : A → Bool) (k : ℕ) :
    chance (coinLaw (Fin k → A)) (fun r => decide (∀ i, P (r i))) =
      (chance (coinLaw A) P)^k := by
  induction k with
  | zero => simp [chance,ind,Law.const]
  | succ k ih =>
    unfold chance at ih ⊢
    rw [coin_cons, pow_succ, ← ih, ← Law.scale]
    apply Law.congr; intro a
    cases e : P a <;> simp [Fin.forall_fin_succ,e,ind,Law.const,mul_comm]

theorem bernoulli (D : Law A) (P : A → Bool) (f : Bool → ℚ) :
    D.avg (fun a => f (P a)) = chance D P * f true + (1-chance D P)*f false := by
  unfold chance
  rw [← D.compl, mul_comm _ (f true), mul_comm _ (f false), ← D.scale, ← D.scale, ← D.add]
  apply D.congr; intro a; cases P a <;> norm_num [ind]

/-- Count successes, always making exactly `l` independent calls. -/
def tally (D : Law A) (P : A → Bool) : ℕ → Law ℚ
  | 0 => Law.pure 0
  | l+1 => (tally D P l).bind fun j => D.map fun x => if P x then j+1 else j

def test (D : Law A) (P : A → Bool) (l : ℕ) (t : ℚ) : Law Bool :=
  (tally D P l).map fun j => decide (j ≤ l*t)

theorem test_eq (D : Law A) (P : A → Bool) (l : ℕ) (t : ℚ) :
    test D P l t = (Bias.mk (chance D P) (chance0 _ _) (chance1 _ _)).decision l t := by
  unfold test Bias.decision
  congr 1
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [tally,ih,Bias.count]
    congr 1; funext j; apply Law.ext; intro f
    exact bernoulli D P (fun b => f (if b then j+1 else j))

def success (D : Law (Option A)) := chance D Option.isSome

def prefer (D E : Law (Option A)) := D.bind fun a => if a.isSome then Law.pure a else E

theorem prefer_eq (D E : Law (Option A)) :
    success (prefer D E) = success D + (1-success D) * success E := by
  change D.avg (fun a => success (if a.isSome then Law.pure a else E)) = _
  rw [show (fun a : Option A => success (if a.isSome then Law.pure a else E)) =
    (fun a => (if a.isSome then (1:ℚ) else success E)) by
      funext a; cases a <;> rfl]
  simpa [success] using bernoulli D Option.isSome (fun b => if b then 1 else success E)

def retries (D : Law (Option A)) : ℕ → Law (Option A)
  | 0 => Law.pure none
  | r+1 => prefer D (retries D r)

theorem retries_eq (D : Law (Option A)) (r : ℕ) :
    success (retries D r) = 1 - (1-success D)^r := by
  induction r with
  | zero => simp [success, chance, retries, Law.pure,ind]
  | succ r ih => rw [retries,prefer_eq,ih,pow_succ]; ring

end Public
