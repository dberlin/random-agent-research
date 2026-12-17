module
public import Printable

@[expose] public section
namespace Adjacent.Printable

/-- Ignore the extra variable below `k` local binders. -/
def omitAt : ℕ → Env → Env
  | 0, r => r.tail
  | _ + 1, [] => []
  | k + 1, x :: r => x :: omitAt k r

private theorem omitAt_get (k i : ℕ) (r : Env) :
    (omitAt k r)[i]?.getD 0 = r[if i < k then i else i + 1]?.getD 0 := by
  induction k generalizing i r with
  | zero => cases r <;> simp [omitAt]
  | succ k ih =>
    cases r with
    | nil => simp [omitAt]
    | cons x r =>
      cases i with
      | zero => simp [omitAt]
      | succ i =>
        by_cases h : i < k <;> simpa [omitAt, h] using ih i r

namespace Numeric
variable {a b : Num}

theorem rename (ha : Numeric a) (k : ℕ) : Numeric (fun r => a (omitAt k r)) := by
  induction ha generalizing k with
  | const n => exact const n
  | get i =>
    simp only [omitAt_get]
    exact get _
  | add _ _ ih ig => exact (ih k).add (ig k)
  | mul _ _ ih ig => exact (ih k).mul (ig k)
  | sub _ _ ih ig => exact (ih k).sub (ig k)
  | branch _ _ _ ih ig ij => exact (ih k).branch (ig k) (ij k)
  | sum _ _ ih ig => exact (ih k).sum (ig (k + 1))
  | loop _ _ _ _ ih im ia ig => exact (ih k).loop (im k) (ia k) (ig (k + 1))
  | bind _ _ ih ig => exact (ih k).bind (ig (k + 1))

theorem tail (ha : Numeric a) : Numeric (fun r => a r.tail) := ha.rename 0

private theorem replace {f g : Num} (hf : Numeric f) (h : ∀ r, f r = g r) : Numeric g :=
  funext h ▸ hf

private theorem ifLt {c d : Num} (ha : Numeric a) (hb : Numeric b)
    (hc : Numeric c) (hd : Numeric d) :
    Numeric (fun r => if a r < b r then c r else d r) := by
  apply replace ((hb.sub ha).branch hd hc)
  intro r
  simp only [Nat.sub_eq_zero_iff_le, ← not_lt, ite_not]

/-- Count an initial segment, using an arbitrary numeric upper bound. -/
private theorem count {f : Num} (ha : Numeric a) (hf : Numeric f)
    (bound : ∀ r, b r ≤ a r) (hit : ∀ r i, f (i :: r) = if i < b r then 1 else 0) :
    Numeric b := by
  apply replace (ha.sum hf)
  intro r
  conv_lhs => rw [← Nat.add_sub_of_le (bound r), Finset.sum_range_add]
  simp only [hit]
  have first : (∑ i ∈ Finset.range (b r), if i < b r then 1 else 0 : ℕ) = b r := by
    calc
      _ = ∑ _i ∈ Finset.range (b r), 1 := Finset.sum_congr rfl fun _ hi =>
        ite_eq_left (Finset.mem_range.mp hi)
      _ = _ := by simp
  rw [first]
  simp

theorem div (ha : Numeric a) (hb : Numeric b) : Numeric (fun r => a r / b r) := by
  refine count ha (hb.tail.branch (const 0)
    (ifLt ha.tail (((get 0).add (const 1)).mul hb.tail) (const 0) (const 1)))
    (fun _ => Nat.div_le_self _ _) ?_
  intro r i
  change (if b r = 0 then 0 else if a r < (i + 1) * b r then 0 else 1) =
    if i < a r / b r then 1 else 0
  by_cases h : b r = 0
  · simp [h]
  have hit : i < a r / b r ↔ (i + 1) * b r ≤ a r :=
    Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)
  simp only [ite_eq_right h, hit, ← not_lt, ite_not]

theorem mod (ha : Numeric a) (hb : Numeric b) : Numeric (fun r => a r % b r) :=
  replace (ha.sub (hb.mul (ha.div hb))) fun _ => Nat.mod_eq_sub_mul_div.symm

theorem pair (ha : Numeric a) (hb : Numeric b) :
    Numeric (fun r => Nat.pair (a r) (b r)) :=
  ifLt ha hb ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)

private theorem sqrt (ha : Numeric a) : Numeric (fun r => Nat.sqrt (a r)) := by
  have hs := (get 0).add (const 1)
  refine count ha (ifLt ha.tail (hs.mul hs) (const 0) (const 1))
    (fun _ => Nat.sqrt_le_self _) ?_
  intro r i
  change (if a r < (i + 1) * (i + 1) then 0 else 1) = if i < (a r).sqrt then 1 else 0
  have hit : i < (a r).sqrt ↔ (i + 1) * (i + 1) ≤ a r := Nat.le_sqrt
  simp only [hit, ← not_lt, ite_not]

theorem unpair₁ (ha : Numeric a) : Numeric (fun r => (a r).unpair.1) := by
  have hs := sqrt ha
  have hd := ha.sub (hs.mul hs)
  apply replace (ifLt hd hs hd hs)
  intro r
  simp only [Nat.unpair]
  split <;> rfl

theorem unpair₂ (ha : Numeric a) : Numeric (fun r => (a r).unpair.2) := by
  have hs := sqrt ha
  have hd := ha.sub (hs.mul hs)
  apply replace (ifLt hd hs hs (hd.sub hs))
  intro r
  simp only [Nat.unpair]
  split <;> rfl

/-- A decreasing iteration can use its starting value as the clipping bound. -/
private theorem iterate {f : ℕ → ℕ} (ha : Numeric a) (hb : Numeric b)
    (hf : Numeric (fun r => f (r[0]?.getD 0))) (dec : ∀ n, f n ≤ n) :
    Numeric (fun r => f^[b r] (a r)) := by
  apply replace (hb.loop ha ha hf)
  intro r
  suffices h : ∀ i, (fun x => min (a r) (f x))^[i] (a r) = f^[i] (a r) ∧
      f^[i] (a r) ≤ a r from (h (b r)).1
  intro i
  induction i with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    have h := (dec _).trans ih.2
    exact ⟨min_eq_right h, h⟩

theorem entry (ha : Numeric a) (hb : Numeric b) :
    Numeric (fun r => Machine.entry (a r) (b r)) :=
  (iterate (f := fun x => x.unpair.2) ha hb (get 0).unpair₂ Nat.unpair_right_le).unpair₁

/-- Divide by powers of two without materializing an exponentially large divisor. -/
private theorem shift (ha : Numeric a) (hb : Numeric b) :
    Numeric (fun r => a r / 2 ^ b r) := by
  apply replace (iterate (f := fun x => x / 2) ha hb ((get 0).div (const 2))
    (fun n => Nat.div_le_self n 2))
  intro r
  induction b r with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]

theorem testBit (ha : Numeric a) (hb : Numeric b) :
    Numeric (fun r => ((a r).testBit (b r)).toNat) := by
  apply replace ((shift ha hb).mod (const 2))
  intro r
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (a r / 2 ^ b r) (by decide : 0 < 2)
  rcases (show a r / 2 ^ b r % 2 = 0 ∨ a r / 2 ^ b r % 2 = 1 by omega) with e | e <;> simp [e]

theorem clog (ha : Numeric a) : Numeric (fun r => Nat.clog 2 (a r)) := by
  refine count ha ((shift (ha.tail.sub (const 1)) (get 0)).branch (const 0) (const 1))
    (fun _ => (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le) ?_
  intro r i
  change (if (a r - 1) / 2 ^ i = 0 then 0 else 1) = if i < Nat.clog 2 (a r) then 1 else 0
  simp only [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  have h : 0 < (a r - 1) / 2 ^ i ↔ 2 ^ i < a r := by
    rw [Nat.div_pos_iff]
    have : 0 < 2 ^ i := Nat.pow_pos (by decide)
    omega
  have hz : (a r - 1) / 2 ^ i = 0 ↔ ¬ 2 ^ i < a r := by
    simpa using not_congr h
  simp only [hz, ite_not]

#print axioms tail
#print axioms div
#print axioms mod
#print axioms pair
#print axioms unpair₁
#print axioms unpair₂
#print axioms entry
#print axioms testBit
#print axioms clog
end Numeric

namespace Prints
variable {w : Text}

theorem rename (hw : Prints w) (k : ℕ) : Prints (fun r => w (omitAt k r)) := by
  induction hw generalizing k with
  | const w => exact const w
  | append _ _ ih ig => exact (ih k).append (ig k)
  | branch ha _ _ ih ig => exact branch (ha.rename k) (ih k) (ig k)
  | emit hb _ ih => exact emit (hb.rename k) (ih (k + 1))
  | bind ha _ ih => exact bind (ha.rename k) (ih (k + 1))

theorem tail (hw : Prints w) : Prints (fun r => w r.tail) := hw.rename 0

#print axioms tail
end Prints
end Adjacent.Printable
