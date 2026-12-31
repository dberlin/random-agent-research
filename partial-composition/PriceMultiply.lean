module

public import PriceClock

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
open Quote LocalRead
variable {N : ℕ}

/-- Process exactly k factor bits. The quotient by two is a shift and
    the remainder is one wire; even a leading zero costs a full visit. -/
def multiply (x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (0,0)
  | k+1,y =>
    let a := multiply x k (y/2)
    (a.1+a.1+(if y%2 = 1 then x else 0),a.2+1)

theorem multiply_eq (x k y : ℕ) (h : y < 2^k) : multiply x k y = (x*y,k) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at h
    rw [show y = 0 by omega,Nat.mul_zero]; rfl
  | succ k ih =>
    rw [pow_succ] at h
    rw [multiply,ih _ (by omega)]
    have e : y = y/2+y/2+y%2 := by omega
    conv => rhs; lhs; rhs; rw [e]
    rw [Nat.mul_add,Nat.mul_add]
    by_cases a : y%2 = 1
    · rw [ite_eq_left a,a,Nat.mul_one]
    · rw [ite_eq_right a,show y%2 = 0 by omega,Nat.mul_zero]

/-- Neither the doubled prefix nor the selected sum wraps, even on
    the branch where the multiplicand is not zero. -/
def NoWrap (k x : ℕ) : ℕ → ℕ → Prop
  | 0,_ => 0 < 2^k
  | n+1,y =>
    let a := (multiply x n (y/2)).1
    NoWrap k x n (y/2) ∧ a+a < 2^k ∧ (multiply x (n+1) y).1 < 2^k

theorem bounded (k x n y : ℕ) (h : y < 2^n) (b : x*y < 2^k) : NoWrap k x n y := by
  induction n generalizing y with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have small : y/2 < 2^n := by rw [pow_succ] at h; omega
    have q := Nat.mul_le_mul_left x (show y/2+y/2 ≤ y by omega)
    rw [Nat.mul_add] at q
    rw [NoWrap,multiply_eq _ _ _ small,multiply_eq _ _ _ h]
    exact ⟨ih _ small (by omega),q.trans_lt b,b⟩

/-- The price scan and its products are evaluated together; after an
    entire mask scan two k-step shift-add passes update the counters. -/
def report (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Report × ℕ
  | [] => (⟨[],1,1⟩,8)
  | _::l =>
    let z := report N W l
    let a := localPrice N W l
    let x := multiply z.1.lower (groups N) a
    let y := multiply z.1.upper (groups N) (a+4)
    (⟨a::z.1.prices,x.1,y.1⟩,z.2+(scan (labels N)).length+x.2+y.2+8)

def WordSafe (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Prop
  | [] => 1 < 2^groups N
  | _::l =>
    let z := (report N W l).1
    let a := localPrice N W l
    WordSafe N W l ∧ NoWrap (groups N) z.lower (groups N) a ∧
      NoWrap (groups N) z.upper (groups N) (a+4)

theorem report_spec (W : Vector ℕ (2^labels N)) (l : List ℕ) (fit : FitsWords N W l) :
    WordSafe N W l ∧ report N W l =
      (quotePlan N W l,l.length * ((scan (labels N)).length + 2*groups N + 8) + 8) := by
  induction l with
  | nil => exact ⟨fit,by simp [report,quotePlan]⟩
  | cons t l ih =>
    rw [FitsWords] at fit
    obtain ⟨ok,_,a,b,c⟩ := fit
    obtain ⟨safe,r⟩ := ih ok
    have low : localPrice N W l < 2^groups N := by omega
    constructor
    · rw [WordSafe,r]
      exact ⟨safe,bounded _ _ _ _ low b,bounded _ _ _ _ a c⟩
    simp only [report,r,multiply_eq _ _ _ low,multiply_eq _ _ _ a,quotePlan,List.length_cons]
    apply Prod.ext
    · rfl
    · dsimp only; ring

end PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
