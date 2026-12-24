module

public import OriginLift

@[expose] public section

namespace GeodesicConsensus.Origins.Lanes

/-- Bit i in a column records the truth of a claim for colouring i. -/
def full (n : ℕ) : ℕ := 2^n - 1

def duplicate (k mask : ℕ) := mask ||| (mask <<< k)

def variableMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => if i = n then full (2^n) <<< (2^n) else duplicate (2^n) (variableMask n i)

lemma full_bit {i n : ℕ} (h : i < n) : (full n).testBit i = true := by
  simp [full,Nat.testBit_two_pow_sub_one,h]

lemma outside (n i k : ℕ) (ge : 2^n ≤ k) : (variableMask n i).testBit k = false := by
  induction n generalizing k with
  | zero => simp [variableMask]
  | succ n ih =>
    rw [pow_succ] at ge
    have hk : 2^n ≤ k := by omega
    have h : 2^n ≤ k - 2^n := by omega
    rw [variableMask]
    split
    · simp [Nat.testBit_shiftLeft,full,Nat.testBit_two_pow_sub_one,not_lt.mpr h]
    · simp [duplicate,Nat.testBit_shiftLeft,ih _ hk,ih _ h]

/-- Construct a lane for every assignment, not just an injective list of
examples. In particular all 15 labels through the spare point are free. -/
theorem covers (n : ℕ) (v : ℕ → Bool) :
    ∃ k < 2^n, ∀ i < n, (variableMask n i).testBit k = v i := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨k,hk,e⟩ := ih
    rw [pow_succ]
    cases last : v n
    · refine ⟨k,by omega,?_⟩
      intro i hi; rw [variableMask]
      by_cases h : i = n
      · subst i; simp [Nat.testBit_shiftLeft,last,not_le.mpr hk]
      · simp [h,duplicate,Nat.testBit_shiftLeft,not_le.mpr hk,e i (by omega)]
    · refine ⟨k+2^n,by omega,?_⟩
      intro i hi; rw [variableMask]
      have ge : 2^n ≤ k+2^n := by omega
      by_cases h : i = n
      · subst i; simp [Nat.testBit_shiftLeft,ge,last,full_bit hk]
      · simp [h,duplicate,Nat.testBit_shiftLeft,ge,outside n i _ ge,e i (by omega)]

/-- Binary counter planes, least significant first. An empty list represents
zero. No carry is discarded, even when all starts qualify. -/
def add : ℕ → List ℕ → List ℕ
  | m, [] => [m]
  | m, a :: rest => (a ^^^ m) :: (if a &&& m = 0 then rest else add (a &&& m) rest)

def value (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (a.testBit k).toNat + 2 * value k rest

lemma add_value (k m : ℕ) (l : List ℕ) :
    value k (add m l) = value k l + (m.testBit k).toNat := by
  induction l generalizing m with
  | nil => simp [add,value]
  | cons a l ih =>
    rw [add,value,value,Nat.testBit_xor]
    split
    · rename_i h
      have z : (a.testBit k && m.testBit k) = false := by rw [← Nat.testBit_and,h]; simp
      cases x : a.testBit k <;> cases y : m.testBit k <;> simp [x,y] at z ⊢
      omega
    · rw [ih,Nat.testBit_and]
      cases a.testBit k <;> cases m.testBit k <;> simp <;> omega

def count (masks : List ℕ) := masks.foldr add []

theorem count_value (masks : List ℕ) (k : ℕ) :
    value k (count masks) = (masks.map fun x => (x.testBit k).toNat).sum := by
  induction masks with
  | nil => rfl
  | cons a l ih =>
    change value k (add a (count l)) = _
    rw [add_value,ih]; simp [add_comm]

/-- At most 35 starts are counted, so either the 32 bit is on, or the 16
bit is on together with at least one of 2,4,8. -/
def enough : List ℕ → ℕ
  | _ :: b :: c :: d :: e :: rest => (e &&& (b ||| c ||| d)) ||| rest.headD 0
  | _ => 0

private lemma head_le (l : List ℕ) (k : ℕ) : ((l.headD 0).testBit k).toNat ≤ value k l := by
  cases l <;> simp [value,List.headD]

theorem enough_sound (masks : List ℕ) (k : ℕ) (ok : (enough (count masks)).testBit k = true) :
    18 ≤ (masks.map fun x => (x.testBit k).toNat).sum := by
  rw [← count_value]
  generalize count masks = l at *
  match l with
  | _ :: b :: c :: d :: e :: rest =>
    have := head_le rest k
    simp only [enough,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at ok
    simp only [value]
    rcases ok with ⟨h,((hb|hc)|hd)⟩|hi
    · rw [h,hb]; simp; omega
    · rw [h,hc]; simp; omega
    · rw [h,hd]; simp; omega
    · rw [hi] at this; simp at this; omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [enough] at ok

end GeodesicConsensus.Origins.Lanes
