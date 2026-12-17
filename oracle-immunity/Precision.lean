module
public import Capital

@[expose] public section

/-! A common *fractional* bit bound. Updates add on a grid; the denominators
multiply only at stage boundaries. No bounds on forecast accuracy are used. -/
namespace Oracle
open Word

def Grid (k : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x * 2^k = z

namespace Grid
variable {k l : ℕ} {x y : ℚ}

theorem zero (k : ℕ) : Grid k 0 := ⟨0,by simp⟩
theorem one (k : ℕ) : Grid k 1 := ⟨2^k,by simp⟩

theorem add (hx : Grid k x) (hy : Grid k y) : Grid k (x+y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [add_mul,ha,hb,Int.cast_add]⟩

theorem sub (hx : Grid k x) (hy : Grid k y) : Grid k (x-y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  exact ⟨a-b, by rw [sub_mul,ha,hb,Int.cast_sub]⟩

theorem mul (hx : Grid k x) (hy : Grid l y) : Grid (k+l) (x*y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [pow_add, Int.cast_mul, ←ha, ←hb]; ring⟩

theorem pad (hx : Grid k x) (h : k ≤ l) : Grid l x := by
  simpa [Nat.add_sub_of_le h] using hx.mul (one (l-k))

theorem half (hx : Grid k x) : Grid (k+1) (x/2) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,by rw [pow_succ,←ha]; ring⟩

theorem weight (k : ℕ) : Grid k (reserve k) := by
  induction k with
  | zero => simpa [reserve] using one 0
  | succ k ih => rw [reserve_step]; exact ih.half

theorem rate (k a : ℕ) : Grid k ((a : ℚ)/2^k) := by
  exact ⟨a, by rw [div_mul_cancel₀ _ (by positivity)]; simp⟩

end Grid

def width (n : ℕ) := (n+1)^2 + 3

theorem factor_grid (S : Stage) (k : ℕ) (h : ∀ w, Grid k (S.estimate w)) (w : Word) :
    Grid (k+1) (S.factor w) := by
  induction w with
  | empty => exact Grid.one _
  | push w b ih =>
    have hh : Grid (k+1) (S.stake w) := ((h _).sub (h _)).half
    rw [Stage.factor]; split
    · unfold update; split
      · split; exact ih.add hh; exact ih.sub hh
      · exact ih
    · exact ih

variable (L : Calendar) (D : Desk)

def Fits := ∀ i j w, Grid ((L.atTime j+1)^2 + 2) (D i j w)

theorem cash_grid (fits : Fits L D) (i : ℕ) (w : Word) :
    Grid (len w * width (len w)) (cash L (delay D i) w) := by
  have aux (j : ℕ) : Grid (j * width (len w)) (book L (delay D i) j w) := by
    induction j with
    | zero => exact Grid.one _
    | succ j ih =>
      rw [book, Nat.succ_mul]
      apply Grid.mul ih
      by_cases h : len w ≤ L.atTime j
      · rw [Stage.idle _ w h]; exact Grid.one _
      · have f (v : Word) : Grid ((L.atTime j+1)^2+2) ((market L (delay D i) j).estimate v) := by
          simp only [market,delay]; split; exact fits i j v; exact Grid.zero _
        apply (factor_grid _ _ f w).pad
        unfold width
        have hh := Nat.pow_le_pow_left (show L.atTime j+1 ≤ len w+1 by omega) 2
        omega
  exact aux _

theorem mixture_grid (fits : Fits L D) (w : Word) :
    Grid (len w * width (len w) + len w) (mixture L D w) := by
  have aux (i : ℕ) : Grid (len w * width (len w) + i) (pool L D i w) := by
    induction i with
    | zero => exact Grid.one _
    | succ i ih =>
      rw [pool, mul_comm (reserve _)]
      exact ((ih.pad (by omega)).sub ((Grid.weight _).pad (by omega))).add
        ((cash_grid L D fits i w).mul (Grid.weight _))
  exact aux _

theorem mixture_upper (w : Word) : mixture L D w ≤ 2^len w := by
  induction w with
  | empty => exact le_rfl
  | push w b ih =>
    rw [len,pow_succ]
    cases b <;> linarith [mixture_pos L D (push w false), mixture_pos L D (push w true),
      mixture_fair L D w]

/-- A concrete calendar: t(j+1) = t(j)^(j+3), t(0)=16. -/
def expo : ℕ → ℕ
  | 0 => 4
  | j+1 => expo j * (j+3)

def tally (j : ℕ) := 2 ^ expo j

theorem expo_lower (j : ℕ) : j+4 ≤ expo j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [expo]; nlinarith

theorem square_power (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem tally_step (j : ℕ) : tally (j+1) = tally j ^ (j+3) := by
  unfold tally; rw [expo, pow_mul]

theorem tally_cap (j : ℕ) : tally (j+1) ≤ 2 ^ tally j := by
  have h := expo_lower j
  have he : expo (j+1) ≤ tally j := by
    rw [expo]
    apply le_trans _ (square_power (expo j) (by omega))
    nlinarith
  exact Nat.pow_le_pow_right (by decide : 0 < 2) he

theorem tally_strict : StrictMono tally := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  rw [expo]; nlinarith [expo_lower j]

def calendar : Calendar := ⟨fun j => 2^tally j - 1, by
  intro i j h
  have h₁ := Nat.pow_lt_pow_right (by decide : 1 < 2) (tally_strict h)
  have h₂ : 0 < 2^tally i := by positivity
  dsimp; omega⟩

def seedBits (j : ℕ) := 2^tally j * tally (j+1)

theorem seed_cap (j : ℕ) : seedBits j ≤ (calendar.atTime j+1)^2 := by
  have h : 0 < 2^tally j := by positivity
  simp only [calendar, Nat.sub_add_cancel h, pow_two, seedBits]
  exact Nat.mul_le_mul_left _ (tally_cap j)

#print axioms mixture_grid
end Oracle
