module

public import BinarySize
public import RationalLoop

@[expose] public section

namespace ThresholdCounting

lemma Fits.weaken {q : ℚ} {b c : ℕ} (h : Fits q b) (le : b ≤ c) : Fits q c := by
  obtain ⟨x,y,hy,e,u,v⟩ := h
  have t : (2:ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) le
  exact ⟨x,y,hy,e,u.trans t,v.trans t⟩

/-- Applies to each partial sum, also with repetitions or no entries. -/
lemma Fits.list_total {P : Type} {f : P → ℚ} {b : ℕ} (h : ∀ p, Fits (f p) b) (ps : List P) :
    Fits (ps.map f).sum ((b+1)*ps.length) := by
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil]; exact Fits.zero
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    convert (h p).add ih using 1; omega

namespace Selection
variable {P : Type} [DecidableEq P]

lemma count_le (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) (j : ℕ) (p : P) :
    (rationalDraws a K w j).1 p ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [rationalDraws]
    dsimp only
    exact Nat.add_le_add ih (by split <;> decide)

/-- Widths are exponents for both numerator and denominator, not the sum
of their bit lengths. B is the width of one Gram entry, W one weight. -/
def termWidth (m B W : ℕ) := (Nat.log 2 m + 1) + ((Nat.log 2 m + 1) + W) + 1 + B

def scoreWidth (m n B W : ℕ) := 1 + (termWidth m B W + 1)*n + B + 1

variable {m j B W : ℕ} {K : P → P → ℚ} {w : P → ℚ}

lemma term (a : Roster P) (hk : ∀ p q, Fits (K p q) B) (hw : ∀ p, Fits (w p) W)
    (hj : j < m) (p q : P) :
    Fits ((((rationalDraws a K w j).1 p : ℚ) - ↑(j+1 : ℕ) * w p) * K p q)
      (termWidth m B W) := by
  have cap := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have hc := Fits.nat (((count_le a K w j p).trans hj.le).trans cap)
  have hr := (Fits.nat (Nat.succ_le_of_lt hj |>.trans cap)).mul (hw p)
  rw [sub_eq_add_neg]
  exact (hc.add hr.neg).mul (hk p q)

theorem score (a : Roster P) (hk : ∀ p q, Fits (K p q) B) (hw : ∀ p, Fits (w p) W)
    (hj : j < m) (q : P) :
    Fits (drawScore a K w (rationalDraws a K w j).1 (j+1) q)
      (scoreWidth m a.items.length B W) := by
  have total := Fits.list_total (fun p => term a hk hw hj p q) a.items
  exact (Fits.two.mul total).add (hk q q)

/-- Both cross-products in every comparison, including ties and the
winner returned by a recursive call on a suffix of the roster. -/
theorem comparison (a : Roster P) (hk : ∀ p q, Fits (K p q) B) (hw : ∀ p, Fits (w p) W)
    (hj : j < m) (p q : P) :
    let cost := drawScore a K w (rationalDraws a K w j).1 (j+1)
    let b := scoreWidth m a.items.length B W
    scalarBits (cost p) ≤ 2*(b+1) ∧ (cost p).num.natAbs * (cost q).den ≤ 2^(b+b) := by
  have x := score a hk hw hj p
  have y := score a hk hw hj q
  exact ⟨x.bits, (Nat.mul_le_mul x.reduced.1 y.reduced.2).trans_eq (pow_add ..).symm⟩

end Selection

namespace ProductPanel
variable {I U : Type} {A : I → Type} [DecidableEq I] {m d : ℕ}

def gramWidth (h b : ℕ) := (b+1)*h + (Nat.log 2 h + 1)

lemma measure_fits (us : Roster U) (tests : U → Test A) (S : Finset I)
    (estimate : Test A → ℚ × ℕ) (x y : Word A) {b : ℕ}
    (h : ∀ u, Fits (estimate (child (tests u) S x y)).1 b) :
    Fits (measure us tests S estimate x y).1 (gramWidth us.items.length b) := by
  rw [measure_eq]
  exact (Fits.list_total h us.items).div (Fits.digits _)

/-- At a recursive node charge each input test against its own original
panel entry. Only the new list length, not any deeper score width, enters
its contribution to the Gram matrix. -/
theorem recursive_comparison [∀ i, DecidableEq (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (us : Roster U) (tests roots : U → Test A) (rows : RationalFactor A → List (ℚ × ℚ))
    {R W depth : ℕ} (path : ∀ u, Descends (roots u) depth (tests u))
    (hr : ∀ u, ∀ t ∈ roots u, ∀ x, t.eval x ∈ rows t)
    (cost : ∀ u, payload rows (roots u) ≤ R) (valid : ∀ u, Valid (roots u) (d+(depth+1)))
    (S : Finset I) (i : I) (hw : ∀ z, Fits (w i z) W) (hm : 0 < m) (D : Fin m → Word A)
    {ρ : ℚ} (hp : 0 < ρ) {j : ℕ} (hj : j < m) (p q : Fin m × A i) :
    let a := (Roster.indices hm).pairs (letters i)
    let x := extend D i
    let estimate := fun l : Test A =>
      let sub := compress w letters order d ρ hp single (fun _ => l)
      (realMean l sub.1, sub.2)
    let K := (a.cache fun v => a.cache fun z => measure us tests (insert i S) estimate (x v) (x z)).1
    let score := drawScore a K (weight w i) (rationalDraws a K (weight w i) j).1 (j+1)
    let n := count order.items.length single.items.length ρ
    let b := 2*(R * 2^(depth+1) + (Nat.log 2 n + 1) + 1)
    let s := Selection.scoreWidth m a.items.length (gramWidth us.items.length b) (W + (Nat.log 2 m + 1))
    scalarBits (score p) ≤ 2*(s+1) ∧ (score p).num.natAbs * (score q).den ≤ 2^(s+s) := by
  intro a x estimate K score n b s
  have hn : 0 < n := count_pos (roster_pos single) hp
  have hk (v z) : Fits (K v z) (gramWidth us.items.length b) := by
    simp only [K,Roster.cache_eq]
    apply measure_fits
    intro u
    let l := child (tests u) (insert i S) (x v) (x z)
    have path' : Descends (roots u) (depth+1) l := (path u).step _ _ _
    have h := path'.mean_payload rows (hr u) (valid u) hn
      (compress w letters order d ρ hp single (fun _ => l)).1
    refine (Fits.of_bits (estimate l).1).weaken (h.trans ?_)
    unfold b
    gcongr
    exact cost u
  exact Selection.comparison a hk (fun v => (hw v.2).div (Fits.digits m)) hj p q

end ProductPanel
end ThresholdCounting
