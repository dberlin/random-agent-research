module

public import CertifiedEvent
public import CertifiedJointClock

@[expose] public section
namespace ThresholdCounting.Certified.Records
open Counted ProductPanel Families EmpiricalAnswer
variable {I F : Type} {A : I → Type} [DecidableEq I]
    (letters : ∀ i, Roster (A i)) (io : Order I)

/-- Store a dependent word by one charged read per coordinate. The roster
head initializes the dictionary; every printed coordinate is present. -/
def restore (p : Packet) : Counted (Word A) :=
  cfillD (Q:=A) (fun i => do
    let symbol ← readSymbol letters io p i
    pure (symbol.getD (letters i).head)) (fun i => (letters i).head) io.items

variable [∀ i, DecidableEq (A i)]

lemma restore_word (x : Word A) : (restore letters io (word letters io x)).val = x := by
  rw [restore,cfillD_val]
  funext i
  simp only [bind_val,pure_val,(read_word letters io x i).1,Option.getD_some]

lemma restore_price {Y : ℕ} (hv : io.items.length ≤ Y) (ha : ∀ i, (letters i).items.length ≤ Y)
    (x : Word A) : (restore letters io (word letters io x)).cost ≤ Y*(6*Y+1) := by
  refine (cfillD_cost _ _ _ (c:=6*Y) ?_).trans (Nat.mul_le_mul_right _ hv)
  intro i
  simp only [bind_cost,pure_cost,Nat.add_zero]
  exact (read_word letters io x i).2.trans (by have := ha i; omega)

variable {K : F → Type} [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} {d : ℕ}
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool)

/-- Re-evaluate only the requested family, materialize its answer bits
in the comparison order, and read the supplied event by a key scan. -/
def familyRead (q : Query) (p : Packet) : Counted Bool := do
  let x ← restore letters io p
  let b ← Panel.fetch fo.items.length (Close45.cans letters io ko js f a i x)
  let key ← cmapM (fun k => do tick (ko i).items.length; pure (b k)) (ko i).items
  scan (ko i).items.length key q

lemma familyRead_val [∀ i k, Fintype (J i k)] (x : Word A) :
    (familyRead letters io ko js fo f a i (truth (ko i) po event) (word letters io x)).val =
      event (Families.answers f a i x) := by
  simp only [familyRead,bind_val,restore_word,Panel.fetch,Close45.cans_val,cmapM_val,pure_val]
  exact scan_truth _ _ _ _

abbrev readPrice (Y H : ℕ) := Y*(6*Y+1) + (10*H+Y^30 + (Y*(Y+1) + Y*(4*Y+8)))

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (K i)] [∀ i k, Fintype (J i k)]

lemma familyRead_price {Y : ℕ} {ε : ℚ} (w : ∀ i, A i → ℚ)
    (h : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (q : Query) (hq : q.length ≤ Y) (x : Word A) :
    (familyRead letters io ko js fo f a i q (word letters io x)).cost ≤ readPrice Y fo.items.length := by
  have hk := (tis_ko w letters io (ko i) (js i) (f i) (a i) ε).trans h
  have hv := (tis_io w letters io (ko i) (js i) (f i) (a i) ε).trans h
  have ha j := (tis_letters w letters io (ko i) (js i) (f i) (a i) ε j).trans h
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans h
  have bv := (tis_bits w letters io (ko i) (js i) (f i) (a i) ε).trans (Nat.mul_le_mul_left 2 h)
  have cost := (Close45.cans_cost letters io ko js f a ha i
    (fun k => (tis_js w letters io (ko i) (js i) (f i) (a i) ε k).trans h) x).trans
      (Close45.ans_arith big hk hv bv le_rfl le_rfl)
  simp only [familyRead,bind_cost,restore_word,Panel.fetch]
  refine Nat.add_le_add (restore_price letters io (io.length.le.trans hv) ha x)
    (Nat.add_le_add (Nat.add_le_add le_rfl cost) (Nat.add_le_add ?_ ?_))
  · refine (cmapM_cost _ _ (c:=Y) ?_).trans (Nat.mul_le_mul_right _ hk)
    intro k _
    simpa only [bind_cost,tick_cost,pure_cost,Nat.add_zero] using hk
  · exact (scan_cost _ _ _).trans (Nat.mul_le_mul hq (by omega))

end ThresholdCounting.Certified.Records
