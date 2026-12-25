module
public import LinearFiber
public import LinearColumns

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

/-- Select the j-th pattern decoding to a given label. The ordered set is taken
    inside the binary patterns, never inside the much larger symbol words. -/
def selectPattern {k m : ℕ} (read : (Fin k → Bool) → Fin (2^m)) (s : Fin (2^m))
    (count : Fintype.card {b // read b = s} * 2^m = 2^k) (le : m ≤ k) :
    Fin (2^(k-m)) ≃ {b // read b = s} :=
  let V := univ.filter (fun i => read (word k i) = s)
  let map : V ≃ {b // read b = s} :=
    Equiv.subtypeEquiv (word k) (fun _ => by simp [V])
  have size : V.card = 2^(k-m) := by
    rw [← Fintype.card_coe, Fintype.card_congr map]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^m)
      (count.trans (Nat.pow_sub_mul_pow 2 le).symm)
  (V.orderIsoOfFin size).toEquiv.trans map

open scoped Classical in
structure Directory {T A S : Type} [Fintype T] [Fintype A] [Fintype S] [DecidableEq S]
    (decode : (T → A) → S) where
  split : A ≃ Bool × Fin (Fintype.card A / 2)
  read : (T → Bool) → S
  factor : ∀ x, decode x = read (fun i => (split (x i)).1)
  count : ∀ s, Nat.card {b // read b = s} * Fintype.card S = 2^Fintype.card T

variable {N t : ℕ}

/-- The alphabet order is the bit followed by its within-half position. -/
def halves (t : ℕ) : Letter t ≃ Bool × Fin (Fintype.card (Letter t) / 2) :=
  let h : alphabet t = 2 * (Fintype.card (Letter t) / 2) := by
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _]
    exact (Nat.mul_div_cancel' (show 2 ∣ alphabet t from
      dvd_pow_self 2 (by omega : 2*(t+12) ≠ 0))).symm
  (finCongr h).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _)))

def reader (N : ℕ) : (Group N → Bool) → Label N :=
  readBits (signs (labels N)) (greedyColumns (Equiv.refl _) (groups N))

open scoped Classical in
def Regular {T A S : Type} [Fintype T] [Fintype A] [Fintype S] [DecidableEq S]
    (decode : (T → A) → S) (split : A ≃ Bool × Fin (Fintype.card A / 2))
    (read : (T → Bool) → S) : Prop :=
  (∀ x, decode x = read (fun i => (split (x i)).1)) ∧
  ∀ s, Nat.card {b // read b = s} * Fintype.card S = 2^Fintype.card T

abbrev Ready (S : Slot N t) := Regular S.decode (halves t) (reader N)

def directory {S : Slot N t} (h : Ready S) : Directory S.decode :=
  ⟨halves t, reader N, h.1, h.2⟩

abbrev Digit (N t : ℕ) := Fin (2^(groups N - labels N)) ×
  (Group N → Fin (Fintype.card (Letter t) / 2))

/-- The two factors of a digit after the slot number are the pattern index
    and the independent within-half indices. -/
def Directory.pick {decode : (Group N → Letter t) → Label N} (book : Directory decode)
    (le : labels N ≤ groups N) (s : Label N) : Digit N t ≃ {a // decode a = s} :=
  let pat := selectPattern book.read s (by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Group, Label, Fintype.card_fin] using book.count s) le
  (Equiv.prodCongr pat (Equiv.refl _)).trans
    (binaryFiberEquiv book.split book.read decode book.factor s)

theorem Directory.binary {decode : (Group N → Letter t) → Label N} (book : Directory decode) :
    Binary decode := ⟨fun a => (book.split a).1, book.read, book.factor⟩

#check selectPattern
#print axioms selectPattern
#check Directory.pick
#print axioms Directory.pick
end PartialComposition.Secret.Linear
