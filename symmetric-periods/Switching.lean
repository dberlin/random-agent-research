module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace SymmetricPeriods.Switching
open Finset Function
open scoped Classical
noncomputable section

variable {P I J B : Type*} {r h : ℕ}

private def flip (a b : Fin r → P) (p : P) : P :=
  if x : ∃ i, a i = p then b x.choose
  else if y : ∃ i, b i = p then a y.choose else p

private lemma first {a : Fin r → P} (ha : Injective a) (b : Fin r → P) (i : Fin r) :
    flip a b (a i) = b i := by
  have h : ∃ j, a j = a i := ⟨i, rfl⟩
  rw [flip, dite_eq_left h, ha h.choose_spec]

private lemma second {a b : Fin r → P} (hb : Injective b) (sep : ∀ i j, a i ≠ b j)
    (i : Fin r) : flip a b (b i) = a i := by
  have h : ∃ j, b j = b i := ⟨i, rfl⟩
  rw [flip, dite_eq_right (fun ⟨j, e⟩ => sep j i e), dite_eq_left h, hb h.choose_spec]

private lemma fixed {a b : Fin r → P} {p : P} (x : ∀ i, a i ≠ p) (y : ∀ i, b i ≠ p) :
    flip a b p = p := by
  rw [flip, dite_eq_right (not_exists.mpr x), dite_eq_right (not_exists.mpr y)]

private lemma twice {a b : Fin r → P} (ha : Injective a) (hb : Injective b)
    (sep : ∀ i j, a i ≠ b j) : Involutive (flip a b) := by
  intro p
  by_cases x : ∃ i, a i = p
  · obtain ⟨i, rfl⟩ := x; rw [first ha, second hb sep]
  by_cases y : ∃ i, b i = p
  · obtain ⟨i, rfl⟩ := y; rw [second hb sep, first ha]
  rw [fixed (not_exists.mp x) (not_exists.mp y), fixed (not_exists.mp x) (not_exists.mp y)]

private abbrev Rows (h r : ℕ) :=
  ↥((range (r+1)).biUnion fun k => powersetCard k (univ : Finset (Fin h)))

private lemma volume (h r : ℕ) :
    Fintype.card (Rows h r) = ∑ k ∈ range (r+1), h.choose k := by
  rw [Fintype.card_coe, card_biUnion]
  · simp only [card_powersetCard, card_univ, Fintype.card_fin]
  · exact fun _ _ _ _ ne => disjoint_powersetCard_of_ne ne _ _

private def initial (S : Rows h r) : Fin S.val.card ↪ Fin r := by
  apply Fin.castLEEmb
  obtain ⟨k, hk, eq⟩ := mem_biUnion.mp S.property
  rw [(mem_powersetCard.mp eq).2]
  exact Nat.le_of_lt_succ (mem_range.mp hk)

private def row (S : Rows h r) (i : Fin S.val.card) : Fin h := (S.val.equivFin.symm i).val

private lemma row_inj (S : Rows h r) : Injective (row S) :=
  fun _ _ eq => S.val.equivFin.symm.injective (Subtype.ext eq)

private lemma rows_sub {S T : Rows h r} (same : ∀ i, ∃ j, row S i = row T j) :
    S.val ⊆ T.val := by
  intro x hx
  obtain ⟨i, eq⟩ := S.val.equivFin.symm.surjective ⟨x, hx⟩
  obtain ⟨j, hj⟩ := same i
  have hx' : row S i = x := congrArg Subtype.val eq
  rw [← hx', hj]
  exact (T.val.equivFin.symm j).property

/-- The `r` special places are disjoint from a board with `h` rows.
    Each placement has a witness `j` and a column for each special place.
    The special entries match their columns, whereas no board entry does.
    Switching the first `k` entries into any `k ≤ r` rows records both
    `k` and the rows in the matches alone. -/
theorem bound [Fintype P] [Fintype I] [Fintype J]
    (room : Fintype.card P ≤ Fintype.card I) (special : Fin r ↪ P)
    (board : (Fin h × B) ↪ P) (sep : ∀ i z, special i ≠ board z)
    (hit : J → I → B → Prop)
    (cover : ∀ e : P ↪ I, ∃ j, (∀ i, ∃ b, hit j (e (special i)) b) ∧
      ∀ z, ¬hit j (e (board z)) z.2) :
    (∑ k ∈ range (r+1), h.choose k) ≤ Fintype.card J := by
  choose winner good miss using cover
  choose col live using good
  let src := fun S : Rows h r => (initial S).trans special
  let dest := fun (e : P ↪ I) (S : Rows h r) (i : Fin S.val.card) =>
    board (row S i, col e (initial S i))
  have inj (e : P ↪ I) (S : Rows h r) : Injective (dest e S) :=
    fun _ _ eq => row_inj S (congrArg Prod.fst (board.injective eq))
  have dis (e : P ↪ I) (S : Rows h r) : ∀ i j, src S i ≠ dest e S j :=
    fun i _ => sep (initial S i) _
  have inv (e : P ↪ I) (S : Rows h r) := twice (src S).injective (inj e S) (dis e S)
  let send := fun (e : P ↪ I) (S : Rows h r) =>
    (⟨fun p => e (flip (src S) (dest e S) p), e.injective.comp (inv e S).injective⟩ : P ↪ I)
  have decode (e : P ↪ I) (S : Rows h r) (z : Fin h × B) :
      hit (winner e) (send e S (board z)) z.2 ↔ ∃ i, dest e S i = board z := by
    change hit _ (e (flip (src S) (dest e S) (board z))) _ ↔ _
    constructor
    · intro yes
      by_contra nope
      rw [fixed (a := src S) (fun i => sep (initial S i) z) (not_exists.mp nope)] at yes
      exact miss e z yes
    · rintro ⟨i, eq⟩
      rw [← eq, second (inj e S) (dis e S)]
      have hz : col e (initial S i) = z.2 := congrArg Prod.snd (board.injective eq)
      rw [← hz]; exact live e (initial S i)
  have recover {e f : P ↪ I} {S T : Rows h r} (wj : winner e = winner f)
      (out : send e S = send f T) (i : Fin S.val.card) :
      ∃ j, (row S i, col e (initial S i)) = (row T j, col f (initial T j)) := by
    have yes := (decode e S (row S i, col e (initial S i))).mpr ⟨i, rfl⟩
    rw [wj, out] at yes
    obtain ⟨j, hj⟩ := (decode f T _).mp yes
    exact ⟨j, board.injective hj.symm⟩
  have sub {e f : P ↪ I} {S T : Rows h r} (wj : winner e = winner f)
      (out : send e S = send f T) : S.val ⊆ T.val := rows_sub fun i => by
    obtain ⟨j, hj⟩ := recover wj out i
    exact ⟨j, congrArg Prod.fst hj⟩
  let code := fun x : (P ↪ I) × Rows h r => (winner x.1, send x.1 x.2)
  have unique : Injective code := by
    rintro ⟨e, S⟩ ⟨f, T⟩ eq
    obtain ⟨wj, out⟩ : winner e = winner f ∧ send e S = send f T := Prod.mk.inj eq
    have st : S = T := Subtype.ext (Subset.antisymm (sub wj out) (sub wj.symm out.symm))
    subst T
    have same : dest e S = dest f S := by
      funext i
      obtain ⟨j, hj⟩ := recover wj out i
      have ij := row_inj S (show row S i = row S j from congrArg Prod.fst hj)
      subst j
      exact congrArg board hj
    have ef : e = f := by
      ext p
      have back := congrArg (fun g : P ↪ I => g (flip (src S) (dest e S) p)) out
      change e (flip (src S) (dest e S) _) = f (flip (src S) (dest f S) _) at back
      rwa [← same, inv e S] at back
    rw [ef]
  have count := Fintype.card_le_of_injective code unique
  have positive : 0 < Fintype.card (P ↪ I) := Fintype.card_pos_iff.mpr
    (Embedding.nonempty_of_card_le room)
  rw [Fintype.card_prod, Fintype.card_prod, volume, Nat.mul_comm (Fintype.card J)] at count
  exact Nat.le_of_mul_le_mul_left count positive

end
end SymmetricPeriods.Switching
