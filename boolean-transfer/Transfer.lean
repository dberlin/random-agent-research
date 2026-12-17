module
public import Degree
public import Disperser

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Module
open scoped Classical
variable {m D p N T k n : ℕ} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]
variable (e : Encoding m D E)

abbrev Extra (D p : ℕ) := (Fin D ⊕ Fin D) ⊕ Fin p
abbrev Wires (m D p : ℕ) := Fin m ⊕ Extra D p

def extras (s : Seed D) (z : Cube p) : Extra D p → Bit := Sum.elim (Sum.elim s.1 s.2) z

def wireEquiv (m D p : ℕ) : Input m D p ≃ (Wires m D p → Bit) where
  toFun x := Sum.elim x.1 (extras x.2.1 x.2.2)
  invFun x := (x ∘ Sum.inl, (fun i => x (.inr (.inl (.inl i))), fun i => x (.inr (.inl (.inr i)))),
    fun i => x (.inr (.inr i)))
  left_inv := by intro x; rfl
  right_inv := by intro x; funext i; rcases i with i | ((i|i)|i) <;> rfl

@[simp] theorem input_size (m D p : ℕ) : Fintype.card (Input m D p) = 2^(m + (D+D) + p) := by
  simp only [Fintype.card_prod, card_cube, pow_add, mul_assoc]

/-- Balance holds exactly, including on each data/seed slice. -/
theorem balanced (hp : 0 < p) (c : Bit) :
    (univ.filter fun x : Input m D p => family e x = c).card * 2 = Fintype.card (Input m D p) := by
  let d : Input m D p := (0,0,Pi.single ⟨0,hp⟩ 1)
  have he (x : Input m D p) : family e (x+d) = family e x + 1 := by
    simp [d, family, sum_add_distrib, Pi.single_apply, add_assoc]
  have hf (x : Input m D p) : family e x = c ↔ ¬ family e (x+d) = c := by
    rw [he]; rcases bitCases (family e x) with h|h <;> rw [h] <;>
      rcases bitCases c with h'|h' <;> rw [h'] <;> decide
  let P := fun x : Input m D p => family e x = c
  have h := Fintype.sum_equiv (Equiv.addRight d) (fun x => if P x then (1:ℕ) else 0)
    (fun x => if ¬ P x then (1:ℕ) else 0) (fun x => if_congr (hf x) rfl rfl)
  rw [sum_boole, Nat.cast_id, sum_boole, Nat.cast_id] at h
  rw [mul_two]
  have hh := card_filter_add_card_filter_not (s := univ) P
  rw [← h, card_univ] at hh
  exact hh

/-- Averaging with a count of exceptional seeds. A quantitative version
that never divides by the acceptance density, even for the empty set. -/
theorem exceptional_sum {S : Type} [Fintype S] (G : S → Prop) [DecidablePred G]
    {r a : ℕ} (cnt : S → ℕ) (hcnt : ∀ s, cnt s ≤ r) (ha : a+1 ≤ 2*m)
    (bad : (univ.filter fun s => ¬ G s).card * 2^(2*m) ≤ Fintype.card S)
    (good : ∀ s, G s → cnt s * 2^(a+1) ≤ r) :
    (∑ s, cnt s) * 2^a ≤ Fintype.card S * r := by
  have hb : (univ.filter fun s => ¬ G s).card * 2^(a+1) ≤ Fintype.card S :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)).trans bad
  have h (s) : cnt s * 2^(a+1) ≤ r + (if ¬ G s then r * 2^(a+1) else 0) := by
    split
    · exact (Nat.mul_le_mul_right _ (hcnt s)).trans (Nat.le_add_left _ _)
    · rename_i hn; rw [add_zero]; exact good s (not_not.mp hn)
  have he := sum_le_sum (s := univ) (fun s _ => h s)
  rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, card_univ, mul_left_comm _ r, pow_succ] at he
  have hc := Nat.mul_le_mul_left r hb
  rw [pow_succ,mul_comm r (Fintype.card S)] at hc
  rw [← mul_assoc] at he
  omega

theorem fiber_card (P : Program (Wires m D p) N) (T : ℕ) (i : Fin m) :
    (P.accepted T).card = ∑ s : Seed D, ∑ z : Cube p, ((P.fixBits (extras s z) i).accepted T).card := by
  let f := fun x => if P.accepts T x then (1 : ℕ) else 0
  have h := Fintype.sum_equiv (wireEquiv m D p) (f ∘ wireEquiv m D p) f (fun _ => rfl)
  unfold Program.accepted
  rw [Fintype.sum_prod_type] at h
  simp only [Function.comp_apply, f] at h
  conv_rhs at h => rw [sum_boole, Nat.cast_id]
  rw [← h, sum_comm, Fintype.sum_prod_type]
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro z _
  rw [sum_boole, Nat.cast_id]; congr 1
  ext x; simp only [mem_filter, Program.fixBits_accepts]; rfl

/-- Full degree-five transfer: arbitrary sound deadline acceptance, either
color, and no seed or density assumption. The sole program input is the
external, target-independent embedded-rectangle theorem. -/
theorem transfer (hm : 1 ≤ m) (hd : 11*m ≤ D) (hp : 0 < p) (extract : Extraction m k)
    (P : Program (Wires m D p) N) (ht : T ≤ k*m) (c : Bit)
    (sound : ∀ x : Input m D p, P.accepts T (wireEquiv m D p x) → family e x = c)
    (a : ℕ) (ha : a+1 ≤ m/budget k) :
    (P.accepted T).card * 2^a ≤ N * Fintype.card (Input m D p) := by
  have hn : 2 ≤ N := by
    by_contra! h
    have hs : P.source = P.sink := Fin.ext (by omega)
    have hall (x : Input m D p) : family e x = c := sound x ⟨0,Nat.zero_le _, hs ▸ Program.Path.nil _⟩
    have hb := balanced e hp c
    simp only [hall, filter_true, card_univ] at hb
    have hpos : 0 < Fintype.card (Input m D p) := Fintype.card_pos
    omega
  let i : Fin m := ⟨0,hm⟩
  let cnt := fun s => ∑ z : Cube p, ((P.fixBits (extras s z) i).accepted T).card
  have hcnt (s) : cnt s ≤ Fintype.card (Cube p) * (N * 2^m) := by
    calc
      _ ≤ ∑ _z : Cube p, N * 2^m := by
        apply sum_le_sum; intro z _
        refine (card_le_univ _).trans ?_
        rw [card_cube]; exact Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by simp
  have good (s) (hs : Good e s) : cnt s * 2^(a+1) ≤ Fintype.card (Cube p) * (N * 2^m) := by
    unfold cnt; rw [sum_mul]
    calc
      _ ≤ ∑ _z : Cube p, N * 2^m := by
        apply sum_le_sum; intro z _
        refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)).trans ?_
        apply data_bound e extract _ hn ht hs (c - ∑ j, z j)
        intro x hx
        apply eq_sub_iff_add_eq.mpr
        exact sound (x,s,z) ((P.fixBits_accepts _ i x T).mp hx)
      _ = _ := by simp
  rw [fiber_card P T i]
  have hax : a+1 ≤ 2*m := (ha.trans (Nat.div_le_self _ _)).trans (by omega)
  refine (exceptional_sum (Good e) cnt hcnt hax (simultaneous e hm hd) good).trans_eq ?_
  simp only [Fintype.card_prod, card_cube]; ring

#print axioms balanced
#print axioms transfer
end BooleanTransfer
