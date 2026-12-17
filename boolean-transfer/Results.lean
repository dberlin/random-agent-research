module
public import Generator

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset
open scoped Classical
variable {n k m N T M : ℕ}

/-- Companion rectangle input with integer powers for the side lengths
and min-entropies. The log-size threshold is rounded down. -/
def RectangleInput (M : ℕ) : Prop :=
  ∀ m ≥ M, ∀ k ≥ 1, ∀ {N T : ℕ} (P : Program (Fin m) N), 2 ≤ N → T ≤ k*m →
    N * 2^m < (P.accepted T).card * 2^(m/budget k) →
    ∃ (A B : Finset (Fin m)) (U : Finset (Side A)) (V : Finset (Side B)) (b : Cube m),
      Disjoint A B ∧ m^9 ≤ A.card^10 ∧ A.card ≤ B.card ∧
      2^(255*A.card) ≤ U.card^256 ∧ 2^(255*B.card) ≤ V.card^256 ∧
      ∀ u ∈ U, ∀ v ∈ V, P.accepts T (b + ext0 B v + ext0 A u)

theorem RectangleInput.extract (h : RectangleInput M) :
    ∀ m ≥ max M 65536, ∀ k ≥ 1, Extraction m k := by
  intro m hm k hk N T P hn ht hs
  obtain ⟨A,B,U,V,b,dis,ha,hab,hu,hv,he⟩ := h m (by omega) k hk P hn ht hs
  have hpow : 256*m ≤ A.card^2 := by
    apply (Nat.pow_le_pow_iff_left (show (5:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow, ← pow_mul]
    refine le_trans ?_ ha
    have h8 : 256^5 ≤ m^4 := le_trans (by decide : (256:ℕ)^5 ≤ 65536^4)
      (Nat.pow_le_pow_left (by omega) _)
    exact (Nat.mul_le_mul_right _ h8).trans_eq (pow_add m 4 5).symm
  have hlo : 256 ≤ A.card := by
    apply (Nat.pow_le_pow_iff_left (show (2:ℕ) ≠ 0 by decide)).mp
    omega
  refine ⟨A,B,U,V,b,dis,hlo,by simpa only [sq] using hpow,?_,?_,he⟩
  · apply (Nat.pow_le_pow_iff_left (show (256:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hu
  · apply (Nat.pow_le_pow_iff_left (show (256:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hv

abbrev FullProgram (n N : ℕ) := Program (Wires (n/70) (width (n/70)) (padding n)) N

def Decides (hn : 70 ≤ n) (P : FullProgram n N) (T : ℕ) (c : Bit) :=
  ∀ x, P.accepts T (wireEquiv _ _ _ x) ↔ largeFamily hn x = c

theorem complete_size (h : RectangleInput M) (hn : 70 ≤ n) (hm : 70 * max M 65536 ≤ n)
    (hk : 1 ≤ k) (P : FullProgram n N) (ht : T ≤ k*n) (c : Bit) (hc : Decides hn P T c) :
    2^(n/rate k) ≤ 2*N := by
  obtain ⟨_,hb,hsize⟩ := asymptotic h.extract hn hm
  have he : (P.accepted T).card = (univ.filter fun x => largeFamily hn x = c).card := by
    have he' := Fintype.sum_equiv (wireEquiv (n/70) (width (n/70)) (padding n))
      (fun x => if largeFamily hn x = c then (1:ℕ) else 0)
      (fun x => if P.accepts T x then (1:ℕ) else 0) (fun x => if_congr (hc x).symm rfl rfl)
    rw [sum_boole,Nat.cast_id,sum_boole,Nat.cast_id] at he'; exact he'.symm
  have hf := hb c; rw [← he] at hf
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (P.accepted T).card by
    have hpos : 0 < (2:ℕ)^n := by positivity
    omega)
  refine (hsize k hk P ht c (fun x => (hc x).mp)).trans_eq ?_
  rw [← hf]; ring

/-- A semantic read-k witness may repeat variables, but its total cost is
at most k times the number of input coordinates. -/
theorem bounded_witness_size (h : RectangleInput M) (hn : 70 ≤ n) (hm : 70 * max M 65536 ≤ n)
    (hk : 1 ≤ k) (P : FullProgram n N) (c : Bit)
    (sound : ∀ x t, P.Path (wireEquiv _ _ _ x) P.source P.sink t → largeFamily hn x = c)
    (witness : ∀ x, largeFamily hn x = c → ∃ t ≤ k*n, P.Path (wireEquiv _ _ _ x) P.source P.sink t) :
    2^(n/rate k) ≤ 2*N := by
  apply complete_size h hn hm hk P le_rfl c
  exact fun x => ⟨fun ⟨t,_,ht⟩ => sound x t ht,witness x⟩

#print axioms RectangleInput.extract
#print axioms complete_size
#print axioms bounded_witness_size
end BooleanTransfer
