module

public import Amplify
public import Phases
import Scales
import Hash
import Thinning
import Masks
import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

/-- The unit of cost is `a` gates, and the unit of accuracy is `a * log₂ s` bits.
    The lower endpoint on `a` pays for the entire shared library. -/
def ParitySupply (n s L : ℕ) : Prop :=
  ∀ a : ℕ, s ≤ a * Nat.log 2 s →
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : R → Table (Addr n)),
      (∀ r, Small (L*a) (A r)) ∧ Biased A (1 / (2:ℝ)^(a * Nat.log 2 s))

private theorem build_supply {s n k i : ℕ} (hk : 4*i+2 ≤ k) (hl : Nat.log 2 s ≤ 800*k)
    (hsize : (2^(2*k))^73 * Nat.log 2 s ≤ s) (hn : n ≤ 2^(2*k))
    (hi : n ≤ (2*k)*(i+3)) (hs : 0 < s) : ParitySupply n s (1+(5*i+4)*800) := by
  let B := 2^(2*k)
  have hB : 4 ≤ B := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
  let K := GaloisField 2 ((2*k)*10)
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = B^10 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 ((2*k)*10) (by omega), pow_mul]
  have hc := fun (x y : Addr n) (h : x ≠ y) => collision hB hn hK h
  obtain ⟨U, _, _, T, hU, hT, ht⟩ := thinning hB hK hc
  obtain ⟨V, _, _, M, hV, hM, hm⟩ := masks hB hK hc ⟨2*k, rfl⟩
  have hcard : Fintype.card (Addr n) ≤ B^(i+3) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hi
  obtain ⟨R, _, _, A, hA, hb⟩ := scales hB ht hm i hcard
  let F := Sum.elim T M
  have hF (z : U ⊕ V) : Small (B^38) (F z) := by
    have he : ∃ t : K, Entry (F z) t := by
      cases z with
      | inl u => exact hT u
      | inr v => exact hM v
    obtain ⟨t, he⟩ := he
    exact entry_small hB hn hK he
  have hcost : Fintype.card (U ⊕ V) * B^38 ≤ B^73 := by
    rw [Fintype.card_sum]
    have hu := hU.trans (Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 30 ≤ 34))
    calc
      _ ≤ (B^34 + B^34) * B^38 := by gcongr
      _ ≤ (B^34 * B) * B^38 := by rw [← mul_two]; gcongr; omega
      _ = B^73 := by rw [← pow_succ, ← pow_add]
  have hb' : Biased A (1 / (2:ℝ)^k) := by
    intro S hS
    refine (hb S hS).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    have h : 4*i+2 ≤ 2^k := hk.trans Nat.lt_two_pow_self.le
    exact_mod_cast (show (4*i+2)*2^k ≤ B by
      unfold B; rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ h)
  intro a ha
  have hlog : 0 < Nat.log 2 s := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at ha; omega)
  have hcosta := le_of_mul_le_mul_right (hsize.trans ha) hlog
  have hwire (r : R) : Run (inputs n ∪ Set.range F) (5*i) (A r) :=
    (hA r).weaken Set.subset_union_right
  obtain ⟨W, _, _, G, hg, hbg⟩ := Pack.amplify hwire hb' (Or.inl (Or.inl ⟨false, rfl⟩)) (800*a)
  refine ⟨W, inferInstance, inferInstance, G, fun w => ?_, fun S hS => (hbg S hS).trans ?_⟩
  · apply Run.mono (library F hF (hg w))
    calc
      _ ≤ a + (5*i+4)*(800*a) := Nat.add_le_add_right (hcost.trans hcosta) _
      _ = _ := by ring
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left a hl).trans_eq (by ring)))

/-- Only the number of scales depends on the polynomial relating the table size to `s`. -/
theorem parity_supply (C : ℕ) : ∃ L N : ℕ, ∀ s n : ℕ, N ≤ s → n ≤ C * Nat.log 2 s →
    ParitySupply n s L := by
  let i := 400 * (C+1)
  refine ⟨1+(5*i+4)*800, 2^(400*(4*i+2)), ?_⟩
  intro s n hs hn
  have hpos : 0 < s := lt_of_lt_of_le (by positivity) hs
  let k := Nat.log 2 s / 400
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  have hk : 4*i+2 ≤ k :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 400)).mpr ((Nat.mul_comm _ _).le.trans hlog)
  have hl : Nat.log 2 s ≤ 800*k := by
    clear hs
    unfold k
    omega
  have hi : (C+1)*Nat.log 2 s ≤ (2*k)*i := by
    exact (Nat.mul_le_mul_left (C+1) hl).trans_eq (by unfold i; ring)
  have hn' : n ≤ (2*k)*i := hn.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hi)
  have hB : (2*k)*i ≤ 2^(2*k) := by
    rw [Nat.mul_comm (2*k), ← Nat.mul_assoc, two_mul k, pow_add]
    have hsmall : ∀ j : ℕ, j*2 ≤ 4*j+2 := fun j => by omega
    exact Nat.mul_le_mul (((hsmall i).trans hk).trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
  apply build_supply hk hl _ (hn'.trans hB) (hn'.trans (Nat.mul_le_mul_left _ (Nat.le_add_right i 3))) hpos
  have hL : Nat.log 2 s ≤ 2^(2*k) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos C)).trans (hi.trans hB)
  calc
    _ ≤ (2^(2*k))^73 * 2^(2*k) := Nat.mul_le_mul_left _ hL
    _ = 2^((2*k)*74) := by rw [← pow_succ, ← pow_mul]
    _ ≤ 2^Nat.log 2 s := Nat.pow_le_pow_right (by decide)
      ((show ∀ j : ℕ, 2*j*74 ≤ j*400 from fun j => by omega) k |>.trans (Nat.div_mul_le_self _ _))
    _ ≤ s := Nat.pow_log_le_self 2 hpos.ne'

/-- Uniform quantitative statement for both applications. -/
def Supply (n s d L : ℕ) : Prop :=
  ∀ a : ℕ, s ≤ a * Nat.log 2 s →
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : R → Table (Addr n)),
      (∀ r, Small (L*a) (A r)) ∧ Fools d A (1 / (2:ℝ)^(a * Nat.log 2 s))

private theorem lift_supply (d L : ℕ) : ∃ K : ℕ, ∀ n s : ℕ, 2 ≤ s → ParitySupply n s L →
    Supply n s d K := by
  induction d with
  | zero =>
    refine ⟨0, fun n s _ _ a _ => ⟨Unit, inferInstance, inferInstance, fun _ _ => false,
      fun _ => .output (Or.inl ⟨false, rfl⟩), ?_⟩⟩
    intro P hp
    rw [Degree] at hp
    have he : P = fun _ => P (fun _ => false) := funext fun x => hp x _
    rw [he]
    simp only [Fintype.expect_const, sub_self, abs_zero]
    positivity
  | succ d ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨4*L+4*K+4, ?_⟩
    intro n s hs h a ha
    have ha' : s ≤ (4*a)*Nat.log 2 s := by rw [mul_assoc]; omega
    obtain ⟨R, _, _, A, hA, hb⟩ := h _ ha'
    obtain ⟨S, _, _, Y, hY, hy⟩ := hK n s hs h _ ha'
    refine ⟨R × S, inferInstance, inferInstance, fun p => bx (A p.1) (Y p.2), ?_, ?_⟩
    · intro p
      apply Run.mono (Pack.combine (hA p.1) (hY p.2))
      have ha0 : 1 ≤ a := Nat.pos_of_ne_zero (fun e => by rw [e, zero_mul] at ha; omega)
      nlinarith
    · apply phase_step hb hy (by positivity)
      rw [mul_assoc 4 a]
      exact Pack.error_step (hs.trans ha)

theorem source (C d : ℕ) : ∃ K N : ℕ, 1 ≤ K ∧ 4 ≤ N ∧ ∀ s n : ℕ, N ≤ s →
    n ≤ C * Nat.log 2 s → Supply n s d K := by
  obtain ⟨L, N, h⟩ := parity_supply C
  obtain ⟨K, hk⟩ := lift_supply d L
  refine ⟨K+1, N+4, by omega, by omega, ?_⟩
  intro s n hs hn a ha
  obtain ⟨R, _, _, A, hw, hf⟩ := hk n s (by omega) (h s n (by omega) hn) a ha
  exact ⟨R, inferInstance, inferInstance, A,
    fun r => Run.mono (hw r) (Nat.mul_le_mul_right _ (Nat.le_succ _)), hf⟩

end
end Probes
