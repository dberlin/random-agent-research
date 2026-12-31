module

public import AtomReserve
public import AtomTotal
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Schedule Branch Exec

/-- The common part of the threshold used in `theorem10_lower_entropy`.
    No choice of ε is needed merely for fitting the fixed dictionary. -/
def threshold (B : ℕ) := 2^(2^B)

lemma large_window {s B : ℕ} (hs : threshold B ≤ s) : B ≤ window s :=
  le_clog_of_pow_le (le_clog_of_pow_le hs)

lemma budget_fit {s : ℕ} (enough : 2^256 ≤ window s) :
    0 < tail s ∧ (dictionary s).card + reserved s ≤ s := by
  have large : 32 ≤ window s :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 256)).trans enough
  have tail_ok := tail_large enough
  have reserve := reserve_half large tail_ok
  have scale : 2 ≤ 2^(2*window s) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 1 ≤ 2*window s)
  have dict := (Nat.mul_le_mul_right (dictionary s).card scale).trans (dictionary_saving enough)
  omega

/-- The registered counting proof uses a smaller dyadic fanout cap. Its
    value is always admissible for the manuscript's exact integer cap. -/
lemma cap_compare {s : ℕ} (pos : 0 < s) (high : 0 < height s) :
    rounded s ≤ cap s ∧ cap s < 2 * rounded s := by
  let t := 10*height s
  have good : 0 < t := by unfold t; omega
  have lo : Nat.log 2 s / t * t ≤ Nat.log 2 s := Nat.div_mul_le_self ..
  have hi : Nat.log 2 s < (Nat.log 2 s / t + 1) * t := by
    have eq := Nat.div_add_mod (Nat.log 2 s) t
    have lt := Nat.mod_lt (Nat.log 2 s) good
    rw [add_mul,one_mul,mul_comm _ t]
    omega
  constructor
  · rw [cap_iff high,rounded,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) lo).trans (Nat.pow_log_le_self 2 pos.ne')
  · by_contra! bad
    have paid := (cap_iff high _).mp bad
    rw [rounded,mul_comm 2,← pow_succ,← pow_mul] at paid
    exact hi.not_ge ((Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mpr paid)

/-- Both the power-of-two and the exact-root variants satisfy the full
    gate conclusion, with the same computed dictionary and layer sizes. -/
theorem eventual_path {s B : ℕ} (big : 2^256 ≤ B) (hs : threshold B ≤ s)
    {w : Writer} (ok : Correct w) {d : ℕ} {L : List Entry}
    (ac : Accepted w (atoms s) d L) (order : L.map Entry.level = levels s) :
    ∃ f : Fin L.length → Table (Data s), Follows s L f ∧ AllGatesSet (result s L f) s ∧
      ∀ g ∈ result s L f, MonotoneTable g := by
  obtain ⟨pos,fit⟩ := budget_fit (big.trans (large_window hs))
  have high (e : Entry) (he : e ∈ L) : e.level ≤ height s :=
    levels_high s _ (order ▸ List.mem_map_of_mem he)
  obtain ⟨f,hf,cert⟩ := accepted_program ok ac high
  have len := congrArg List.length order
  rw [List.length_map,levels_length _ pos] at len
  rw [show (dictionary s).card + (L.length - atoms s) = s by omega] at cert
  exact ⟨f,hf,cert⟩

end Multi.UnorderedGap.Atoms
