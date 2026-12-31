module
public import GaussFamilyBudget

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

private lemma total {X h n m t u s o e : ℕ} (big : 2 ≤ X) (he : 1 ≤ e)
    (hh : h ≤ X) (hn : n ≤ X) (hm : m ≤ X) (ht : t ≤ X) (hu : u ≤ X)
    (hs : s ≤ (h+1)^60 * X^e) (ho : o ≤ X^64) :
    tariff h n m t u s o ≤ (X^e)^220 := by
  let Z := X^e
  have xz : X ≤ Z := Nat.le_self_pow (Nat.ne_of_gt he) _
  have hz := big.trans xz
  have : Fact (2 ≤ Z) := ⟨hz⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Z 1 Z 1 0 := ⟨by simp⟩
  have : Pw Z 1 h 1 0 := ⟨by simpa using hh.trans xz⟩
  have : Pw Z 1 n 1 0 := ⟨by simpa using hn.trans xz⟩
  have : Pw Z 1 m 1 0 := ⟨by simpa using hm.trans xz⟩
  have : Pw Z 1 t 1 0 := ⟨by simpa using ht.trans xz⟩
  have : Pw Z 1 u 1 0 := ⟨by simpa using hu.trans xz⟩
  have : Pw Z 1 o 64 0 := ⟨by simpa using ho.trans (Nat.pow_le_pow_left xz _)⟩
  have read : s ≤ Z^124 := hs.trans (Pw.bound1 Z ((h+1)^60 * Z) hz (by decide))
  have : Pw Z 1 s 124 0 := ⟨by simpa using read⟩
  unfold tariff
  exact Pw.bound1 Z _ hz (by decide)

abbrev familyExponent (k d : ℕ) := meshExponent d * 140 * (k+2) * (198201*2^d) * 220

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Nonempty F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)

private lemma power_envelope (r k d : ℕ) :
    (envelope (r ^ meshExponent d) k ^ (198201 * 2^d))^220 = r ^ familyExponent k d := by
  simp only [envelope,← pow_mul,familyExponent]
/-- Gaussian families, Paper §5. Polynomial in the explicit inputs,
    family count and inverse error for fixed maximum comparison count and
    degree. The same `run` in `run_spec` writes all rational coordinates. -/
theorem run_cost (hr : ε ≤ 1) :
    (run io fo ko js f a he).cost ≤
      rawSize io ko js f a ε ^ familyExponent (count K) (degree f) := by
  let X := rawSize io ko js f a ε ^ meshExponent (degree f)
  let Y := envelope X (count K)
  obtain ⟨b,ha,hm⟩ := capacity io ko js f a he
  have big : 2 ≤ X := (show 2 ≤ 3 by decide).trans b.big
  have le : X^140 ≤ Y := envelope_large X (count K)
  have up (n : ℕ) (hn : n ≤ 140) : X^n ≤ Y :=
    (Nat.pow_le_pow_right (by omega) hn).trans le
  have xy : X ≤ Y := (Nat.le_self_pow (by decide) _).trans le
  obtain ⟨mesh,half⟩ := Room.mesh fo b he ha hm
  have tables := Room.tables fo b he ha hm
  obtain ⟨solver,out⟩ := Room.solver fo b he hr ha hm
  have exp : 1 ≤ 198201*2^degree f := Nat.mul_pos (by decide) Nat.one_le_two_pow
  rw [split_run]
  simp only [fo.length]
  refine (total (big.trans xy) exp (b.h.trans xy) ((cells_price b.big ha).trans le)
    (mesh.trans (up 130 (by decide))) (tables.trans le) (half.trans (up 64 (by decide))) solver out).trans_eq ?_
  exact power_envelope _ _ _

end
end ThresholdCounting.Normal.Family
