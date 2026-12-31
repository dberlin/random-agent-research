module
public import GaussFamilyClock
public import GaussPointQuery

@[expose] public section
noncomputable section
namespace ThresholdCounting.Normal.Family.Read
open Counted ProductPanel Certified.Records

private lemma power {Y a n : ℕ} (h : a ≤ Y^n) : Pw Y 1 a n 0 := ⟨by simpa using h⟩

private lemma bit_polynomial {Y : ℕ} (big : 2 ≤ Y) : bitB Y ≤ Y^80 := by
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Y 1 Y 1 0 := ⟨by simp⟩
  have : Pw Y 1 (termSize Y) 8 0 := power (by
    unfold termSize
    exact Pw.bound1 Y _ big (by decide))
  have : Pw Y 1 (termB Y) 36 0 := power (by
    unfold termB factorB opB
    exact Pw.bound1 Y _ big (by decide))
  unfold bitB sumB opB
  exact Pw.bound1 Y _ big (by decide)

private lemma polynomial {h m k t Y : ℕ} (big : 2 ≤ Y) (hh : h ≤ Y) (hm : m ≤ Y^10)
    (hk : k ≤ Y) (ht : t ≤ Y) : price h m k t Y ≤ Y^128 := by
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Y 1 h 1 0 := ⟨by simpa using hh⟩
  have : Pw Y 1 m 10 0 := ⟨by simpa using hm⟩
  have : Pw Y 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw Y 1 t 1 0 := ⟨by simpa using ht⟩
  have : Pw Y 1 (bitB Y) 80 0 := ⟨by simpa using bit_polynomial big⟩
  let u := m+(k*(4*k+bitB Y+1)+t*(4*k+8))
  have : Pw Y 1 u 90 0 := power (by
    unfold u
    exact Pw.bound1 Y _ big (by decide))
  change 4*h + EmpiricalAnswer.runB m u ≤ _
  unfold EmpiricalAnswer.runB EmpiricalAnswer.fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound1 Y _ big (by decide)

private lemma midpoint {X A : ℕ} (big : 2 ≤ X) (ha : A ≤ X) : midS A ≤ X^140 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 A 1 0 := ⟨by simpa using ha⟩
  exact Pw.bound1 X _ big (by decide)

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Nonempty F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)

lemma stored_width :
    let X := rawSize io ko js f a ε ^ meshExponent (degree f)
    let xs := (run io fo ko js f a he).val
    ∀ j : Fin xs.length, ∀ l, Fits (xs.get j l) (envelope X (count K)) := by
  obtain ⟨b,ha,_⟩ := capacity io ko js f a he
  intro X xs j l
  have mem : xs.get j ∈ List.ofFn (points f a io ko js he) := by
    rw [← run_val io fo ko js f a he]
    exact List.get_mem xs j
  obtain ⟨u,hu⟩ := List.mem_ofFn.mp mem
  rw [← hu]
  have pos := radius_pos (show 0 < precision f ε from tolerance_pos _ _ _ he)
  have big : 2 ≤ X := (by decide : 2 ≤ 3).trans b.big
  exact (fits_point pos (indices f a io ko js he (commonGrid f he) u l)).mono
    ((midpoint big ha).trans (envelope_large _ _))

/-- A per-event budget, not multiplied into the number of required
families or subsets. The event table itself may have exponentially many
rows in the selected family's comparison count. -/
theorem read_budget (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool) :
    let X := rawSize io ko js f a ε ^ meshExponent (degree f)
    let xs := (run io fo ko js f a he).val
    (ask io fo ko js f a xs i (truth (ko i) po event)).cost ≤ (envelope X (count K))^128 := by
  intro X xs
  let Y := envelope X (count K)
  obtain ⟨b,_,_⟩ := capacity io ko js f a he
  have xbig : 2 ≤ X := (by decide : 2 ≤ 3).trans b.big
  have xy : X ≤ Y := (Nat.le_self_pow (by decide) _).trans (envelope_large _ _)
  have len : xs.length ≤ Y^10 := by
    unfold xs
    rw [run_val,List.length_ofFn]
    exact b.rounds he
  have card : (truth (ko i) po event).length ≤ Y := by
    rw [truth,List.length_map,po.length,Fintype.card_fun,Fintype.card_bool]
    have h : 2 ≤ X^140 := xbig.trans (Nat.le_self_pow (by decide) _)
    exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega)
      ((count_le i).trans (Nat.le_add_right _ 2)))
  exact (ask_cost io fo ko js f a xs i _ (stored_width io fo ko js f a he)
    ((b.family i).trans xy) (fun k j => (degree_le f i k j).trans (b.d.trans xy))).trans
    (polynomial (xbig.trans xy) (fo.length.trans_le (b.h.trans xy)) len
      ((ko i).length.trans_le ((count_le i).trans (b.k.trans xy))) card)

end ThresholdCounting.Normal.Family.Read
