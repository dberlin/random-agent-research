module

public import RecoverCostWalk
public import RecoverCount

@[expose] public section

/-!
# Cost of the instrumented fitting search

Bounds for every routine of `cwalkPhase` and `cfitSearch`, with all natural-number operands
at most `2^G` and all rational operands of size at most `G`; `Q = (4G+5)^2` bounds every
single charged operation.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

/-! ### Field operations and walks -/

section Field
variable {q G : ℕ} [NeZero q]

lemma val_le_two_pow (a : ZMod q) (hq : q ≤ 2 ^ G) : a.val ≤ 2 ^ G := (ZMod.val_lt a).le.trans hq

lemma czmul_cost (a b : ZMod q) (hq : q * q ≤ 2 ^ G) : (czmul a b).cost ≤ 2 * (4 * G + 5) ^ 2 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqq : q ≤ 2 ^ G := le_trans (Nat.le_mul_of_pos_left q hq1) hq
  have h1 := opCost_nat_le (val_le_two_pow a hqq) (val_le_two_pow b hqq)
  have h2 : a.val * b.val ≤ 2 ^ G :=
    le_trans (Nat.mul_le_mul (ZMod.val_lt a).le (ZMod.val_lt b).le) hq
  have h3 := opCost_nat_le h2 hqq
  simp only [czmul]
  omega

lemma czadd_cost (a b : ZMod q) (hq : 2 * q ≤ 2 ^ G) : (czadd a b).cost ≤ 2 * (4 * G + 5) ^ 2 := by
  have hqq : q ≤ 2 ^ G := by omega
  have h1 := opCost_nat_le (val_le_two_pow a hqq) (val_le_two_pow b hqq)
  have h2 : a.val + b.val ≤ 2 ^ G := by
    have := ZMod.val_lt a; have := ZMod.val_lt b; omega
  have h3 := opCost_nat_le h2 hqq
  simp only [czadd]
  omega

lemma czpow_cost (x : ZMod q) (hq : q * q ≤ 2 ^ G) : ∀ k, (czpow x k).cost ≤ k * (2 * (4 * G + 5) ^ 2)
  | 0 => by simp [czpow]
  | k + 1 => by
    have := czpow_cost x hq k
    have h2 := czmul_cost (czpow x k).val x hq
    simp only [czpow, bind_cost]
    nlinarith

/-- Explicit bound for one step of the walk. -/
abbrev stepB (ℓ G : ℕ) : ℕ := ℓ * (ℓ * (2 * (4 * G + 5) ^ 2) + 4 * (4 * G + 5) ^ 2 + ℓ + 1)

lemma cstep_cost (ℓ : ℕ) (v : Fin ℓ → ZMod q) (g : ZMod q × ZMod q) (hq : q * q + 2 * q ≤ 2 ^ G) :
    (cstep q ℓ v g).cost ≤ stepB ℓ G := by
  apply cvec_cost
  intro j
  have h1 := czpow_cost g.2 (G := G) (by omega) j
  have h1' : (j : ℕ) * (2 * (4 * G + 5) ^ 2) ≤ ℓ * (2 * (4 * G + 5) ^ 2) :=
    Nat.mul_le_mul_right _ j.isLt.le
  have h2 := czmul_cost g.1 (czpow g.2 j).val (G := G) (by omega)
  have h3 := czadd_cost (v j) (czmul g.1 (czpow g.2 j).val).val (G := G) (by omega)
  simp only [bind_cost, tick_cost]
  omega

end Field

/-! ### Coding -/

lemma cnsum_cost {α : Type} (g : α → Counted ℕ) (l : List α) {c G : ℕ}
    (hc : ∀ a ∈ l, (g a).cost ≤ c) (hs : (l.map fun a => (g a).val).sum ≤ 2 ^ G) :
    (cnsum g l).cost ≤ l.length * (c + (4 * G + 5) ^ 2 + 1) := by
  induction l with
  | nil => simp [cnsum]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have h1 := hc a (by simp)
    have h2 := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)) (by omega)
    have h3 : opCost ((g a).val : ℚ) ((cnsum g as).val : ℚ) ≤ (4 * G + 5) ^ 2 :=
      opCost_nat_le (by omega) (by rw [cnsum_val]; omega)
    simp only [cnsum, bind_cost, tick_cost, cnat_cost, List.length_cons]
    nlinarith

section Coding
variable {q G : ℕ} [NeZero q]

lemma pow_le_of_lt {q j ℓ : ℕ} (hq : 1 ≤ q) (h : j ≤ ℓ) : q ^ j ≤ q ^ ℓ := Nat.pow_le_pow_right hq h

lemma cdecodeV_cost (ℓ n : ℕ) (hn : n < q ^ ℓ) (hG : q ^ ℓ + q ≤ 2 ^ G) :
    (cdecodeV q ℓ n).cost ≤ ℓ * (ℓ * (4 * G + 5) ^ 2 + 2 * (4 * G + 5) ^ 2 + 1) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  apply cvec_cost
  intro j
  have hpj : q ^ (j : ℕ) ≤ 2 ^ G := (pow_le_of_lt hq1 j.isLt.le).trans (by omega)
  have h1 := cpowN_cost q j hpj (by omega)
  have h1' : (j : ℕ) * (4 * G + 5) ^ 2 ≤ ℓ * (4 * G + 5) ^ 2 := Nat.mul_le_mul_right _ j.isLt.le
  have h2 : opCost (n : ℚ) ((cpowN q j).val : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by omega) (by rw [cpowN_val]; exact hpj)
  have h3 : opCost ((n / (cpowN q j).val : ℕ) : ℚ) (q : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le ((Nat.div_le_self _ _).trans (by omega)) (by omega)
  simp only [bind_cost, tick_cost, pure_cost]
  omega

lemma cdecodeW_cost (k r : ℕ) (hr : r < (q * q) ^ k) (hG : (q * q) ^ k + q * q ≤ 2 ^ G) :
    (cdecodeW q (q * q) k r).cost ≤ k * (k * (4 * G + 5) ^ 2 + 4 * (4 * G + 5) ^ 2 + 1) := by
  have hq1 : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (NeZero.ne q))
  apply cvec_cost
  intro j
  have hpj : (q * q) ^ (j : ℕ) ≤ 2 ^ G := (pow_le_of_lt hq1 j.isLt.le).trans (by omega)
  have h1 := cpowN_cost (q * q) j hpj (by omega)
  have h1' : (j : ℕ) * (4 * G + 5) ^ 2 ≤ k * (4 * G + 5) ^ 2 := Nat.mul_le_mul_right _ j.isLt.le
  have h2 : opCost (r : ℚ) ((cpowN (q * q) j).val : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by omega) (by rw [cpowN_val]; exact hpj)
  have h3 : opCost ((r / (cpowN (q * q) j).val : ℕ) : ℚ) ((q * q : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le ((Nat.div_le_self _ _).trans (by omega)) (by omega)
  have h4 : opCost ((r / (cpowN (q * q) j).val % (q * q) : ℕ) : ℚ) (q : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans (by omega)))
      (le_trans (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero (NeZero.ne q))) (by omega))
  simp only [bind_cost, tick_cost, pure_cost]
  omega

/-- Arithmetic, one vertex read and two index-list charges per digit. -/
abbrev encodeB (ℓ G : ℕ) : ℕ := ℓ * (ℓ * (4 * G + 5) ^ 2 + 2 * (4 * G + 5) ^ 2 + ℓ + 2)

lemma cencodeV_cost {ℓ : ℕ} (v : Fin ℓ → ZMod q) (hG : q ^ ℓ + q ≤ 2 ^ G) :
    (cencodeV q v).cost ≤ encodeB ℓ G := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have := cnsum_cost (fun j : Fin ℓ => do
      tick (ℓ + 1)
      let pj ← cpowN q j
      cnat (· * ·) (v j).val pj) (List.finRange ℓ)
    (c := ℓ * (4 * G + 5) ^ 2 + (4 * G + 5) ^ 2 + ℓ + 1)
    (G := G) (fun j _ => by
      have hpj : q ^ (j : ℕ) ≤ 2 ^ G := (pow_le_of_lt hq1 j.isLt.le).trans (by omega)
      have h1 := cpowN_cost q j hpj (by omega)
      have h1' : (j : ℕ) * (4 * G + 5) ^ 2 ≤ ℓ * (4 * G + 5) ^ 2 :=
        Nat.mul_le_mul_right _ j.isLt.le
      have hprod : (v j).val * q ^ (j : ℕ) ≤ 2 ^ G := by
        have : (v j).val * q ^ (j : ℕ) ≤ q ^ ℓ := by
          calc (v j).val * q ^ (j : ℕ) ≤ (q - 1) * q ^ (j : ℕ) :=
                Nat.mul_le_mul_right _ (by have := ZMod.val_lt (v j); omega)
            _ ≤ q ^ ((j : ℕ) + 1) - q ^ (j : ℕ) := by rw [pow_succ, Nat.sub_mul]; simp [mul_comm]
            _ ≤ q ^ ℓ := (Nat.sub_le _ _).trans (pow_le_of_lt hq1 j.isLt)
        omega
      have h2 : opCost ((v j).val : ℚ) ((cpowN q j).val : ℚ) ≤ (4 * G + 5) ^ 2 :=
        opCost_nat_le (val_le_two_pow _ (by omega)) (by rw [cpowN_val]; exact hpj)
      simp only [bind_cost, tick_cost, cnat_cost]
      omega)
    (by
      have h := cencodeV_val q v
      simp only [cencodeV, cnsum_val] at h
      rw [h]
      exact (encodeV_lt q v).le.trans (by omega))
  simp only [List.length_finRange] at this
  rw [cencodeV, encodeB]
  refine this.trans (le_of_eq ?_)
  ring

lemma cidx_cost {m : ℕ} (pl : List (Fin m)) (hpl : 0 < pl.length) {ℓ : ℕ} (v : Fin ℓ → ZMod q)
    (hG : q ^ ℓ + q + pl.length ≤ 2 ^ G) :
    (cidx q pl hpl v).cost ≤ encodeB ℓ G + (4 * G + 5) ^ 2 + pl.length := by
  have h1 := cencodeV_cost (G := G) v (by omega)
  have h2 : opCost ((cencodeV q v).val : ℚ) (pl.length : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by rw [cencodeV_val]; exact (encodeV_lt q v).le.trans (by omega)) (by omega)
  simp only [cidx, bind_cost, tick_cost, cget_cost]
  omega

end Coding

/-! ### One walk, the enumeration and the walk phase -/

variable {m t : ℕ}

/-- Explicit bound for the bookkeeping of one walk (without the solve). -/
abbrev walkB (t ℓ M G : ℕ) : ℕ :=
  ℓ * (ℓ * (4 * G + 5) ^ 2 + 2 * (4 * G + 5) ^ 2 + 1) +
  t * (t * (4 * G + 5) ^ 2 + 4 * (4 * G + 5) ^ 2 + 1) + t * (t + 1 + stepB ℓ G) +
  t * (t + (encodeB ℓ G + (4 * G + 5) ^ 2 + M) + 1)

/-- The natural numbers met in the walk phase are at most this. -/
abbrev natB (q ℓ t M : ℕ) : ℕ := q ^ ℓ + (q * q) ^ t + q * q + 2 * q + M

lemma charge_walk (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ n r : ℕ) [NeZero q] {G C : ℕ} (hn : n < q ^ ℓ)
    (hr : r < (q * q) ^ t) (price : ∀ idx, (cwalkCandidate A f u idx).cost ≤ C)
    (hN : natB q ℓ t pl.length ≤ 2 ^ G) :
    (cwalkOne A f u pl hpl q ℓ (q * q) n r).cost ≤ walkB t ℓ pl.length G + C := by
  have hc : Fintype.card (Fin t) = t := Fintype.card_fin t
  have h1 := cdecodeV_cost (G := G) ℓ n hn (by simp only [natB] at hN; omega)
  have h2 := cdecodeW_cost (G := G) (Fintype.card (Fin t)) r (by rw [hc]; exact hr)
    (by rw [hc]; simp only [natB] at hN; omega)
  have h3 := cdest_cost (cstep q ℓ) (c := stepB ℓ G)
    (fun v g => cstep_cost ℓ v g (by simp only [natB] at hN; omega)) (Fintype.card (Fin t))
    (cdecodeV q ℓ n).val (cdecodeW q (q * q) (Fintype.card (Fin t)) r).val
  have h4 (path : Fin (Fintype.card (Fin t)) → Fin ℓ → ZMod q) :
      (cvec fun k => do
        tick (Fintype.card (Fin t))
        cidx q pl hpl (path k)).cost ≤
        t * (t + (encodeB ℓ G + (4 * G + 5) ^ 2 + pl.length) + 1) := by
    refine (cvec_cost _ (c := t + (encodeB ℓ G + (4 * G + 5) ^ 2 + pl.length)) ?_).trans ?_
    · intro k
      simp only [bind_cost, tick_cost, hc]
      exact Nat.add_le_add_left (cidx_cost pl hpl _ (by simp only [natB] at hN; omega)) _
    · rw [hc]
  have h2' := h2.trans (le_of_eq (show Fintype.card (Fin t) *
      (Fintype.card (Fin t) * (4 * G + 5) ^ 2 + 4 * (4 * G + 5) ^ 2 + 1) =
      t * (t * (4 * G + 5) ^ 2 + 4 * (4 * G + 5) ^ 2 + 1) by rw [hc]))
  have h3' := h3.trans (le_of_eq (show Fintype.card (Fin t) *
      (Fintype.card (Fin t) + 1 + stepB ℓ G) = t * (t + 1 + stepB ℓ G) by rw [hc]))
  simp only [cwalkOne, bind_cost, walkB]
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2') h3') (h4 _)) (price _)

lemma cwalkOne_cost (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ n r : ℕ) [NeZero q] {e G : ℕ} (hn : n < q ^ ℓ)
    (hr : r < (q * q) ^ t) (hM : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e)
    (hG : candG m t e (scalarBits u) ≤ G) (hN : natB q ℓ t pl.length ≤ 2 ^ G) :
    (cwalkOne A f u pl hpl q ℓ (q * q) n r).cost ≤ walkB t ℓ pl.length G + candB m t e G :=
  charge_walk A f u pl hpl q ℓ n r hn hr (fun idx => cwalkCandidate_cost A f u idx hM hf hG) hN

/-- Explicit bound for the enumeration. -/
abbrev enumB (q ℓ t m M e G : ℕ) : ℕ :=
  ℓ * (4 * G + 5) ^ 2 + (4 * G + 5) ^ 2 + t * (4 * G + 5) ^ 2 +
    counterB (q ^ ℓ) G + counterB ((q * q) ^ t) G +
    q ^ ℓ * ((q * q) ^ t * (walkB t ℓ M G + candB m t e G + 1) + 1)

lemma cwalkEnum_cost (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ : ℕ) [NeZero q] {e G : ℕ}
    (hM : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e)
    (hG : candG m t e (scalarBits u) ≤ G) (hN : natB q ℓ t pl.length ≤ 2 ^ G) :
    (cwalkEnum A f u pl hpl q ℓ).cost ≤ enumB q ℓ t m pl.length e G := by
  have hc : Fintype.card (Fin t) = t := Fintype.card_fin t
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h1 := cpowN_cost q ℓ (G := G) (by simp only [natB] at hN; omega)
    (le_trans (Nat.le_mul_of_pos_left q hq1) (by simp only [natB] at hN; omega))
  have h2 : opCost (q : ℚ) (q : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (le_trans (Nat.le_mul_of_pos_left q hq1) (by simp only [natB] at hN; omega))
      (le_trans (Nat.le_mul_of_pos_left q hq1) (by simp only [natB] at hN; omega))
  have h3 := (cpowN_cost (q * q) (Fintype.card (Fin t)) (G := G)
    (by rw [hc]; simp only [natB] at hN; omega) (by simp only [natB] at hN; omega)).trans
    (le_of_eq (show Fintype.card (Fin t) * (4 * G + 5) ^ 2 = t * (4 * G + 5) ^ 2 by rw [hc]))
  have h4 := cfindSome_cost (fun n => cfindSome (fun r => cwalkOne A f u pl hpl q ℓ (q * q) n r)
      (List.range ((q * q) ^ Fintype.card (Fin t)))) (List.range (q ^ ℓ))
    (c := (q * q) ^ t * (walkB t ℓ pl.length G + candB m t e G + 1)) (fun n hn => by
      have := cfindSome_cost (fun r => cwalkOne A f u pl hpl q ℓ (q * q) n r)
        (List.range ((q * q) ^ Fintype.card (Fin t))) (c := walkB t ℓ pl.length G + candB m t e G)
        (fun r hr => cwalkOne_cost A f u pl hpl q ℓ n r (List.mem_range.mp hn)
          (by rw [← hc]; exact List.mem_range.mp hr) hM hf hG hN)
      simpa [hc] using this)
  simp only [List.length_range, hc] at h4
  rw [hc] at h3
  have hstarts := counterCost_le (show q ^ ℓ ≤ 2 ^ G by simp only [natB] at hN; omega)
  have hwords := counterCost_le (show (q * q) ^ t ≤ 2 ^ G by simp only [natB] at hN; omega)
  simp only [cwalkEnum, bind_cost, cnat_cost, cnat_val, cpowN_val, tick_cost, hc, enumB]
  omega

end ThresholdCounting.Recover
