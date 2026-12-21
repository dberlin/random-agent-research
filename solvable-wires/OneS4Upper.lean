-- Copied from the companion project `depth-three-wires/OneS4Upper.lean` (same repository).
import Mathlib
import Local

namespace DepthThree

abbrev S4 := Equiv.Perm (Fin 4)

/-- One bit of the image of the point `0`: whether `g 0` is `1` or `3`. -/
def piBit (g : S4) : Bool := decide ((g 0).val % 2 = 1)

/-! ### A circuit whose wires are indexed by arbitrary finite types -/

section generic

variable {m : ℕ} {Ω : Type} {I BWt MWt : Type} [Fintype I] [Fintype BWt] [Fintype MWt]

noncomputable def GCircuit.ofTypes (nB nM : ℕ)
    (iDst : I → Fin nB ⊕ Fin nM ⊕ Unit) (iFn : I → Ω → ZMod m)
    (bSrc : BWt → Fin nB) (bDst : BWt → Fin nM ⊕ Unit) (bFn : BWt → ZMod m → ZMod m)
    (mSrc : MWt → Fin nM) (mFn : MWt → ZMod m → ZMod m) : GCircuit m Ω where
  nB := nB
  nM := nM
  nIW := Fintype.card I
  nBW := Fintype.card BWt
  nMW := Fintype.card MWt
  iwDst e := iDst ((Fintype.equivFin I).symm e)
  iwFn e := iFn ((Fintype.equivFin I).symm e)
  bwSrc e := bSrc ((Fintype.equivFin BWt).symm e)
  bwDst e := bDst ((Fintype.equivFin BWt).symm e)
  bwFn e := bFn ((Fintype.equivFin BWt).symm e)
  mwSrc e := mSrc ((Fintype.equivFin MWt).symm e)
  mwFn e := mFn ((Fintype.equivFin MWt).symm e)
  offset := 0
  negate := false

variable (nB nM : ℕ)
    (iDst : I → Fin nB ⊕ Fin nM ⊕ Unit) (iFn : I → Ω → ZMod m)
    (bSrc : BWt → Fin nB) (bDst : BWt → Fin nM ⊕ Unit) (bFn : BWt → ZMod m → ZMod m)
    (mSrc : MWt → Fin nM) (mFn : MWt → ZMod m → ZMod m)

theorem GCircuit.botRes_ofTypes (ω : Ω) (j : Fin nB) :
    (GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).botRes ω j =
      ∑ e : I, if iDst e = Sum.inl j then iFn e ω else 0 :=
  (Fintype.equivFin I).symm.sum_comp (fun e => if iDst e = Sum.inl j then iFn e ω else 0)

theorem GCircuit.midRes_ofTypes (ω : Ω) (v : Fin nM) :
    (GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).midRes ω v =
      (∑ e : I, if iDst e = Sum.inr (Sum.inl v) then iFn e ω else 0) +
      ∑ e : BWt, if bDst e = Sum.inl v then
        bFn e ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).botRes ω (bSrc e))
        else 0 :=
  congrArg₂ (· + ·)
    ((Fintype.equivFin I).symm.sum_comp
      (fun e => if iDst e = Sum.inr (Sum.inl v) then iFn e ω else 0))
    ((Fintype.equivFin BWt).symm.sum_comp
      (fun e => if bDst e = Sum.inl v then
        bFn e ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).botRes ω (bSrc e))
        else 0))

theorem GCircuit.topRes_ofTypes (ω : Ω) :
    (GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).topRes ω =
      (∑ e : I, if iDst e = Sum.inr (Sum.inr ()) then iFn e ω else 0) +
      (∑ e : BWt, if bDst e = Sum.inr () then
        bFn e ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).botRes ω (bSrc e))
        else 0) + 0 +
      ∑ e : MWt, mFn e
        ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).midRes ω (mSrc e)) :=
  congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        ((Fintype.equivFin I).symm.sum_comp
          (fun e => if iDst e = Sum.inr (Sum.inr ()) then iFn e ω else 0))
        ((Fintype.equivFin BWt).symm.sum_comp
          (fun e => if bDst e = Sum.inr () then
            bFn e ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).botRes ω (bSrc e))
            else 0)))
      rfl)
    ((Fintype.equivFin MWt).symm.sum_comp
      (fun e => mFn e
        ((GCircuit.ofTypes nB nM iDst iFn bSrc bDst bFn mSrc mFn).midRes ω (mSrc e))))

end generic

/-! ### Parameters of a permutation of `F4`, with values in `ZMod 6` -/

def sg (x : ZMod 6) : ZMod 6 := if x.val % 2 = 0 then 1 else -1

def phi (r : ZMod 6) : ZMod 6 := sg r * (if r.val % 2 = 0 then r else r + 3)

def psi (x : ZMod 6) : ZMod 6 := if x.val % 2 = 1 ∧ (2 * x.val) % 3 ≠ 1 then 3 else 0

def lgN (d : ℕ) : ZMod 6 := if d = 2 then 1 else if d = 3 then 2 else 0

def d1 (g : S4) : ℕ := (g 1).val ^^^ (g 0).val
def d2 (g : S4) : ℕ := (g 2).val ^^^ (g 0).val

def s' (g : S4) : ZMod 6 := if d2 g = d1 g % 3 + 1 then 0 else 1
def c' (g : S4) : ZMod 6 := lgN (d1 g)
def a' (g : S4) : ZMod 6 := lgN (g 0).val

def S (g : S4) : ZMod 6 := 3 * s' g
def Cc (g : S4) : ZMod 6 := 2 * c' g
def A (g : S4) : ZMod 6 := 2 * a' g
def NZ (g : S4) : ZMod 6 := if (g 0).val = 0 then 0 else 3
def D (g : S4) : ZMod 6 := sg (S g) * (2 * (c' g - a' g))
def B (g : S4) : ZMod 6 := if piBit g then 3 else 0

theorem S_one : S 1 = 0 := by decide
theorem Cc_one : Cc 1 = 0 := by decide
theorem B_one : B 1 = 0 := by decide

set_option maxRecDepth 100000 in
theorem S_mul : ∀ h g : S4, S (h * g) = S h + S g := by decide +kernel

set_option maxRecDepth 100000 in
theorem Cc_mul : ∀ h g : S4, Cc (h * g) = Cc h + sg (S h) * Cc g := by decide +kernel

set_option maxRecDepth 100000 in
theorem B_mul : ∀ h g : S4, B (h * g) = B h + psi (Cc h + sg (S h) * A g + NZ g) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phi_key : ∀ x y u v : ZMod 6,
    phi (3 * x + 3 * y + sg (3 * y) * (2 * u) + 2 * v) =
      sg (3 * x) * (2 * u) + sg (3 * x + 3 * y) * (2 * v) := by decide +kernel

theorem phi_two : ∀ a : ZMod 6, phi (2 * a) = 2 * a := by decide
theorem sg_zero : sg 0 = 1 := by decide

/-! ### Scanning a word -/

def pre (u : ℕ → S4) : ℕ → S4
  | 0 => 1
  | k + 1 => pre u k * u k

def R (u : ℕ → S4) : ℕ → ZMod 6
  | 0 => A (u 0)
  | k + 1 => S (pre u (k + 1)) + D (u k) + A (u (k + 1))

def E (u : ℕ → S4) (k : ℕ) : ZMod 6 := Cc (pre u k) + sg (S (pre u k)) * A (u k)

def M (u : ℕ → S4) (k : ℕ) : ZMod 6 := E u k + NZ (u k)

theorem S_pre (u : ℕ → S4) (k : ℕ) : S (pre u k) = ∑ j ∈ Finset.range k, S (u j) := by
  induction k with
  | zero => simp [pre, S_one]
  | succ k ih => rw [pre, S_mul, ih, Finset.sum_range_succ]

theorem phi_step (u : ℕ → S4) (k : ℕ) : phi (R u (k + 1)) = E u (k + 1) - E u k := by
  simp only [R, E, pre, S_mul, Cc_mul, D]
  simp only [S, Cc, A]
  rw [phi_key]
  ring

theorem sum_phi (u : ℕ → S4) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), phi (R u j) = E u k := by
  induction k with
  | zero => simp [R, E, pre, Cc_one, S_one, sg_zero, A, phi_two]
  | succ k ih => rw [Finset.sum_range_succ, ih, phi_step]; ring

theorem sum_psi (u : ℕ → S4) (k : ℕ) : ∑ j ∈ Finset.range k, psi (M u j) = B (pre u k) := by
  induction k with
  | zero => simp [pre, B_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, pre, B_mul]; rfl

def bwireF (i j : ℕ) (g : S4) : ZMod 6 :=
  if j = i then A g else S g + (if j + 1 = i then D g else 0)

theorem bot_sum (u : ℕ → S4) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), bwireF i j (u j) = R u i := by
  cases i with
  | zero => simp [bwireF, R]
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range k, bwireF (k + 1) j (u j) = ∑ j ∈ Finset.range k, S (u j) :=
      Finset.sum_congr rfl (fun j hj => by
        have := Finset.mem_range.1 hj
        have h1 : j ≠ k + 1 := by omega
        have h2 : j ≠ k := by omega
        simp [bwireF, h1, h2])
    rw [h1, ← S_pre]
    simp [bwireF, R, pre, S_mul]
    ring

/-! ### Words -/

def ext {n : ℕ} (w : Fin n → S4) (k : ℕ) : S4 := if h : k < n then w ⟨k, h⟩ else 1

theorem pre_ext {n : ℕ} (w : Fin n → S4) (k : ℕ) (hk : k ≤ n) :
    pre (ext w) k = ((List.ofFn w).take k).prod := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rw [pre, ih (by omega), List.prod_take_succ _ _ (by simpa using hk)]
    congr 1
    simp [ext, show k < n from hk]

theorem pre_ext_full {n : ℕ} (w : Fin n → S4) : pre (ext w) n = (List.ofFn w).prod := by
  rw [pre_ext w n le_rfl, List.take_of_length_le (by simp)]

/-! ### The circuit -/

abbrev WT (n : ℕ) := Σ i : Fin n, Fin (i.val + 1)

theorem sum_sigma_pick {n : ℕ} (i : Fin n) (F : WT n → ZMod 6)
    [∀ p : WT n, Decidable (p.1 = i)] :
    ∑ p : WT n, (if p.1 = i then F p else 0) =
      ∑ j : Fin (i.val + 1), F ⟨i, j⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

noncomputable def piCircuit (n : ℕ) : GCircuit 6 (Fin n → S4) :=
  GCircuit.ofTypes (I := WT n ⊕ Fin n) (BWt := WT n) (MWt := Fin n) n n
    (Sum.elim (fun p => Sum.inl p.1) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun p w => bwireF p.1 p.2 (ext w p.2)) (fun i w => NZ (ext w i)))
    (fun p => ⟨p.2, by have := p.2.2; have := p.1.2; omega⟩)
    (fun p => Sum.inl p.1)
    (fun _ => phi)
    id
    (fun _ => psi)

theorem pi_bot {n : ℕ} (w : Fin n → S4) (i : Fin n) :
    (piCircuit n).botRes w i = R (ext w) i := by
  unfold piCircuit
  rw [GCircuit.botRes_ofTypes, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero,
    Sum.inl.injEq]
  rw [sum_sigma_pick i (fun p => bwireF p.1 p.2 (ext w p.2))]
  rw [← bot_sum, ← Fin.sum_univ_eq_sum_range (fun j => bwireF i j (ext w j))]

theorem pi_mid {n : ℕ} (w : Fin n → S4) (i : Fin n) :
    (piCircuit n).midRes w i = M (ext w) i := by
  have hb := pi_bot w
  unfold piCircuit at hb ⊢
  rw [GCircuit.midRes_ofTypes, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add,
    Sum.inr.injEq, Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hb]
  rw [sum_sigma_pick i (fun p => phi (R (ext w) p.2))]
  rw [Fin.sum_univ_eq_sum_range (fun j => phi (R (ext w) j)), sum_phi, M, add_comm]

theorem pi_top {n : ℕ} (w : Fin n → S4) :
    (piCircuit n).topRes w = B (List.ofFn w).prod := by
  have hm := pi_mid w
  unfold piCircuit at hm ⊢
  rw [GCircuit.topRes_ofTypes, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add,
    add_zero, hm, id, Sum.inr.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun j => psi (M (ext w) j)), sum_psi, pre_ext_full]

theorem pi_out {n : ℕ} (w : Fin n → S4) :
    (piCircuit n).out w = piBit (List.ofFn w).prod := by
  unfold GCircuit.out
  rw [pi_top]
  have hneg : (piCircuit n).negate = false := rfl
  rw [hneg, B]
  cases piBit (List.ofFn w).prod
  · simp
  · simp only [ite_true]
    decide

theorem pi_local (n : ℕ) : (piCircuit n).Local 1 := by
  have key : ∀ e : WT n ⊕ Fin n, ∃ P : Finset (Fin n), P.card ≤ 1 ∧
      ∀ w w' : Fin n → S4, (∀ p ∈ P, w p = w' p) →
        (Sum.elim (fun (p : WT n) (w : Fin n → S4) => bwireF p.1 p.2 (ext w p.2))
          (fun (i : Fin n) (w : Fin n → S4) => NZ (ext w i)) e) w =
        (Sum.elim (fun (p : WT n) (w : Fin n → S4) => bwireF p.1 p.2 (ext w p.2))
          (fun (i : Fin n) (w : Fin n → S4) => NZ (ext w i)) e) w' := by
    rintro (⟨i, j⟩ | i)
    · have hj : j.val < n := by have := j.2; have := i.2; omega
      refine ⟨{⟨j, hj⟩}, by simp, fun w w' h => ?_⟩
      have h' := h ⟨j, hj⟩ (Finset.mem_singleton_self _)
      simp only [Sum.elim_inl, ext, hj, dite_true, h']
    · refine ⟨{i}, by simp, fun w w' h => ?_⟩
      have h' := h i (Finset.mem_singleton_self _)
      simp only [Sum.elim_inr, ext, i.2, dite_true, h']
  intro e
  exact key ((Fintype.equivFin (WT n ⊕ Fin n)).symm e)

theorem gauss (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i + 1) = n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem card_WT (n : ℕ) : 2 * Fintype.card (WT n) = n ^ 2 + n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1), gauss]

theorem pi_wires (n : ℕ) : (piCircuit n).wires = n ^ 2 + 3 * n := by
  have h := card_WT n
  have : (piCircuit n).wires =
      Fintype.card (WT n ⊕ Fin n) + Fintype.card (WT n) + Fintype.card (Fin n) := rfl
  rw [this, Fintype.card_sum, Fintype.card_fin]
  linarith

theorem piBit_upper : ∀ n : ℕ, 1 ≤ n →
    ∃ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 ∧
      (∀ w, Γ.out w = piBit (List.ofFn w).prod) ∧ Γ.wires ≤ n ^ 2 + 3 * n :=
  fun n _ => ⟨piCircuit n, pi_local n, pi_out, (pi_wires n).le⟩

end DepthThree

#print axioms DepthThree.piBit_upper
