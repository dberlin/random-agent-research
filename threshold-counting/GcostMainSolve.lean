module

public import GcostMainDet
public import ClockList

@[expose] public section

/-!
# A clocked rational solver for the projection equations

The projections of Theorem 7 are computed by elimination, not by minors: the
selected rows are extended one at a time, in increasing order, and the dual
basis of the current prefix is maintained. Adding a row subtracts its
components along the current duals, normalizes, and corrects the earlier
duals. The defining property of a dual basis is preserved by the step, and the
Gram operator is injective on an independent set, so the stored coefficients
are *the* solutions of the Gram system; that identification both proves the
value and, through `GcostMainDet`, bounds the length of every stored number by
a polynomial, which the recursion by itself would not do.
-/

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7

/-! ### Counted combinators -/

section Combinators
variable {P R Q : Type}

/-- Build a function by one charged cell per listed argument. -/
def cfun [DecidableEq P] (base : P → Q) (v : P → Counted Q) : List P → Counted (P → Q)
  | [] => pure base
  | p :: ps => do
      let r ← v p
      let rest ← cfun base v ps
      tick 1
      pure (Function.update rest p r)

theorem cfun_val [DecidableEq P] (base : P → Q) (v : P → Counted Q) (l : List P) (p : P) :
    (cfun base v l).val p = if p ∈ l then (v p).val else base p := by
  induction l with
  | nil => simp [cfun]
  | cons q qs ih =>
      by_cases h : p = q
      · subst h; simp [cfun]
      · simp only [cfun, bind_val, pure_val, Function.update_of_ne h, ih, List.mem_cons, h,
          false_or]

theorem cfun_cost [DecidableEq P] (base : P → Q) (v : P → Counted Q) (l : List P) {c : ℕ}
    (hc : ∀ p, (v p).cost ≤ c) : (cfun base v l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cfun]
  | cons q qs ih =>
      simp only [cfun, bind_cost, tick_cost, pure_cost, List.length_cons]
      have h1 := hc q
      rw [Nat.succ_mul]
      omega

variable [Fintype P] [DecidableEq P]

/-- One stored cell for every argument. -/
noncomputable def ctotal (base : Q) (v : P → Counted Q) : Counted (P → Q) :=
  cfun (fun _ => base) v (univ : Finset P).toList

@[simp] theorem ctotal_val (base : Q) (v : P → Counted Q) :
    (ctotal base v).val = fun p => (v p).val := by
  funext p
  rw [ctotal, cfun_val]
  simp

theorem ctotal_cost (base : Q) (v : P → Counted Q) {c : ℕ} (hc : ∀ p, (v p).cost ≤ c) :
    (ctotal base v).cost ≤ Fintype.card P * (c + 1) := by
  rw [ctotal]
  refine (cfun_cost _ _ _ hc).trans ?_
  rw [Finset.length_toList, card_univ]

variable [Fintype R] [DecidableEq R]

/-- One stored cell for every pair of arguments. -/
noncomputable def ctotal2 (base : Q) (v : P → R → Counted Q) : Counted (P → R → Q) :=
  ctotal (fun _ => base) (fun p => ctotal base (v p))

@[simp] theorem ctotal2_val (base : Q) (v : P → R → Counted Q) :
    (ctotal2 base v).val = fun p r => (v p r).val := by
  funext p r
  simp [ctotal2]

theorem ctotal2_cost (base : Q) (v : P → R → Counted Q) {c : ℕ}
    (hc : ∀ p r, (v p r).cost ≤ c) :
    (ctotal2 base v).cost ≤ Fintype.card P * (Fintype.card R * (c + 1) + 1) :=
  ctotal_cost _ _ fun p => ctotal_cost _ _ fun r => hc p r

end Combinators

section Sums
variable {P : Type}

/-- A counted sum over a finite set. -/
noncomputable def csumFin (f : P → Counted ℚ) (s : Finset P) : Counted ℚ := csum f s.toList

theorem csumFin_val (f : P → Counted ℚ) (s : Finset P) :
    (csumFin f s).val = ∑ p ∈ s, (f p).val := by
  rw [csumFin, csum_val]
  exact Finset.sum_map_toList s _

theorem csumFin_fits (f : P → Counted ℚ) (s : Finset P) {g : ℕ}
    (hs : ∀ p ∈ s, Fits (f p).val g) : Fits (csumFin f s).val ((g + 1) * s.card) := by
  rw [csumFin]
  refine (csum_fits f s.toList fun p hp => hs p (Finset.mem_toList.mp hp)).mono ?_
  rw [Finset.length_toList]

theorem csumFin_cost (f : P → Counted ℚ) (s : Finset P) {c g len : ℕ}
    (hc : ∀ p ∈ s, (f p).cost ≤ c) (hs : ∀ p ∈ s, Fits (f p).val g) (hl : s.card ≤ len) :
    (csumFin f s).cost ≤ sumB len c g := by
  refine csum_cost' f s.toList ?_ (fun p hp => hc p (Finset.mem_toList.mp hp))
    (fun p hp => hs p (Finset.mem_toList.mp hp))
  rw [Finset.length_toList]
  exact hl

variable [Fintype P] [DecidableEq P]

/-- A counted inner product of two vectors. -/
noncomputable def cdot (x y : P → ℚ) : Counted ℚ := csumFin (fun k => cmul (x k) (y k)) univ

omit [DecidableEq P] in
theorem cdot_val (x y : P → ℚ) : (cdot x y).val = x ⬝ᵥ y := by
  rw [cdot, csumFin_val]
  rfl

omit [DecidableEq P] in
theorem cdot_fits {x y : P → ℚ} {g : ℕ} (hx : ∀ k, Fits (x k) g) (hy : ∀ k, Fits (y k) g) :
    Fits (cdot x y).val ((2 * g + 1) * Fintype.card P) := by
  rw [cdot]
  refine (csumFin_fits _ _ (g := 2 * g) fun k _ => ?_).mono ?_
  · simpa [two_mul] using (hx k).mul (hy k)
  · rw [card_univ]

omit [DecidableEq P] in
theorem cdot_cost {x y : P → ℚ} {g : ℕ} (hx : ∀ k, Fits (x k) g) (hy : ∀ k, Fits (y k) g) :
    (cdot x y).cost ≤ sumB (Fintype.card P) ((4 * g + 5) ^ 2) (2 * g) := by
  rw [cdot]
  refine csumFin_cost _ _ (fun k _ => ?_) (fun k _ => ?_) (by rw [card_univ])
  · exact opCost_le' (hx k) (hy k) le_rfl le_rfl
  · simpa [two_mul] using (hx k).mul (hy k)

end Sums

/-! ### One elimination step -/

section Step
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- The state of the solver: the dual vectors of the current prefix and their
coefficients in the supplied rows. -/
abbrev State (ι D : Type) := (ι → D → ℚ) × (ι → ι → ℚ)

/-- The pure form of one elimination step. -/
def pstep (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) : State ι D :=
  let γ : ι → ℚ := fun p => L p ⬝ᵥ L i
  let u : D → ℚ := fun k => L i k - ∑ p ∈ R, γ p * st.1 p k
  let uc : ι → ℚ := fun j => (if j = i then 1 else 0) - ∑ p ∈ R, γ p * st.2 p j
  let n : ℚ := u ⬝ᵥ u
  let η : ι → ℚ := fun p => L i ⬝ᵥ st.1 p
  (fun p k => if p = i then u k / n else if p ∈ R then st.1 p k - η p * (u k / n) else 0,
   fun p j => if p = i then uc j / n else if p ∈ R then st.2 p j - η p * (uc j / n) else 0)

/-! The step in named phases, so that each phase has its own value and cost
lemma. -/

noncomputable def cgam (L : ι → D → ℚ) (i : ι) : Counted (ι → ℚ) :=
  ctotal 0 (fun p => cdot (L p) (L i))

noncomputable def cu (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) (γ : ι → ℚ) :
    Counted (D → ℚ) :=
  ctotal 0 (fun k => do
    let s ← csumFin (fun p => cmul (γ p) (st.1 p k)) R
    csub (L i k) s)

noncomputable def cuc (_L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) (γ : ι → ℚ) :
    Counted (ι → ℚ) :=
  ctotal 0 (fun j => do
    let s ← csumFin (fun p => cmul (γ p) (st.2 p j)) R
    csub (if j = i then 1 else 0) s)

noncomputable def cscale {P : Type} [Fintype P] [DecidableEq P] (x : P → ℚ) (n : ℚ) :
    Counted (P → ℚ) := ctotal 0 (fun k => cdiv (x k) n)

noncomputable def ceta (L : ι → D → ℚ) (st : State ι D) (i : ι) : Counted (ι → ℚ) :=
  ctotal 0 (fun p => cdot (L i) (st.1 p))

noncomputable def cupd1 (R : Finset ι) (st : State ι D) (i : ι) (η : ι → ℚ) (ng : D → ℚ) :
    Counted (ι → D → ℚ) :=
  ctotal2 0 (fun p k =>
    if p = i then pure (ng k)
    else if p ∈ R then (do let t ← cmul (η p) (ng k); csub (st.1 p k) t)
    else pure 0)

noncomputable def cupd2 (R : Finset ι) (st : State ι D) (i : ι) (η : ι → ℚ) (nc : ι → ℚ) :
    Counted (ι → ι → ℚ) :=
  ctotal2 0 (fun p j =>
    if p = i then pure (nc j)
    else if p ∈ R then (do let t ← cmul (η p) (nc j); csub (st.2 p j) t)
    else pure 0)

omit [DecidableEq D] in
theorem cgam_val (L : ι → D → ℚ) (i : ι) : (cgam L i).val = fun p => L p ⬝ᵥ L i := by
  simp [cgam, cdot_val]

omit [Fintype ι] [DecidableEq ι] in
theorem cu_val (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) (γ : ι → ℚ) :
    (cu L R st i γ).val = fun k => L i k - ∑ p ∈ R, γ p * st.1 p k := by
  simp [cu, csumFin_val]

omit [Fintype D] [DecidableEq D] in
theorem cuc_val (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) (γ : ι → ℚ) :
    (cuc L R st i γ).val = fun j => (if j = i then 1 else 0) - ∑ p ∈ R, γ p * st.2 p j := by
  simp [cuc, csumFin_val]

theorem cscale_val {P : Type} [Fintype P] [DecidableEq P] (x : P → ℚ) (n : ℚ) :
    (cscale x n).val = fun k => x k / n := by
  simp [cscale]

omit [DecidableEq D] in
theorem ceta_val (L : ι → D → ℚ) (st : State ι D) (i : ι) :
    (ceta L st i).val = fun p => L i ⬝ᵥ st.1 p := by
  simp [ceta, cdot_val]

theorem cupd1_val (R : Finset ι) (st : State ι D) (i : ι) (η : ι → ℚ) (ng : D → ℚ) :
    (cupd1 R st i η ng).val =
      fun p k => if p = i then ng k else if p ∈ R then st.1 p k - η p * ng k else 0 := by
  funext p k
  rw [cupd1, ctotal2_val]
  by_cases h1 : p = i
  · simp [h1]
  · by_cases h2 : p ∈ R <;> simp [h1, h2]

omit [Fintype D] [DecidableEq D] in
theorem cupd2_val (R : Finset ι) (st : State ι D) (i : ι) (η : ι → ℚ) (nc : ι → ℚ) :
    (cupd2 R st i η nc).val =
      fun p j => if p = i then nc j else if p ∈ R then st.2 p j - η p * nc j else 0 := by
  funext p j
  rw [cupd2, ctotal2_val]
  by_cases h1 : p = i
  · simp [h1]
  · by_cases h2 : p ∈ R <;> simp [h1, h2]

/-- The clocked elimination step. -/
noncomputable def gstep (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) :
    Counted (State ι D) := do
  -- Two-level solver tables, intermediate vectors, row membership and final reads.
  tick (32 * (Fintype.card ι + Fintype.card D + 1)^3)
  let γ ← cgam L i
  let u ← cu L R st i γ
  let uc ← cuc L R st i γ
  let n ← cdot u u
  let ng ← cscale u n
  let nc ← cscale uc n
  let η ← ceta L st i
  let gv ← cupd1 R st i η ng
  let gc ← cupd2 R st i η nc
  pure (gv, gc)

theorem gstep_val (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (i : ι) :
    (gstep L R st i).val = pstep L R st i := by
  simp only [gstep, pstep, bind_val, pure_val, cgam_val, cu_val, cuc_val, cdot_val,
    cscale_val, ceta_val, cupd1_val, cupd2_val]

/-- The clocked solver: extend the independent set one row at a time. -/
noncomputable def gsolve (L : ι → D → ℚ) : List ι → Counted (State ι D)
  | [] => pure (fun _ _ => 0, fun _ _ => 0)
  | i :: rest => do
      let st ← gsolve L rest
      gstep L rest.toFinset st i

/-- The invariant: the stored vectors are the dual basis of the current
prefix, written in the supplied rows of that prefix. -/
structure DualInv (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) : Prop where
  dual : ∀ p ∈ R, ∀ q ∈ R, L q ⬝ᵥ st.1 p = if p = q then 1 else 0
  rep : ∀ p ∈ R, ∀ k, st.1 p k = ∑ j, st.2 p j * L j k
  supp : ∀ p ∈ R, ∀ j, j ∉ R → st.2 p j = 0
  out1 : ∀ p, p ∉ R → st.1 p = 0
  out2 : ∀ p, p ∉ R → st.2 p = 0

end Step

/-! ### The step preserves the dual-basis invariant -/

section Invariant
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {L : ι → D → ℚ} {R : Finset ι} {st : State ι D} {i : ι}

omit [DecidableEq D] in
/-- One elimination step, stated for any data satisfying the defining
equations: the new state is the dual basis of the extended prefix. -/
theorem step_inv (h : DualInv L R st) (hi : i ∉ R)
    (ind : LinearIndependent ℚ (fun j : ↥(insert i R) => L j.val))
    (γ : ι → ℚ) (hγ : ∀ p, γ p = L p ⬝ᵥ L i)
    (u : D → ℚ) (hu : ∀ k, u k = L i k - ∑ p ∈ R, γ p * st.1 p k)
    (uc : ι → ℚ) (huc : ∀ j, uc j = (if j = i then 1 else 0) - ∑ p ∈ R, γ p * st.2 p j)
    (n : ℚ) (hn : n = u ⬝ᵥ u)
    (η : ι → ℚ) (hη : ∀ p, η p = L i ⬝ᵥ st.1 p)
    (nst : State ι D)
    (h1 : ∀ p k, nst.1 p k =
      if p = i then u k / n else if p ∈ R then st.1 p k - η p * (u k / n) else 0)
    (h2 : ∀ p j, nst.2 p j =
      if p = i then uc j / n else if p ∈ R then st.2 p j - η p * (uc j / n) else 0) :
    DualInv L (insert i R) nst := by
  -- the new direction is orthogonal to every earlier row
  have ha : ∀ q ∈ R, L q ⬝ᵥ u = 0 := by
    intro q hq
    have e1 : L q ⬝ᵥ u = (L q ⬝ᵥ L i) - ∑ p ∈ R, γ p * (L q ⬝ᵥ st.1 p) := by
      simp only [dotProduct, hu, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ p ∈ R, γ p * (L q ⬝ᵥ st.1 p) = γ q := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [h.dual p hp q hq])]
      simp [Finset.sum_ite_eq', hq]
    rw [e1, e2, hγ q]
    ring
  -- the new direction is spanned by the extended prefix
  have hb : ∀ k, u k = ∑ j, uc j * L j k := by
    intro k
    have e0 : ∑ j, uc j * L j k =
        (∑ j, (if j = i then (1:ℚ) else 0) * L j k) -
          ∑ j, (∑ p ∈ R, γ p * st.2 p j) * L j k := by
      simp only [huc, sub_mul, Finset.sum_sub_distrib]
    have e1 : ∑ j, (if j = i then (1:ℚ) else 0) * L j k = L i k := by simp
    have e2 : ∑ j, (∑ p ∈ R, γ p * st.2 p j) * L j k = ∑ p ∈ R, γ p * st.1 p k := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h.rep p hp k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e0, e1, e2, hu k]
  -- the earlier duals are orthogonal to the new direction
  have hc : ∀ p ∈ R, st.1 p ⬝ᵥ u = 0 := by
    intro p hp
    have e1 : st.1 p ⬝ᵥ u = ∑ j, st.2 p j * (L j ⬝ᵥ u) := by
      simp only [dotProduct]
      rw [Finset.sum_congr rfl (fun k _ => by rw [h.rep p hp k])]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ R
    · rw [ha j hj, mul_zero]
    · rw [h.supp p hp j hj, zero_mul]
  have he : n = L i ⬝ᵥ u := by
    have key : ∀ k, L i k - u k = ∑ p ∈ R, γ p * st.1 p k := fun k => by rw [hu k]; ring
    have key2 : ∀ k, L i k * u k - u k * u k = (∑ p ∈ R, γ p * st.1 p k) * u k := by
      intro k; rw [← key k]; ring
    have e1 : (L i ⬝ᵥ u) - (u ⬝ᵥ u) = ∑ p ∈ R, γ p * (st.1 p ⬝ᵥ u) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl (fun k _ => key2 k)]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ p ∈ R, γ p * (st.1 p ⬝ᵥ u) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hc p hp, mul_zero]
    rw [hn]
    linarith [e1, e2]
  have huci : uc i = 1 := by
    rw [huc i]
    have e : ∑ p ∈ R, γ p * st.2 p i = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [h.supp p hp i hi, mul_zero]
    simp [e]
  have hsupp_uc : ∀ j, j ∉ insert i R → uc j = 0 := by
    intro j hj
    have hji : j ≠ i := fun e => hj (by simp [e])
    have hjR : j ∉ R := fun e => hj (by simp [e])
    rw [huc j]
    have e : ∑ p ∈ R, γ p * st.2 p j = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [h.supp p hp j hjR, mul_zero]
    simp [hji, e]
  have hnz : n ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by rw [hn] at h0; exact dotProduct_self_eq_zero.mp h0
    have hzero : ∑ j : ↥(insert i R), uc j.val • L j.val = (0 : D → ℚ) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (insert i R) (fun j => uc j * L j k)]
      rw [Finset.sum_subset (Finset.subset_univ (insert i R))
        (fun j _ hj => by rw [hsupp_uc j hj, zero_mul])]
      rw [← hb k, hu0]
      rfl
    have := Fintype.linearIndependent_iff.mp ind (fun j => uc j.val) hzero
      ⟨i, Finset.mem_insert_self i R⟩
    rw [huci] at this
    exact one_ne_zero this
  -- linearity helpers
  have hscal : ∀ q : ι, (∑ k, L q k * (u k / n)) = (L q ⬝ᵥ u) / n := by
    intro q
    simp only [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcomb : ∀ (q : ι) (a : D → ℚ) (c : ℚ),
      (∑ k, L q k * (a k - c * (u k / n))) = (L q ⬝ᵥ a) - c * ((L q ⬝ᵥ u) / n) := by
    intro q a c
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro p hp q hq
    have hdot : L q ⬝ᵥ nst.1 p = ∑ k, L q k * nst.1 p k := rfl
    rw [hdot, Finset.sum_congr rfl (fun k _ => by rw [h1 p k])]
    by_cases hpi : p = i
    · subst hpi
      simp only [↓reduceIte]
      rw [hscal q]
      rcases Finset.mem_insert.mp hq with hqi | hqR
      · subst hqi
        rw [← he, div_self hnz]
        simp
      · rw [ha q hqR]
        have : p ≠ q := fun e => hi (e ▸ hqR)
        simp [this]
    · have hpR : p ∈ R := (Finset.mem_insert.mp hp).resolve_left hpi
      simp only [hpi, ↓reduceIte, hpR]
      rw [hcomb q (st.1 p) (η p)]
      rcases Finset.mem_insert.mp hq with hqi | hqR
      · subst hqi
        rw [← he, div_self hnz, ← hη p]
        simp [hpi]
      · rw [ha q hqR, h.dual p hpR q hqR]
        simp
  · intro p hp k
    rw [h1 p k]
    by_cases hpi : p = i
    · subst hpi
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl (fun j _ => by rw [h2 p j]), hb k]
      simp only [↓reduceIte, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have hpR : p ∈ R := (Finset.mem_insert.mp hp).resolve_left hpi
      simp only [hpi, ↓reduceIte, hpR]
      rw [Finset.sum_congr rfl (fun j _ => by rw [h2 p j]), h.rep p hpR k]
      simp only [hpi, ↓reduceIte, hpR]
      have e : ∑ j, (st.2 p j - η p * (uc j / n)) * L j k =
          (∑ j, st.2 p j * L j k) - η p * ((∑ j, uc j * L j k) / n) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, ← hb k]
  · intro p hp j hj
    rw [h2 p j]
    by_cases hpi : p = i
    · simp only [hpi, ↓reduceIte]
      rw [hsupp_uc j hj, zero_div]
    · have hpR : p ∈ R := (Finset.mem_insert.mp hp).resolve_left hpi
      have hjR : j ∉ R := fun e => hj (Finset.mem_insert_of_mem e)
      simp only [hpi, ↓reduceIte, hpR]
      rw [h.supp p hpR j hjR, hsupp_uc j hj]
      ring
  · intro p hp
    funext k
    have hpi : p ≠ i := fun e => hp (by simp [e])
    have hpR : p ∉ R := fun e => hp (Finset.mem_insert_of_mem e)
    simp [h1 p k, hpi, hpR]
  · intro p hp
    funext j
    have hpi : p ≠ i := fun e => hp (by simp [e])
    have hpR : p ∉ R := fun e => hp (Finset.mem_insert_of_mem e)
    simp [h2 p j, hpi, hpR]

/-- The clocked step preserves the invariant. -/
theorem gstep_inv (h : DualInv L R st) (hi : i ∉ R)
    (ind : LinearIndependent ℚ (fun j : ↥(insert i R) => L j.val)) :
    DualInv L (insert i R) (gstep L R st i).val := by
  rw [gstep_val]
  exact step_inv h hi ind _ (fun _ => rfl) _ (fun _ => rfl) _ (fun _ => rfl) _ rfl _
    (fun _ => rfl) _ (fun _ _ => rfl) (fun _ _ => rfl)

end Invariant

/-! ### The solver and its value -/

section Solver
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {L : ι → D → ℚ}

theorem gsolve_inv : ∀ (l : List ι), l.Nodup →
    LinearIndependent ℚ (fun j : ↥l.toFinset => L j.val) →
    DualInv L l.toFinset (gsolve L l).val
  | [], _, _ => by
      constructor
      · intro p hp; simp at hp
      · intro p hp; simp at hp
      · intro p hp; simp at hp
      · intro p _; rfl
      · intro p _; rfl
  | i :: rest, hnd, ind => by
      have hcons : (i :: rest).toFinset = insert i rest.toFinset := List.toFinset_cons
      have hnr := List.nodup_cons.mp hnd
      have hi : i ∉ rest.toFinset := by
        rw [List.mem_toFinset]; exact hnr.1
      have ind' : LinearIndependent ℚ (fun j : ↥(insert i rest.toFinset) => L j.val) :=
        hcons ▸ ind
      have hsub : rest.toFinset ⊆ insert i rest.toFinset := Finset.subset_insert i _
      have indrest : LinearIndependent ℚ (fun j : ↥rest.toFinset => L j.val) :=
        ind'.comp (fun j : ↥rest.toFinset => (⟨j.val, hsub j.property⟩ :
            ↥(insert i rest.toFinset)))
          (fun a b hab => Subtype.ext
            (congrArg (fun x : ↥(insert i rest.toFinset) => x.val) hab))
      rw [hcons]
      exact gstep_inv (gsolve_inv rest hnr.2 indrest) hi ind'

variable {R : Finset ι} {st : State ι D}

omit [DecidableEq D] in
theorem dual_gram (h : DualInv L R st) (p q : ↥R) :
    ∑ j : R, st.2 p.val j.val * (L q.val ⬝ᵥ L j.val) = if p.val = q.val then 1 else 0 := by
  have e0 : L q.val ⬝ᵥ st.1 p.val = ∑ j, st.2 p.val j * (L q.val ⬝ᵥ L j) := by
    simp only [dotProduct]
    rw [Finset.sum_congr rfl (fun k _ => by rw [h.rep p.val p.property k])]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have e1 : ∑ j, st.2 p.val j * (L q.val ⬝ᵥ L j) = ∑ j ∈ R, st.2 p.val j * (L q.val ⬝ᵥ L j) :=
    (Finset.sum_subset (Finset.subset_univ R)
      (fun j _ hj => by rw [h.supp p.val p.property j hj, zero_mul])).symm
  rw [Finset.sum_coe_sort R (fun j => st.2 p.val j * (L q.val ⬝ᵥ L j)), ← e1, ← e0]
  exact h.dual p.val p.property q.val q.property

omit [DecidableEq D] in
/-- The stored coefficients are the solutions of the Gram system. -/
theorem dual_solve (h : DualInv L R st) (ind : LinearIndependent ℚ (fun i : R => L i))
    (v : ↥R → ℚ) (j : ↥R) :
    solve L R v j = ∑ p : R, v p * st.2 p.val j.val := by
  set a : ↥R → ℚ := fun j => ∑ p : R, v p * st.2 p.val j.val with ha
  have key : Guard7.gram L R a = v := by
    funext q
    rw [Guard7.gram_apply]
    have e : ∀ j : ↥R, a j * (L q.val ⬝ᵥ L j.val) =
        ∑ p : R, v p * (st.2 p.val j.val * (L q.val ⬝ᵥ L j.val)) := by
      intro j
      rw [ha, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_comm]
    have e2 : ∀ p : ↥R, ∑ j : R, v p * (st.2 p.val j.val * (L q.val ⬝ᵥ L j.val)) =
        v p * (if p.val = q.val then 1 else 0) := by
      intro p
      rw [← Finset.mul_sum, dual_gram h p q]
    rw [Finset.sum_congr rfl (fun p _ => e2 p)]
    have e3 : ∀ p : ↥R, v p * (if p.val = q.val then 1 else 0) =
        if p = q then v p else 0 := by
      intro p
      by_cases hpq : p = q
      · simp [hpq]
      · have : ¬ (p.val = q.val) := fun e => hpq (Subtype.ext e)
        simp [this, hpq]
    rw [Finset.sum_congr rfl (fun p _ => e3 p), Finset.sum_ite_eq' Finset.univ q v]
    simp
  have key2 : Guard7.gram L R (solve L R v) = v := by
    funext q
    rw [Guard7.gram_apply]
    exact solve_spec ind v q
  exact (congrFun (Guard7.gram_injective ind (key.trans key2.symm)) j).symm

omit [DecidableEq D] in
theorem dual_coeff (h : DualInv L R st) (ind : LinearIndependent ℚ (fun i : R => L i))
    (p j : ↥R) : st.2 p.val j.val = solve L R (Pi.single p 1) j := by
  rw [dual_solve h ind (Pi.single p 1) j]
  rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) =>
    show (Pi.single p (1:ℚ) : ↥R → ℚ) q * st.2 q.val j.val
      = if q = p then st.2 q.val j.val else 0 by
      by_cases hq : q = p
      · simp [hq]
      · simp [hq])]
  rw [Finset.sum_ite_eq' Finset.univ p (fun q => st.2 q.val j.val)]
  simp

/-- The clocked solver returns the solution of the Gram system on any right
hand side: the solution is the one of `Guard7Solve.solve`. -/
theorem gsolve_val (I : Finset ι) (ind : LinearIndependent ℚ (fun i : I => L i))
    (v : ↥I → ℚ) (j : ↥I) :
    solve L I v j = ∑ p : I, v p * (gsolve L I.toList).val.2 p.val j.val := by
  have h := gsolve_inv I.toList (Finset.nodup_toList I) (by rw [Finset.toList_toFinset]; exact ind)
  rw [Finset.toList_toFinset] at h
  exact dual_solve h ind v j

theorem gsolve_single (I : Finset ι) (ind : LinearIndependent ℚ (fun i : I => L i))
    (p j : ↥I) : (gsolve L I.toList).val.2 p.val j.val = solve L I (Pi.single p 1) j := by
  have h := gsolve_inv I.toList (Finset.nodup_toList I) (by rw [Finset.toList_toFinset]; exact ind)
  rw [Finset.toList_toFinset] at h
  exact dual_coeff h ind p j

end Solver

/-! ### Sizes of the stored numbers -/

section Sizes
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {L : ι → D → ℚ} {R : Finset ι} {st : State ι D} {b : ℕ}

/-- The length of a stored dual vector entry. -/
def gvBits (b m dc : ℕ) : ℕ := (solveBits b m dc + b + 1) * m

omit [DecidableEq D] in
/-- The solver stores nothing long: the coefficients are inverse Gram entries
and the dual vectors are short combinations of the supplied rows. -/
theorem dual_fits (h : DualInv L R st) (ind : LinearIndependent ℚ (fun i : R => L i))
    (hL : ∀ i k, Fits (L i k) b) :
    (∀ p j, Fits (st.2 p j) (solveBits b (Fintype.card ι) (Fintype.card D))) ∧
    (∀ p k, Fits (st.1 p k) (gvBits b (Fintype.card ι) (Fintype.card D))) := by
  have hc : ∀ p j, Fits (st.2 p j) (solveBits b (Fintype.card ι) (Fintype.card D)) := by
    intro p j
    by_cases hp : p ∈ R
    · by_cases hj : j ∈ R
      · rw [dual_coeff h ind ⟨p, hp⟩ ⟨j, hj⟩]
        exact solve_single_fits hL ind _ _
      · rw [h.supp p hp j hj]; exact Fits.zero
    · rw [congrFun (h.out2 p hp) j]; exact Fits.zero
  refine ⟨hc, fun p k => ?_⟩
  by_cases hp : p ∈ R
  · rw [h.rep p hp k, gvBits]
    refine (Fits.sum Finset.univ _ (fun j => (hc p j).mul (hL j k))).mono ?_
    rw [card_univ]
  · rw [congrFun (h.out1 p hp) k]; exact Fits.zero

theorem gsolve_fits (l : List ι) (hnd : l.Nodup)
    (ind : LinearIndependent ℚ (fun j : ↥l.toFinset => L j.val)) (hL : ∀ i k, Fits (L i k) b) :
    (∀ p j, Fits ((gsolve L l).val.2 p j) (solveBits b (Fintype.card ι) (Fintype.card D))) ∧
    (∀ p k, Fits ((gsolve L l).val.1 p k) (gvBits b (Fintype.card ι) (Fintype.card D))) :=
  dual_fits (gsolve_inv l hnd ind) ind hL

end Sizes

/-! ### The cost of the solver -/

section Cost
open ThresholdCounting.Gcost

theorem bind_step {α β : Type} {U k : ℕ} (x : Counted α) (f : α → Counted β)
    (h1 : x.cost ≤ U) (h2 : (f x.val).cost ≤ k * U) : (x >>= f).cost ≤ (k + 1) * U := by
  simp only [Counted.bind_cost]
  rw [Nat.succ_mul]
  omega

/-- The uniform charge for one operation of the solver. -/
def chg (G W : ℕ) : ℕ := (4 * ((G + 1) * (W + 1)) + 5) ^ 2

theorem op_le_chg {x y : ℚ} {G W : ℕ} (hx : Fits x G) (hy : Fits y G) :
    opCost x y ≤ chg G W := by
  have h : G + 1 ≤ (G + 1) * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  refine (opCost_le' hx hy le_rfl le_rfl).trans ?_
  unfold chg
  exact Nat.pow_le_pow_left (by omega) 2

theorem sumB_le_chg {len c s G W : ℕ} (hs : s ≤ G) (hlen : len ≤ W) :
    sumB len c s ≤ len * (c + chg G W) := by
  have h1 : (s + 1) * (len + 1) ≤ (G + 1) * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * (s + 1) + 2 * ((s + 1) * len + 1) + 1 = 2 * ((s + 1) * (len + 1)) + 3 := by
    ring
  have h3 : 1 ≤ (G + 1) * (W + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero G) (Nat.succ_ne_zero W))
  unfold sumB chg
  gcongr <;> omega

variable {P : Type} [Fintype P]

omit [Fintype P] in
theorem dot_fits [Fintype P] {x y : P → ℚ} {g : ℕ} (hx : ∀ k, Fits (x k) g)
    (hy : ∀ k, Fits (y k) g) : Fits (x ⬝ᵥ y) ((2 * g + 1) * Fintype.card P) := by
  rw [← cdot_val]
  exact cdot_fits hx hy

theorem cdot_cost_chg {x y : P → ℚ} {g G W : ℕ} (hx : ∀ k, Fits (x k) g)
    (hy : ∀ k, Fits (y k) g) (hg : 2 * g ≤ G) (hw : Fintype.card P ≤ W) :
    (cdot x y).cost ≤ Fintype.card P * (chg G W + chg G W) := by
  refine (cdot_cost hx hy).trans ((sumB_le_chg hg hw).trans ?_)
  have h2 : G + 1 ≤ (G + 1) * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  have h : (4 * g + 5) ^ 2 ≤ chg G W := by
    unfold chg
    exact Nat.pow_le_pow_left (by omega) 2
  gcongr

end Cost

section StepCost
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {L : ι → D → ℚ} {R : Finset ι} {st : State ι D} {b : ℕ} {i : ι}

def gamB (b dc : ℕ) : ℕ := (2 * b + 1) * dc
def uBits (b m dc : ℕ) : ℕ := b + (gamB b dc + gvBits b m dc + 1) * m + 1
def ucBits (b m dc : ℕ) : ℕ := (gamB b dc + solveBits b m dc + 1) * m + 1
def nBits (b m dc : ℕ) : ℕ := (2 * uBits b m dc + 1) * dc
def etaBits (b m dc : ℕ) : ℕ := (2 * (b + gvBits b m dc) + 1) * dc

/-- One length bound covering every number the step touches. -/
def allBits (b m dc : ℕ) : ℕ :=
  2 * (solveBits b m dc + gvBits b m dc + gamB b dc + uBits b m dc + ucBits b m dc
    + nBits b m dc + etaBits b m dc + b + 1)

/-- The charge of one phase of the step. -/
def stepUnit (b m dc : ℕ) : ℕ :=
  (m + dc + 1) * ((m + dc + 1) * (2 * chg (allBits b m dc) (m + dc) + 2)
    + 2 * chg (allBits b m dc) (m + dc) + 2)

def stepBits (b m dc : ℕ) : ℕ := 32 * (m + dc + 1)^3 + 9 * stepUnit b m dc

/-! Cost of each phase. -/

theorem bind_add_le {α β : Type} (x : Counted α) (f : α → Counted β) {c1 c2 : ℕ}
    (h1 : x.cost ≤ c1) (h2 : (f x.val).cost ≤ c2) : (x >>= f).cost ≤ c1 + c2 := by
  simp only [Counted.bind_cost]; omega

omit [DecidableEq D] in
theorem cgam_cost {L : ι → D → ℚ} {i : ι} {b G W : ℕ} (hL : ∀ p k, Fits (L p k) b)
    (hb : 2 * b ≤ G) (hw : Fintype.card D ≤ W) :
    (cgam L i).cost ≤ Fintype.card ι * (Fintype.card D * (chg G W + chg G W) + 1) :=
  ctotal_cost _ _ fun p => cdot_cost_chg (hL p) (hL i) hb hw

omit [DecidableEq ι] in
theorem cu_cost {L : ι → D → ℚ} {R : Finset ι} {st : State ι D} {i : ι} {γ : ι → ℚ}
    {g1 g2 G W : ℕ} (hγ : ∀ p, Fits (γ p) g1) (hst : ∀ p k, Fits (st.1 p k) g2)
    (hL : ∀ p k, Fits (L p k) G) (hg : g1 + g2 ≤ G)
    (hsum : (g1 + g2 + 1) * Fintype.card ι ≤ G) (hRm : R.card ≤ Fintype.card ι)
    (hw : Fintype.card ι ≤ W) :
    (cu L R st i γ).cost ≤
      Fintype.card D * (Fintype.card ι * (chg G W + chg G W) + chg G W + 1) := by
  refine ctotal_cost _ _ fun k => ?_
  refine le_trans (bind_add_le _ _ ?_ ?_) le_rfl
  · exact (csumFin_cost _ _ (fun p _ => op_le_chg ((hγ p).mono (by omega))
      ((hst p k).mono (by omega))) (fun p _ => (hγ p).mul (hst p k)) hRm).trans
      (sumB_le_chg hg hw)
  · refine op_le_chg (hL i k) ?_
    rw [csumFin_val]
    exact (Fits.sum R _ fun p => (hγ p).mul (hst p k)).mono
      (le_trans (Nat.mul_le_mul_left _ hRm) hsum)

omit [Fintype D] [DecidableEq D] in
theorem cuc_cost {L : ι → D → ℚ} {R : Finset ι} {st : State ι D} {i : ι} {γ : ι → ℚ}
    {g1 g2 G W : ℕ} (hγ : ∀ p, Fits (γ p) g1) (hst : ∀ p j, Fits (st.2 p j) g2)
    (hg : g1 + g2 ≤ G) (hsum : (g1 + g2 + 1) * Fintype.card ι ≤ G)
    (hRm : R.card ≤ Fintype.card ι) (hw : Fintype.card ι ≤ W) :
    (cuc L R st i γ).cost ≤
      Fintype.card ι * (Fintype.card ι * (chg G W + chg G W) + chg G W + 1) := by
  refine ctotal_cost _ _ fun j => ?_
  have h0 : Fits (if j = i then (1:ℚ) else 0) G := by
    by_cases hj : j = i
    · simpa [hj] using (Fits.one : Fits (1:ℚ) 0).mono (Nat.zero_le G)
    · simpa [hj] using (Fits.zero : Fits (0:ℚ) G)
  refine le_trans (bind_add_le _ _ ?_ ?_) le_rfl
  · exact (csumFin_cost _ _ (fun p _ => op_le_chg ((hγ p).mono (by omega))
      ((hst p j).mono (by omega))) (fun p _ => (hγ p).mul (hst p j)) hRm).trans
      (sumB_le_chg hg hw)
  · refine op_le_chg h0 ?_
    rw [csumFin_val]
    exact (Fits.sum R _ fun p => (hγ p).mul (hst p j)).mono
      (le_trans (Nat.mul_le_mul_left _ hRm) hsum)

theorem cscale_cost {P : Type} [Fintype P] [DecidableEq P] {x : P → ℚ} {n : ℚ} {G W : ℕ}
    (hx : ∀ k, Fits (x k) G) (hn : Fits n G) :
    (cscale x n).cost ≤ Fintype.card P * (chg G W + 1) :=
  ctotal_cost _ _ fun k => op_le_chg (hx k) hn

omit [DecidableEq D] in
theorem ceta_cost {L : ι → D → ℚ} {st : State ι D} {i : ι} {g G W : ℕ}
    (hL : ∀ p k, Fits (L p k) g) (hst : ∀ p k, Fits (st.1 p k) g) (hg : 2 * g ≤ G)
    (hw : Fintype.card D ≤ W) :
    (ceta L st i).cost ≤ Fintype.card ι * (Fintype.card D * (chg G W + chg G W) + 1) :=
  ctotal_cost _ _ fun p => cdot_cost_chg (hL i) (hst p) hg hw

theorem cupd1_cost {R : Finset ι} {st : State ι D} {i : ι} {η : ι → ℚ} {ng : D → ℚ} {G W : ℕ}
    (hη : ∀ p, Fits (η p) G) (hng : ∀ k, Fits (ng k) G) (hst : ∀ p k, Fits (st.1 p k) G)
    (hprod : ∀ p k, Fits (η p * ng k) G) :
    (cupd1 R st i η ng).cost ≤
      Fintype.card ι * (Fintype.card D * (chg G W + chg G W + 1) + 1) := by
  refine ctotal2_cost _ _ fun p k => ?_
  by_cases h1 : p = i
  · simp [h1]
  · by_cases h2 : p ∈ R
    · simp only [h1, h2, ↓reduceIte]
      exact bind_add_le _ _ (op_le_chg (hη p) (hng k)) (op_le_chg (hst p k) (hprod p k))
    · simp [h1, h2]

omit [Fintype D] [DecidableEq D] in
theorem cupd2_cost {R : Finset ι} {st : State ι D} {i : ι} {η : ι → ℚ} {nc : ι → ℚ} {G W : ℕ}
    (hη : ∀ p, Fits (η p) G) (hnc : ∀ j, Fits (nc j) G) (hst : ∀ p j, Fits (st.2 p j) G)
    (hprod : ∀ p j, Fits (η p * nc j) G) :
    (cupd2 R st i η nc).cost ≤
      Fintype.card ι * (Fintype.card ι * (chg G W + chg G W + 1) + 1) := by
  refine ctotal2_cost _ _ fun p j => ?_
  by_cases h1 : p = i
  · simp [h1]
  · by_cases h2 : p ∈ R
    · simp only [h1, h2, ↓reduceIte]
      exact bind_add_le _ _ (op_le_chg (hη p) (hnc j)) (op_le_chg (hst p j) (hprod p j))
    · simp [h1, h2]

/-- One clocked elimination step costs a polynomial in the dimensions and the
length of the supplied entries. -/
theorem gstep_cost (hL : ∀ i k, Fits (L i k) b)
    (hst1 : ∀ p k, Fits (st.1 p k) (gvBits b (Fintype.card ι) (Fintype.card D)))
    (hst2 : ∀ p j, Fits (st.2 p j) (solveBits b (Fintype.card ι) (Fintype.card D))) :
    (gstep L R st i).cost ≤ stepBits b (Fintype.card ι) (Fintype.card D) := by
  set m := Fintype.card ι with hm0
  set dc := Fintype.card D with hdc0
  set A := allBits b m dc with hA
  set Q := chg A (m + dc) with hQ
  set M := m + dc + 1 with hM
  have hmM : m ≤ M := by omega
  have hdM : dc ≤ M := by omega
  have hmW : m ≤ m + dc := by omega
  have hdW : dc ≤ m + dc := by omega
  have hb : 2 * b ≤ A := by rw [hA]; unfold allBits; omega
  have hbA : b ≤ A := by omega
  have hgv : gvBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hsol : solveBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hgam : gamB b dc ≤ A := by rw [hA]; unfold allBits; omega
  have hu2 : 2 * uBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have huA : uBits b m dc ≤ A := by omega
  have hucA : ucBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hnA : nBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hetaA : etaBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hbgv : 2 * (b + gvBits b m dc) ≤ A := by rw [hA]; unfold allBits; omega
  have hgamgv : gamB b dc + gvBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hgamsol : gamB b dc + solveBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hng : uBits b m dc + nBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hncA : ucBits b m dc + nBits b m dc ≤ A := by rw [hA]; unfold allBits; omega
  have hetang : etaBits b m dc + (uBits b m dc + nBits b m dc) ≤ A := by
    rw [hA]; unfold allBits; omega
  have hetanc : etaBits b m dc + (ucBits b m dc + nBits b m dc) ≤ A := by
    rw [hA]; unfold allBits; omega
  have hsumgv : (gamB b dc + gvBits b m dc + 1) * m ≤ A := by
    have h := huA; unfold uBits at h; omega
  have hsumsol : (gamB b dc + solveBits b m dc + 1) * m ≤ A := by
    have h := hucA; unfold ucBits at h; omega
  have hRcard : R.card ≤ m := by
    rw [hm0, ← Fintype.card_coe R]
    exact Fintype.card_le_of_injective (fun x => x.val) Subtype.val_injective
  have hgamma : ∀ p : ι, Fits (L p ⬝ᵥ L i) (gamB b dc) := by
    intro p
    rw [gamB]
    exact dot_fits (hL p) (hL i)
  have huval : ∀ k, Fits (L i k - ∑ p ∈ R, (L p ⬝ᵥ L i) * st.1 p k) (uBits b m dc) := by
    intro k
    have hsum := (Fits.sum R _ (fun p => (hgamma p).mul (hst1 p k))).mono
      (Nat.mul_le_mul_left (gamB b dc + gvBits b m dc + 1) hRcard)
    exact ((hL i k).sub hsum).mono (by rw [uBits])
  have hucval : ∀ j, Fits ((if j = i then (1:ℚ) else 0) -
      ∑ p ∈ R, (L p ⬝ᵥ L i) * st.2 p j) (ucBits b m dc) := by
    intro j
    have h0 : Fits (if j = i then (1:ℚ) else 0) 0 := by
      by_cases hj : j = i
      · simpa [hj] using (Fits.one : Fits (1:ℚ) 0)
      · simpa [hj] using (Fits.zero : Fits (0:ℚ) 0)
    have hsum := (Fits.sum R _ (fun p => (hgamma p).mul (hst2 p j))).mono
      (Nat.mul_le_mul_left (gamB b dc + solveBits b m dc + 1) hRcard)
    exact (h0.sub hsum).mono (by rw [ucBits]; omega)
  have hnval : Fits ((fun k => L i k - ∑ p ∈ R, (L p ⬝ᵥ L i) * st.1 p k) ⬝ᵥ
      (fun k => L i k - ∑ p ∈ R, (L p ⬝ᵥ L i) * st.1 p k)) (nBits b m dc) := by
    rw [nBits]
    exact dot_fits huval huval
  have hetaval : ∀ p : ι, Fits (L i ⬝ᵥ st.1 p) (etaBits b m dc) := by
    intro p
    rw [etaBits]
    exact dot_fits (fun k => (hL i k).mono (by omega)) (fun k => (hst1 p k).mono (by omega))
  have hunit : ∀ a x : ℕ, a ≤ M → x ≤ M * (2 * Q + 2) + 2 * Q + 2 →
      a * x ≤ stepUnit b m dc := fun a x ha hx => Nat.mul_le_mul ha hx
  have hmul : ∀ a y : ℕ, a ≤ M → y ≤ 2 * Q + 2 → a * y ≤ M * (2 * Q + 2) :=
    fun a y ha hy => Nat.mul_le_mul ha hy
  rw [gstep, stepBits]
  refine bind_add_le _ _ le_rfl ?_
  refine bind_step (k := 8) _ _ ?_ ?_
  · refine le_trans (cgam_cost hL hb hdW) (hunit _ _ hmM ?_)
    simp only [← hdc0, ← hQ]
    have h := hmul dc (Q + Q) hdM (by omega)
    omega
  simp only [cgam_val]
  refine bind_step (k := 7) _ _ ?_ ?_
  · refine le_trans (cu_cost hgamma hst1 (fun p k => (hL p k).mono hbA) hgamgv hsumgv
      hRcard hmW) (hunit _ _ hdM ?_)
    simp only [← hm0, ← hQ]
    have h := hmul m (Q + Q) hmM (by omega)
    omega
  simp only [cu_val]
  refine bind_step (k := 6) _ _ ?_ ?_
  · refine le_trans (cuc_cost hgamma hst2 hgamsol hsumsol hRcard hmW) (hunit _ _ hmM ?_)
    simp only [← hm0, ← hQ]
    have h := hmul m (Q + Q) hmM (by omega)
    omega
  simp only [cuc_val]
  refine bind_step (k := 5) _ _ ?_ ?_
  · refine le_trans (cdot_cost_chg huval huval hu2 hdW) (hunit _ _ hdM ?_)
    simp only [← hQ]
    have h := hmul dc (Q + Q) hdM (by omega)
    omega
  simp only [cdot_val]
  refine bind_step (k := 4) _ _ ?_ ?_
  · refine le_trans (cscale_cost (W := m + dc) (fun k => (huval k).mono huA) (hnval.mono hnA))
      (hunit _ _ hdM ?_)
    simp only [← hQ]
    omega
  simp only [cscale_val]
  refine bind_step (k := 3) _ _ ?_ ?_
  · refine le_trans (cscale_cost (W := m + dc) (fun j => (hucval j).mono hucA) (hnval.mono hnA))
      (hunit _ _ hmM ?_)
    simp only [← hQ]
    omega
  simp only [cscale_val]
  refine bind_step (k := 2) _ _ ?_ ?_
  · refine le_trans (ceta_cost (fun p k => (hL p k).mono (by omega))
      (fun p k => (hst1 p k).mono (by omega)) hbgv hdW) (hunit _ _ hmM ?_)
    simp only [← hdc0, ← hQ]
    have h := hmul dc (Q + Q) hdM (by omega)
    omega
  simp only [ceta_val]
  refine bind_step (k := 1) _ _ ?_ ?_
  · refine le_trans (cupd1_cost (fun p => (hetaval p).mono hetaA)
      (fun k => ((huval k).div hnval).mono hng) (fun p k => (hst1 p k).mono hgv)
      (fun p k => ((hetaval p).mul ((huval k).div hnval)).mono hetang) (W := m + dc))
      (hunit _ _ hmM ?_)
    simp only [← hdc0, ← hQ]
    have h := hmul dc (Q + Q + 1) hdM (by omega)
    omega
  simp only [cupd1_val]
  refine bind_step (k := 0) _ _ ?_ ?_
  · refine le_trans (cupd2_cost (fun p => (hetaval p).mono hetaA)
      (fun j => ((hucval j).div hnval).mono hncA) (fun p j => (hst2 p j).mono hsol)
      (fun p j => ((hetaval p).mul ((hucval j).div hnval)).mono hetanc) (W := m + dc))
      (hunit _ _ hmM ?_)
    simp only [← hm0, ← hQ]
    have h := hmul m (Q + Q + 1) hmM (by omega)
    omega
  simp

/-- The whole clocked solver costs at most one step bound per row. -/
theorem gsolve_cost (hL : ∀ i k, Fits (L i k) b) : ∀ (l : List ι), l.Nodup →
    LinearIndependent ℚ (fun j : ↥l.toFinset => L j.val) →
    (gsolve L l).cost ≤ l.length * stepBits b (Fintype.card ι) (Fintype.card D)
  | [], _, _ => by simp [gsolve]
  | i :: rest, hnd, ind => by
      have hcons : (i :: rest).toFinset = insert i rest.toFinset := List.toFinset_cons
      have hnr := List.nodup_cons.mp hnd
      have hsub : rest.toFinset ⊆ insert i rest.toFinset := Finset.subset_insert i _
      have ind' : LinearIndependent ℚ (fun j : ↥(insert i rest.toFinset) => L j.val) :=
        hcons ▸ ind
      have indrest : LinearIndependent ℚ (fun j : ↥rest.toFinset => L j.val) :=
        ind'.comp (fun j : ↥rest.toFinset => (⟨j.val, hsub j.property⟩ :
            ↥(insert i rest.toFinset)))
          (fun a b hab => Subtype.ext
            (congrArg (fun x : ↥(insert i rest.toFinset) => x.val) hab))
      have hfits := gsolve_fits (b := b) rest hnr.2 indrest hL
      have h1 := gsolve_cost hL rest hnr.2 indrest
      have h2 := gstep_cost (L := L) (R := rest.toFinset)
        (st := (gsolve L rest).val) (i := i) (b := b) hL hfits.2 hfits.1
      show (gsolve L rest >>= fun st => gstep L rest.toFinset st i).cost ≤ _
      rw [Counted.bind_cost, List.length_cons]
      have he : (rest.length + 1) * stepBits b (Fintype.card ι) (Fintype.card D) =
          rest.length * stepBits b (Fintype.card ι) (Fintype.card D)
            + stepBits b (Fintype.card ι) (Fintype.card D) := by ring
      omega


end StepCost

end ThresholdCounting.Gcost
