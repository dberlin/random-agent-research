module

public import Mathlib
public import Basic
public import Upper
public import Pfaffian
public import PfaffianCount
public import Entropy

@[expose] public section

/-!
# The upper bound for the Pfaffian: the row-order program (Theorem `th:pf`, "Row order")

We build, over every field `F`, an ROABP computing `Pf_n = pfPoly F n` that reads the edge
variables `X_{ij}`, `i < j`, in the row order (lexicographically: by `i`, then by `j`).

**The program for an arbitrary order.**  Fix any enumeration `ord : Fin N ≃ Edge n` of the
edges.  After the first `t` edges have been read, let `A_t` be the alternating matrix whose
upper entries are the variables of the edges already read and `0` elsewhere (`Am`).  The
register of a vertex set `V ⊆ [n]` holds `pfaff A_t V`, the signed sum of the matchings of `V`
by edges already read (`pfVec`).  Reading the edge `e_t = (k, j)` adds `± X_{kj}` times the
register of `V \ {k, j}` to the register of `V` for `k, j ∈ V` (`pfaff_Am_succ`, the expansion
along `k`).  Only the registers in `states ord t` are kept: those `V` which have a perfect
matching by edges already read, and which contain every vertex that no later edge touches; all
other registers are zero anyway (`pfaff_Am_eq_zero`).  At the end the register of the full
vertex set is `Pf_n`.  `exists_roabp_pf_of_order` turns this into an ROABP whose width is any
bound for the numbers of kept registers.

**The row order.**  For the lexicographic enumeration `rowOrder n`, when the next edge is
`(k, j)`, a kept set `V` contains all vertices `< k`, every edge used has smaller endpoint
`≤ k`, so the later vertices `T = V ∩ (k, n)` are matched injectively into `V ∩ [0, k]`, and
`|V|` is even.  Hence `V` is determined by `T` and by whether `k ∈ V`, with
`|T| ≤ k, |T| ≡ k (mod 2)` if `k ∉ V` (the paper's pending registers `a_S`) and
`|T| ≤ k + 1, |T| ≡ k + 1` if `k ∈ V` (the completed registers `b_T`).  This gives at most
`D n k + D n (k+1)` registers (`card_states_row`), so the width `pfWidth n = max_{k ≤ n}
(D n k + D n (k+1))` suffices (`exists_roabp_pf_rowOrder`).

**The size.**  `pf_upper_width`: `pfWidth n ≤ 800 φⁿ/√n` for `n ≥ 1`.  For `100 k ≤ 31 n` the
ratios of consecutive binomials `binom (n-k) (t-1) / binom (n-k) t`, `t ≤ k`, are at most
`0.82`, so `D n k ≤ (100/18) binom (n-k) k ≤ 106 φⁿ/√n` by `choose_sub_le_phi`; for
`100 k > 31 n`, `D n k ≤ 2^{n-k} ≤ 2^{0.69 n} ≤ 400 φⁿ/√n` since `0.69 < log₂ φ`.

`exists_roabp_pf_upper` combines the two.
-/

namespace DetOrbit

open MvPolynomial Matrix Finset

/-! ### The program for an arbitrary order of the edges -/

section Program

variable {n N : ℕ} (ord : Fin N ≃ Edge n)

/-- The pair `f` is an edge read before step `t`. -/
def readBefore (t : ℕ) (f : Fin n × Fin n) : Prop :=
  ∃ h : f.1 < f.2, (ord.symm ⟨f, h⟩).val < t

/-- The vertex `v` is touched by no edge read at a step `≥ t`. -/
def deadAt (t : ℕ) (v : Fin n) : Prop :=
  ∀ s : Fin N, t ≤ s.val → v ≠ (ord s).1.1 ∧ v ≠ (ord s).1.2

/-- The registers kept after `t` steps: vertex sets with a perfect matching by edges already
read, containing every vertex that no later edge touches. -/
noncomputable def states (t : ℕ) : Finset (Finset (Fin n)) := by
  classical exact
    univ.filter fun V => (∃ M ∈ pms V, ∀ f ∈ M, readBefore ord t f) ∧ ∀ v, deadAt ord t v → v ∈ V

lemma mem_states {t : ℕ} {V : Finset (Fin n)} :
    V ∈ states ord t ↔ (∃ M ∈ pms V, ∀ f ∈ M, readBefore ord t f) ∧
      ∀ v, deadAt ord t v → v ∈ V := by
  unfold states
  simp

lemma deadAt_succ {t : ℕ} {v : Fin n} (h : deadAt ord t v) : deadAt ord (t + 1) v :=
  fun s hs => h s (by omega)

variable (F : Type*) [Field F]

/-- The variables of the edges read before step `t`, and `0` for the others. -/
noncomputable def xs (t : ℕ) : Edge n → MvPolynomial (Edge n) F :=
  fun e => if (ord.symm e).val < t then X e else 0

/-- The alternating matrix of the edges read before step `t`. -/
noncomputable def Am (t : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Edge n) F) :=
  altMat (xs ord F t)

variable {F}

lemma Am_apply {t : ℕ} {a b : Fin n} (hab : a < b) :
    Am ord F t a b = if (ord.symm ⟨(a, b), hab⟩).val < t then X ⟨(a, b), hab⟩ else 0 := by
  simp [Am, altMat, hab, xs]

/-- Registers outside the kept ones vanish: without a perfect matching by edges already read,
the Pfaffian of `A_t` on `V` is zero. -/
lemma pfaff_Am_eq_zero {t : ℕ} {V : Finset (Fin n)}
    (h : ¬ ∃ M ∈ pms V, ∀ f ∈ M, readBefore ord t f) : pfaff (Am ord F t) V = 0 := by
  unfold pfaff
  refine sum_eq_zero fun M hM => ?_
  have h' : ∃ f ∈ M, ¬ readBefore ord t f := by
    by_contra hc
    push Not at hc
    exact h ⟨M, hM, hc⟩
  obtain ⟨f, hf, hnot⟩ := h'
  have hlt := (mem_pms.mp hM).lt hf
  rw [prod_eq_zero hf, mul_zero]
  rw [Am_apply ord hlt, ite_eq_right]
  exact fun h' => hnot ⟨hlt, h'⟩

/-- At the end all edges are read. -/
lemma Am_top : Am ord F N = altMat (fun e => X e) := by
  unfold Am
  congr 1
  funext e
  simp [xs, (ord.symm e).isLt]

/-- Reading the edge `e_t` changes only its entry. -/
lemma Am_succ_apply (t : Fin N) {a b : Fin n} (hab : a < b) :
    Am ord F (t.val + 1) a b =
      Am ord F t a b + if (a, b) = (ord t).1 then X (ord t) else 0 := by
  rw [Am_apply ord hab, Am_apply ord hab]
  have key : ((a, b) = (ord t).1) ↔ ord.symm ⟨(a, b), hab⟩ = t := by
    rw [Equiv.symm_apply_eq]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  by_cases h : ord.symm ⟨(a, b), hab⟩ = t
  · have h2 : (⟨(a, b), hab⟩ : Edge n) = ord t := by rw [← h, Equiv.apply_symm_apply]
    rw [ite_eq_left (by rw [h]; omega), ite_eq_right (by rw [h]; omega), ite_eq_left (key.mpr h), h2, zero_add]
  · have h1 : (ord.symm ⟨(a, b), hab⟩).val ≠ t.val := fun h' => h (Fin.ext h')
    rw [ite_eq_right (mt key.mp h), add_zero]
    exact if_congr ⟨fun h' => by omega, fun h' => by omega⟩ rfl rfl

/-- **Reading one edge.**  If `e_t = (k, j)`, then
`pfaff A_{t+1} V = pfaff A_t V ± X_{kj} pfaff A_t (V \ {k, j})` (the second term only for
`k, j ∈ V`), by expansion along `k`. -/
lemma pfaff_Am_succ (t : Fin N) (V : Finset (Fin n)) :
    pfaff (Am ord F (t.val + 1)) V = pfaff (Am ord F t) V +
      if (ord t).1.1 ∈ V ∧ (ord t).1.2 ∈ V then
        (-1) ^ inv {(ord t).1.1, (ord t).1.2} ((V.erase (ord t).1.1).erase (ord t).1.2) *
          X (ord t) * pfaff (Am ord F t) ((V.erase (ord t).1.1).erase (ord t).1.2)
      else 0 := by
  set k := (ord t).1.1 with hk
  set j := (ord t).1.2 with hj
  have hkj : k < j := (ord t).2
  have hpair : (ord t).1 = (k, j) := rfl
  -- entries agree off the edge `(k, j)`
  have hoff : ∀ a b, a < b → (a ≠ k ∨ b ≠ j) → Am ord F (t.val + 1) a b = Am ord F t a b := by
    intro a b hab hne
    rw [Am_succ_apply ord t hab, ite_eq_right, add_zero]
    rw [hpair]
    intro h
    simp only [Prod.mk.injEq] at h
    rcases hne with hne | hne
    · exact hne h.1
    · exact hne h.2
  by_cases hkV : k ∈ V
  swap
  · rw [ite_eq_right (fun h => hkV h.1), add_zero]
    exact pfaff_congr fun a ha b _ hab => hoff a b hab (Or.inl fun h => hkV (h ▸ ha))
  by_cases hjV : j ∈ V
  swap
  · rw [ite_eq_right (fun h => hjV h.2), add_zero]
    exact pfaff_congr fun a _ b hb hab => hoff a b hab (Or.inr fun h => hjV (h ▸ hb))
  rw [ite_eq_left ⟨hkV, hjV⟩, pfaff_expand _ hkV, pfaff_expand _ hkV]
  have hjE : j ∈ V.erase k := mem_erase.mpr ⟨hkj.ne', hjV⟩
  have hrest : ∀ x ∈ V.erase k, pfaff (Am ord F (t.val + 1)) ((V.erase k).erase x) =
      pfaff (Am ord F t) ((V.erase k).erase x) := by
    intro x _
    refine pfaff_congr fun a ha b _ hab => hoff a b hab (Or.inl fun h => ?_)
    subst h
    simp at ha
  have hentry : ∀ x ∈ V.erase k, Am ord F (t.val + 1) (sp k x).1 (sp k x).2 =
      Am ord F t (sp k x).1 (sp k x).2 + if x = j then X (ord t) else 0 := by
    intro x hx
    have hxk : x ≠ k := (mem_erase.mp hx).1
    rw [Am_succ_apply ord t (sp_lt hxk.symm), hpair]
    congr 1
    refine if_congr ?_ rfl rfl
    unfold sp
    split_ifs with h
    · simp
    · simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -⟩; exact absurd h1 hxk
      · rintro rfl; exact absurd hkj h
  rw [sum_congr rfl fun x hx => by rw [hrest x hx, hentry x hx]]
  simp only [mul_add, add_mul, sum_add_distrib, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq' (V.erase k) j, ite_eq_left hjE]

/-- The register vector after `t` steps. -/
noncomputable def pfVec (t : ℕ) : Finset (Fin n) → MvPolynomial (Edge n) F :=
  fun V => if V ∈ states ord t then pfaff (Am ord F t) V else 0

variable (F) in
/-- The factor of the edge `e_t = (k, j)`: keep every register, and add `± y` times the register
of `V' \ {k, j}` to the register of `V' ∋ k, j`; only kept registers are used. -/
noncomputable def pfStep (t : Fin N) : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial F) :=
  Matrix.of fun V V' => if V' ∈ states ord (t.val + 1) ∧ V ∈ states ord t then
    (if V = V' then 1 else 0) +
    (if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' ∧ V = (V'.erase (ord t).1.1).erase (ord t).1.2 then
      Polynomial.C ((-1) ^ inv {(ord t).1.1, (ord t).1.2} V : F) * Polynomial.X else 0) else 0

lemma pfStep_eval (t : Fin N) (V V' : Finset (Fin n)) :
    ((pfStep ord F t).map (Polynomial.aeval (X (ord t) : MvPolynomial (Edge n) F))) V V' =
      if V' ∈ states ord (t.val + 1) ∧ V ∈ states ord t then
        (if V = V' then 1 else 0) +
        (if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' ∧ V = (V'.erase (ord t).1.1).erase (ord t).1.2 then
          (-1) ^ inv {(ord t).1.1, (ord t).1.2} V * X (ord t) else 0) else 0 := by
  simp only [pfStep, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma pfVec_eq_of_succ {t : Fin N} {V : Finset (Fin n)} (h : V ∈ states ord (t.val + 1)) :
    pfVec ord (F := F) t V = pfaff (Am ord F t) V := by
  unfold pfVec
  split_ifs with h'
  · rfl
  · symm
    apply pfaff_Am_eq_zero
    intro hM
    apply h'
    rw [mem_states] at h ⊢
    exact ⟨hM, fun v hv => h.2 v (deadAt_succ ord hv)⟩

lemma pfVec_erase_eq {t : Fin N} {V : Finset (Fin n)} (h : V ∈ states ord (t.val + 1)) :
    pfVec ord (F := F) t ((V.erase (ord t).1.1).erase (ord t).1.2) =
      pfaff (Am ord F t) ((V.erase (ord t).1.1).erase (ord t).1.2) := by
  unfold pfVec
  split_ifs with h'
  · rfl
  · symm
    apply pfaff_Am_eq_zero
    intro hM
    apply h'
    rw [mem_states] at h ⊢
    refine ⟨hM, fun v hv => ?_⟩
    have hvV := h.2 v (deadAt_succ ord hv)
    have := hv t le_rfl
    exact mem_erase.mpr ⟨this.2, mem_erase.mpr ⟨this.1, hvV⟩⟩

/-- One step of the program. -/
lemma pfVec_step (t : Fin N) :
    pfVec ord (F := F) t ᵥ* (pfStep ord F t).map
      (Polynomial.aeval (X (ord t) : MvPolynomial (Edge n) F)) = pfVec ord (t.val + 1) := by
  funext V'
  simp only [vecMul, dotProduct, pfStep_eval]
  by_cases hV' : V' ∈ states ord (t.val + 1)
  swap
  · have : ∀ V, pfVec ord (F := F) t V * (if V' ∈ states ord (t.val + 1) ∧ V ∈ states ord t then
        (if V = V' then (1 : MvPolynomial (Edge n) F) else 0) +
        (if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' ∧ V = ((V'.erase (ord t).1.1).erase (ord t).1.2) then ((-1) ^ inv {(ord t).1.1, (ord t).1.2} V * X (ord t)) else 0) else 0) = 0 := by
      intro V; rw [ite_eq_right (fun h => hV' h.1), mul_zero]
    rw [sum_congr rfl fun V _ => this V, sum_const_zero]
    unfold pfVec
    rw [ite_eq_right hV']
  have hdrop : ∀ V, pfVec ord (F := F) t V *
      (if V' ∈ states ord (t.val + 1) ∧ V ∈ states ord t then
        (if V = V' then (1 : MvPolynomial (Edge n) F) else 0) +
        (if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' ∧ V = ((V'.erase (ord t).1.1).erase (ord t).1.2) then ((-1) ^ inv {(ord t).1.1, (ord t).1.2} V * X (ord t)) else 0) else 0) =
      (if V' = V then pfVec ord t V else 0) +
      (if ((V'.erase (ord t).1.1).erase (ord t).1.2) = V then (if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' then pfVec ord t V * ((-1) ^ inv {(ord t).1.1, (ord t).1.2} V * X (ord t)) else 0) else 0) := by
    intro V
    by_cases hV : V ∈ states ord t
    · rw [ite_eq_left ⟨hV', hV⟩, mul_add]
      congr 1
      · by_cases h : V = V'
        · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
      · by_cases h : ((V'.erase (ord t).1.1).erase (ord t).1.2) = V
        · rw [ite_eq_left h]
          by_cases h2 : (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V'
          · rw [ite_eq_left ⟨h2.1, h2.2, h.symm⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h3 => h2 ⟨h3.1, h3.2.1⟩), ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h, ite_eq_right (fun h3 => h h3.2.2.symm), mul_zero]
    · have : pfVec ord (F := F) t V = 0 := by unfold pfVec; rw [ite_eq_right hV]
      simp [this]
  rw [sum_congr rfl fun V _ => hdrop V]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_univ, ite_true]
  have e0 : pfVec ord (F := F) t V' = pfaff (Am ord F t) V' := pfVec_eq_of_succ ord hV'
  have e1 : pfVec ord (F := F) t ((V'.erase (ord t).1.1).erase (ord t).1.2) = pfaff (Am ord F t) ((V'.erase (ord t).1.1).erase (ord t).1.2) := pfVec_erase_eq ord hV'
  have e2 : pfVec ord (F := F) (t.val + 1) V' = pfaff (Am ord F (t.val + 1)) V' := by
    unfold pfVec; rw [ite_eq_left hV']
  have e3 : pfaff (Am ord F (t.val + 1)) V' = pfaff (Am ord F t) V' +
      if (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V' then (-1) ^ inv {(ord t).1.1, (ord t).1.2} ((V'.erase (ord t).1.1).erase (ord t).1.2) * X (ord t) * pfaff (Am ord F t) ((V'.erase (ord t).1.1).erase (ord t).1.2) else 0 :=
    pfaff_Am_succ ord t V'
  rw [e0, e1, e2, e3]
  refine congrArg (pfaff (Am ord F t) V' + ·) ?_
  by_cases h : (ord t).1.1 ∈ V' ∧ (ord t).1.2 ∈ V'
  · rw [ite_eq_left h, ite_eq_left h]; ring
  · rw [ite_eq_right h, ite_eq_right h]

lemma eq_empty_of_mem_states_zero {V : Finset (Fin n)} (h : V ∈ states ord 0) : V = ∅ := by
  obtain ⟨⟨M, hM, hread⟩, -⟩ := (mem_states ord).mp h
  have hM0 : M = ∅ := by
    refine eq_empty_of_forall_notMem fun f hf => ?_
    obtain ⟨_, hlt⟩ := hread f hf
    omega
  subst hM0
  rw [← (mem_pms.mp hM).verts_eq]
  simp [verts]

/-- **The program for an arbitrary order.**  For every enumeration `ord` of the edges and every
bound `w` for the numbers of kept registers, `Pf_n` is computed by an ROABP of width `w` reading
the edges in the order `ord`, with factors of degree at most one. -/
theorem exists_roabp_pf_of_order (w : ℕ) (hw : ∀ t : Fin (N + 1), (states ord t.val).card ≤ w) :
    ∃ H : Roabp F (Edge n) N w, H.order = ord ∧ (∀ k i j, (H.M k i j).natDegree ≤ 1) ∧
      H.eval = pfPoly F n := by
  classical
  let u0 : Finset (Fin n) → F := fun V => if V ∈ states ord 0 ∧ V = ∅ then 1 else 0
  let v0 : Finset (Fin n) → F := fun V => if V ∈ states ord N ∧ V = univ then 1 else 0
  let α : Fin (N + 1) → Finset (Finset (Fin n)) := fun t => states ord t.val
  have hu : ∀ V, V ∉ α 0 → u0 V = 0 := fun V hV => ite_eq_right fun h => hV h.1
  have hv : ∀ V, V ∉ α (Fin.last N) → v0 V = 0 := fun V hV => ite_eq_right fun h => hV h.1
  have hN : ∀ t V V', pfStep ord F t V V' ≠ 0 → V ∈ α t.castSucc ∧ V' ∈ α t.succ := by
    intro t V V' hne
    simp only [pfStep, Matrix.of_apply] at hne
    by_cases h : V' ∈ states ord (t.val + 1) ∧ V ∈ states ord t
    · exact ⟨h.2, h.1⟩
    · rw [ite_eq_right h] at hne; exact absurd rfl hne
  have hdeg : ∀ t V V', (pfStep ord F t V V').natDegree ≤ 1 := by
    intro t V V'
    simp only [pfStep, Matrix.of_apply]
    split_ifs <;> simp
  obtain ⟨H, hord, hdegH, heval⟩ :=
    Roabp.exists_of_supported ord u0 v0 (pfStep ord F) α hw hu hv hN 1 hdeg
  refine ⟨H, hord, hdegH, ?_⟩
  rw [heval, dotProduct_mulVec]
  have h0 : (fun V => (C (u0 V) : MvPolynomial (Edge n) F)) = pfVec ord 0 := by
    funext V
    simp only [u0, pfVec]
    by_cases hV : V ∈ states ord 0
    · have := eq_empty_of_mem_states_zero ord hV
      subst this
      simp [hV, pfaff_empty]
    · simp [hV]
  have hp : pfVec ord (F := F) 0 ᵥ* (List.ofFn fun k =>
      (pfStep ord F k).map (Polynomial.aeval (X (ord k) : MvPolynomial (Edge n) F))).prod =
      pfVec ord N := by
    have := vecMul_prod_ofFn (fun k =>
      (pfStep ord F k).map (Polynomial.aeval (X (ord k) : MvPolynomial (Edge n) F)))
      (fun t : Fin (N + 1) => pfVec ord (F := F) t.val) (fun t => by simpa using pfVec_step ord t)
    simpa using this
  rw [h0, hp]
  simp only [dotProduct, v0]
  rw [sum_eq_single univ]
  · have hpf : pfaff (Am ord F N) univ = pfPoly F n := by rw [Am_top]; rfl
    unfold pfVec
    by_cases hU : univ ∈ states ord N
    · simp [hU, hpf]
    · simp only [hU, false_and, ite_false, map_zero, mul_zero]
      rw [← hpf, pfaff_Am_eq_zero]
      intro hM
      exact hU ((mem_states ord).mpr ⟨hM, fun v _ => mem_univ v⟩)
  · intro V _ hV
    simp [hV]
  · simp

end Program

/-! ### The row order and its register count -/

section RowOrder

/-- The edges, ordered lexicographically. -/
abbrev LexEdge (n : ℕ) := {p : Lex (Fin n × Fin n) // (ofLex p).1 < (ofLex p).2}

/-- Lexicographically ordered edges are edges. -/
def lexEdgeEquiv (n : ℕ) : LexEdge n ≃ Edge n where
  toFun p := ⟨ofLex p.1, p.2⟩
  invFun e := ⟨toLex e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row order: the edges `(i, j)`, `i < j`, by `i` and then by `j`. -/
noncomputable def rowOrder (n : ℕ) : Fin (Fintype.card (Edge n)) ≃ Edge n :=
  (Fintype.orderIsoFinOfCardEq (LexEdge n) (Fintype.card_congr (lexEdgeEquiv n))).toEquiv.trans
    (lexEdgeEquiv n)

lemma rowOrder_lt_iff {n : ℕ} (a b : Fin (Fintype.card (Edge n))) :
    toLex (rowOrder n a).1 < toLex (rowOrder n b).1 ↔ a < b := by
  have := (Fintype.orderIsoFinOfCardEq (LexEdge n)
    (Fintype.card_congr (lexEdgeEquiv n))).lt_iff_lt (x := a) (y := b)
  rw [← this]
  rfl

lemma rowOrder_le_iff {n : ℕ} (a b : Fin (Fintype.card (Edge n))) :
    toLex (rowOrder n a).1 ≤ toLex (rowOrder n b).1 ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, rowOrder_lt_iff]

/-- The row order is lexicographic. -/
theorem rowOrder_lex {n : ℕ} (a b : Fin (Fintype.card (Edge n))) (h : a < b) :
    toLex (rowOrder n a).1 < toLex (rowOrder n b).1 := (rowOrder_lt_iff a b).mpr h

/-- Subsets of `X` of size at most `a` and of the parity of `a`. -/
lemma card_powerset_filter_le {α : Type*} [DecidableEq α] (X : Finset α) (a : ℕ) :
    (X.powerset.filter fun T => T.card ≤ a ∧ T.card % 2 = a % 2).card ≤
      ∑ t ∈ range (a + 1), if t % 2 = a % 2 then X.card.choose t else 0 := by
  rw [← sum_filter]
  calc (X.powerset.filter fun T => T.card ≤ a ∧ T.card % 2 = a % 2).card
      ≤ (((range (a + 1)).filter fun t => t % 2 = a % 2).biUnion
          fun t => X.powersetCard t).card := by
        refine card_le_card fun T hT => ?_
        rw [mem_filter, mem_powerset] at hT
        rw [mem_biUnion]
        exact ⟨T.card, mem_filter.mpr ⟨mem_range.mpr (by omega), hT.2.2⟩,
          mem_powersetCard.mpr ⟨hT.1, rfl⟩⟩
    _ ≤ ∑ t ∈ (range (a + 1)).filter fun t => t % 2 = a % 2, (X.powersetCard t).card :=
        card_biUnion_le
    _ = _ := sum_congr rfl fun t _ => card_powersetCard t X

variable {n : ℕ}

/-- **Register count in the row order.**  If the next edge is `(k, j)`, the kept registers
number at most `D n k + D n (k+1)`. -/
theorem card_states_row (t : Fin (Fintype.card (Edge n))) :
    (states (rowOrder n) t.val).card ≤
      D n (rowOrder n t).1.1 + D n ((rowOrder n t).1.1 + 1) := by
  classical
  set ord := rowOrder n
  set k := (ord t).1.1 with hk
  -- vertices below `k` are touched by no later edge
  have hdead : ∀ v : Fin n, v < k → deadAt ord t v := by
    intro v hv s hs
    have hle : toLex (ord t).1 ≤ toLex (ord s).1 := (rowOrder_le_iff t s).mpr (Fin.le_def.mpr hs)
    have h1 : (ord t).1.1 ≤ (ord s).1.1 := (Prod.Lex.toLex_le_toLex'.mp hle).1
    have h2 := (ord s).2
    constructor
    · exact (lt_of_lt_of_le hv h1).ne
    · exact (lt_of_lt_of_le hv (h1.trans h2.le)).ne
  -- edges already read have smaller endpoint at most `k`
  have hread : ∀ f, readBefore ord t f → f.1 ≤ k := by
    rintro f ⟨hf, hlt⟩
    have h := (rowOrder_lt_iff (ord.symm ⟨f, hf⟩) t).mpr (Fin.lt_def.mpr hlt)
    rw [Equiv.apply_symm_apply] at h
    exact (Prod.Lex.toLex_lt_toLex'.mp h).1
  -- the structure of a kept set
  have key : ∀ V ∈ states ord t, (∀ v : Fin n, v < k → v ∈ V) ∧
      (V.filter (k < ·)).card ≤ (V.filter (· ≤ k)).card ∧ Even V.card := by
    intro V hV
    obtain ⟨⟨M, hM, hMr⟩, hd⟩ := (mem_states ord).mp hV
    have hPM := mem_pms.mp hM
    refine ⟨fun v hv => hd v (hdead v hv), ?_, ⟨M.card, by rw [card_eq_two_mul hPM]; ring⟩⟩
    set M' := M.filter fun f => k < f.2
    have h1 : V.filter (k < ·) ⊆ M'.image Prod.snd := by
      intro v hv
      rw [mem_filter] at hv
      rw [← hPM.verts_eq, mem_verts] at hv
      obtain ⟨⟨f, hf, hvf⟩, hkv⟩ := hv
      rcases hvf with rfl | rfl
      · exact absurd (hread f (hMr f hf)) (not_le.mpr hkv)
      · exact mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hkv⟩, rfl⟩
    have h2 : M'.image Prod.fst ⊆ V.filter (· ≤ k) := by
      intro v hv
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hv
      have hfM := (mem_filter.mp hf).1
      exact mem_filter.mpr ⟨hPM.fst_mem hfM, hread f (hMr f hfM)⟩
    have h3 : (M'.image Prod.fst).card = M'.card :=
      card_image_of_injOn fun f hf g hg h =>
        hPM.eq_of_common (mem_filter.mp hf).1 (mem_filter.mp hg).1 (Or.inl rfl) (Or.inl h)
    calc (V.filter (k < ·)).card ≤ (M'.image Prod.snd).card := card_le_card h1
      _ ≤ M'.card := card_image_le
      _ = (M'.image Prod.fst).card := h3.symm
      _ ≤ _ := card_le_card h2
  -- the low part of a kept set
  have hlow : ∀ V ∈ states ord t, (V.filter (· ≤ k)).card = k.val + if k ∈ V then 1 else 0 := by
    intro V hV
    have hb := (key V hV).1
    split_ifs with hkV
    · have : V.filter (· ≤ k) = Iic k := by
        ext v
        simp only [mem_filter, mem_Iic]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rcases lt_or_eq_of_le h with h | rfl
        · exact hb v h
        · exact hkV
      rw [this, Fin.card_Iic]
    · have : V.filter (· ≤ k) = Iio k := by
        ext v
        simp only [mem_filter, mem_Iio]
        refine ⟨fun h => lt_of_le_of_ne h.2 fun he => hkV (he ▸ h.1), fun h => ⟨hb v h, h.le⟩⟩
      rw [this, Fin.card_Iio, add_zero]
  have hsplit : ∀ V : Finset (Fin n),
      (V.filter (· ≤ k)).card + (V.filter (k < ·)).card = V.card := by
    intro V
    rw [← card_filter_add_card_filter_not (s := V) (fun v => v ≤ k)]
    congr 2
    ext v
    simp
  -- a kept set is determined by its high part and by whether it contains `k`
  have hinj : ∀ V ∈ states ord t, ∀ V' ∈ states ord t, (k ∈ V ↔ k ∈ V') →
      V.filter (k < ·) = V'.filter (k < ·) → V = V' := by
    intro V hV V' hV' hk' he
    ext v
    rcases lt_trichotomy v k with h | rfl | h
    · exact ⟨fun _ => (key V' hV').1 v h, fun _ => (key V hV).1 v h⟩
    · exact hk'
    · have := congrArg (v ∈ ·) he
      simpa [h] using this
  set P := (Ioi k).powerset.filter fun T => T.card ≤ k.val ∧ T.card % 2 = k.val % 2
  set Q := (Ioi k).powerset.filter fun T => T.card ≤ k.val + 1 ∧ T.card % 2 = (k.val + 1) % 2
  have hP : ((states ord t).filter fun V => k ∉ V).card ≤ P.card := by
    refine card_le_card_of_injOn (fun V => V.filter (k < ·)) ?_ ?_
    · intro V hV
      rw [coe_filter] at hV
      obtain ⟨hV, hkV⟩ := hV
      have h1 := (key V hV).2.1
      have h2 := hlow V hV
      have h3 := (key V hV).2.2
      have h4 := hsplit V
      rw [ite_eq_right hkV, add_zero] at h2
      obtain ⟨r, hr⟩ := h3
      simp only [P, coe_filter, Set.mem_ofPred_eq, mem_powerset]
      refine ⟨fun v hv => mem_Ioi.mpr (mem_filter.mp hv).2, by omega, by omega⟩
    · intro V hV V' hV' he
      rw [coe_filter] at hV hV'
      exact hinj V hV.1 V' hV'.1 ⟨fun h => absurd h hV.2, fun h => absurd h hV'.2⟩ he
  have hQ : ((states ord t).filter fun V => k ∈ V).card ≤ Q.card := by
    refine card_le_card_of_injOn (fun V => V.filter (k < ·)) ?_ ?_
    · intro V hV
      rw [coe_filter] at hV
      obtain ⟨hV, hkV⟩ := hV
      have h1 := (key V hV).2.1
      have h2 := hlow V hV
      have h3 := (key V hV).2.2
      have h4 := hsplit V
      rw [ite_eq_left hkV] at h2
      obtain ⟨r, hr⟩ := h3
      simp only [Q, coe_filter, Set.mem_ofPred_eq, mem_powerset]
      refine ⟨fun v hv => mem_Ioi.mpr (mem_filter.mp hv).2, by omega, by omega⟩
    · intro V hV V' hV' he
      rw [coe_filter] at hV hV'
      exact hinj V hV.1 V' hV'.1 ⟨fun _ => hV'.2, fun _ => hV.2⟩ he
  have hPD : P.card ≤ D n k := by
    refine (card_powerset_filter_le _ _).trans ?_
    rw [Fin.card_Ioi]
    unfold D
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact Nat.choose_le_choose s (by omega)
    · exact le_rfl
  have hQD : Q.card ≤ D n (k + 1) := by
    refine (card_powerset_filter_le _ _).trans ?_
    rw [Fin.card_Ioi]
    unfold D
    rw [show n - 1 - k.val = n - (k.val + 1) by omega]
  rw [← card_filter_add_card_filter_not (s := states ord t) (fun V => k ∈ V)]
  omega

/-- The width of the row-order program: `max_{k ≤ n} (D n k + D n (k+1))`. -/
def pfWidth (n : ℕ) : ℕ := (range (n + 1)).sup fun k => D n k + D n (k + 1)

lemma le_pfWidth {k : ℕ} (hk : k ≤ n) : D n k + D n (k + 1) ≤ pfWidth n :=
  le_sup (f := fun k => D n k + D n (k + 1)) (mem_range.mpr (by omega))

lemma one_le_pfWidth (n : ℕ) : 1 ≤ pfWidth n := by
  refine le_trans ?_ (le_pfWidth (n := n) (Nat.zero_le n))
  simp [D]

/-- The kept registers in the row order number at most `pfWidth n`. -/
lemma card_states_rowOrder_le (t : Fin (Fintype.card (Edge n) + 1)) :
    (states (rowOrder n) t.val).card ≤ pfWidth n := by
  classical
  rcases Nat.lt_or_ge t.val (Fintype.card (Edge n)) with h | h
  · exact (card_states_row ⟨t.val, h⟩).trans (le_pfWidth (rowOrder n ⟨t.val, h⟩).1.1.isLt.le)
  · -- at the end every vertex is dead, so only the full set is kept
    refine le_trans (card_le_card (t := {univ}) fun V hV => ?_) (by simpa using one_le_pfWidth n)
    rw [mem_singleton]
    refine eq_univ_of_forall fun v => ((mem_states _).mp hV).2 v fun s hs => ?_
    exact absurd s.isLt (by omega)

/-- **Theorem `th:pf`, row order.**  Over every field `F` and for every `n`, the Pfaffian
`Pf_n` is computed by an ROABP on the edge variables of width `pfWidth n =
max_{k ≤ n} (D n k + D n (k+1))` that reads the edges in the row order (lexicographically), with
factors whose entries have degree at most one. -/
theorem exists_roabp_pf_rowOrder (F : Type*) [Field F] (n : ℕ) :
    ∃ H : Roabp F (Edge n) (Fintype.card (Edge n)) (pfWidth n),
      (∀ a b, a < b → toLex (H.order a).1 < toLex (H.order b).1) ∧
      (∀ k i j, (H.M k i j).natDegree ≤ 1) ∧ H.eval = pfPoly F n := by
  obtain ⟨H, hord, hdeg, heval⟩ :=
    exists_roabp_pf_of_order (F := F) (rowOrder n) (pfWidth n) card_states_rowOrder_le
  exact ⟨H, fun a b h => hord ▸ rowOrder_lex a b h, hdeg, heval⟩

end RowOrder

/-! ### The size of the row-order width -/

section Size

/-- If consecutive binomials grow by a factor `≥ 100/82` up to `k`, the partial row sum up to `k`
is at most `100/18` times its last term. -/
lemma geom_sum_choose (m : ℕ) : ∀ k : ℕ, (∀ s, s < k → 100 * (s + 1) ≤ 82 * (m - s)) →
    18 * ∑ t ∈ range (k + 1), m.choose t ≤ 100 * m.choose k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := geom_sum_choose m k fun s hs => h s (by omega)
    have hk := h k (by omega)
    have hpos : 0 < m - k := by omega
    have e := Nat.choose_succ_right_eq m k
    have hstep : 100 * m.choose k ≤ 82 * m.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 100 * m.choose k * (m - k) = 100 * (m.choose (k + 1) * (k + 1)) := by rw [e]; ring
        _ = m.choose (k + 1) * (100 * (k + 1)) := by ring
        _ ≤ m.choose (k + 1) * (82 * (m - k)) := Nat.mul_le_mul_left _ hk
        _ = 82 * m.choose (k + 1) * (m - k) := by ring
    rw [sum_range_succ]
    omega

lemma D_le_sum (n k : ℕ) : D n k ≤ ∑ t ∈ range (k + 1), (n - k).choose t := by
  unfold D
  exact sum_le_sum fun t _ => by split_ifs <;> simp

/-- For `100 k ≤ 31 n`, `18 D n k ≤ 100 binom (n-k) k`. -/
lemma D_le_choose {n k : ℕ} (h : 100 * k ≤ 31 * n) : 18 * D n k ≤ 100 * (n - k).choose k :=
  (Nat.mul_le_mul_left 18 (D_le_sum n k)).trans
    (geom_sum_choose (n - k) k fun s hs => by omega)

/-- `2^m ≤ 400 φⁿ/√n` for `100 m ≤ 69 n`, since `0.69 < log₂ φ`. -/
lemma two_pow_le_phi {n m : ℕ} (hn : 1 ≤ n) (hm : 100 * m ≤ 69 * n) :
    (2 : ℝ) ^ m ≤ 400 * phi ^ n / √n := by
  have hL := logb_phi_bounds.1
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsN : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  set L := Real.logb 2 phi
  have hphi : phi ^ n = (2 : ℝ) ^ (L * n) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) phi_pos,
      Real.rpow_natCast]
  have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((0.69 : ℝ) * n) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((100 * m : ℕ) : ℝ) ≤ ((69 * n : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at this
    linarith
  have hsplit : (2 : ℝ) ^ (L * n) = 2 ^ ((0.69 : ℝ) * n) * 2 ^ ((L - 0.69) * n) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have hgrow : (n : ℝ) ≤ 400 * (2 : ℝ) ^ ((L - 0.69) * n) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hx := Real.add_one_le_exp (Real.log 2 * ((L - 0.69) * n))
    have hl2 := Real.log_two_gt_d9
    have : 0.004 * (n : ℝ) ≤ (L - 0.69) * n := by nlinarith
    nlinarith
  have hsq : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [le_div_iff₀ hsN, hphi, hsplit]
  have hpos : (0 : ℝ) < 2 ^ ((0.69 : ℝ) * n) := by positivity
  calc (2 : ℝ) ^ m * √n ≤ 2 ^ ((0.69 : ℝ) * n) * n := by
        apply mul_le_mul h2m hsq hsN.le hpos.le
    _ ≤ 2 ^ ((0.69 : ℝ) * n) * (400 * (2 : ℝ) ^ ((L - 0.69) * n)) :=
        mul_le_mul_of_nonneg_left hgrow hpos.le
    _ = _ := by ring

/-- Every register count is `O(φⁿ/√n)`: `D n k ≤ 400 φⁿ/√n` for `n ≥ 1`. -/
theorem D_le_phi {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (D n k : ℝ) ≤ 400 * phi ^ n / √n := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsN : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hW : 0 ≤ phi ^ n / √n := div_nonneg (pow_nonneg phi_pos.le n) hsN.le
  rcases le_or_gt (100 * k) (31 * n) with h | h
  · have h1 : ((18 * D n k : ℕ) : ℝ) ≤ ((100 * (n - k).choose k : ℕ) : ℝ) := by
      exact_mod_cast D_le_choose h
    have h2 := choose_sub_le_phi (k := k) hn (by omega)
    push_cast at h1
    rw [mul_div_assoc] at h2 ⊢
    nlinarith
  · have h1 : (D n k : ℝ) ≤ (2 : ℝ) ^ (n - k) := by exact_mod_cast D_le_two_pow n k
    exact h1.trans (two_pow_le_phi hn (by omega))

/-- **The width is `O(φⁿ/√n)`.**  For all `n ≥ 1`, `pfWidth n ≤ 800 φⁿ/√n`. -/
theorem pf_upper_width : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (pfWidth n : ℝ) ≤ C * phi ^ n / √n := by
  refine ⟨800, fun n hn => ?_⟩
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup (range (n + 1)) ⟨0, by simp⟩
    (fun k => D n k + D n (k + 1))
  rw [pfWidth, hk]
  push_cast
  have h1 := D_le_phi hn k
  have h2 := D_le_phi hn (k + 1)
  rw [mul_div_assoc] at h1 h2 ⊢
  linarith

/-- **Theorem `th:pf`, upper bound in (C).**  There is an absolute constant `C` such that over
every field `F` and for every `n ≥ 1`, `Pf_n` is computed by an ROABP on the edge variables,
reading them in the row order, with factors of degree at most one and width at most
`C φⁿ/√n`. -/
theorem exists_roabp_pf_upper : ∃ C : ℝ, ∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n →
    ∃ (w : ℕ) (H : Roabp F (Edge n) (Fintype.card (Edge n)) w),
      (∀ a b, a < b → toLex (H.order a).1 < toLex (H.order b).1) ∧
      (∀ k i j, (H.M k i j).natDegree ≤ 1) ∧ H.eval = pfPoly F n ∧
      (w : ℝ) ≤ C * phi ^ n / √n := by
  obtain ⟨C, hC⟩ := pf_upper_width
  refine ⟨C, fun F _ n hn => ?_⟩
  obtain ⟨H, hlex, hdeg, heval⟩ := exists_roabp_pf_rowOrder F n
  exact ⟨pfWidth n, H, hlex, hdeg, heval, hC n hn⟩

end Size

end DetOrbit
