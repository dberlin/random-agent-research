module

public import Family
public import AC0Model

@[expose] public section

/-!
The explicit circuit at one scale: site ANDs, group ORs, address selection, three-bit XORs,
two counting trees of fan-in `b` and height `H` on `wd`-bit counters, and a final truth table.
-/

namespace VectorScores

set_option synthInstance.maxSize 4096

/-- The gates: site ANDs, group ORs, selection ANDs, selection ORs, XOR minterms, XOR outputs,
tree counter bits `(tree, height, index, bit)`, tree minterms `(tree, height, index, child counts)`,
final minterms and the output. -/
abbrev Gate (k m b H wd : ℕ) : Type :=
  Site k ⊕ Fin (2 ^ k) ⊕ (Fin 3 × Fin m × Fin (2 ^ k)) ⊕ (Fin 3 × Fin m) ⊕
    (Fin m × (Fin 3 → Bool)) ⊕ Fin m ⊕ (Bool × Fin (H + 1) × Fin (b ^ H) × Fin wd) ⊕
    (Bool × Fin H × Fin (b ^ H) × (Fin b → Fin (2 ^ wd))) ⊕ (Bool × Fin (2 ^ wd)) ⊕ Unit

/-- Decidable equality of gates, assembled by hand (instance search would exceed its size
limit on the nested sum). -/
instance gateDecEq (k m b H wd : ℕ) : DecidableEq (Gate k m b H wd) :=
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
  @instDecidableEqSum _ _ inferInstance inferInstance

section Ctors

variable {k m b H wd : ℕ}

abbrev gSite (s : Site k) : Gate k m b H wd := .inl s
abbrev gGroup (g : Fin (2 ^ k)) : Gate k m b H wd := .inr (.inl g)
abbrev gSelAnd (a : Fin 3 × Fin m × Fin (2 ^ k)) : Gate k m b H wd := .inr (.inr (.inl a))
abbrev gSel (a : Fin 3 × Fin m) : Gate k m b H wd := .inr (.inr (.inr (.inl a)))
abbrev gXorAnd (a : Fin m × (Fin 3 → Bool)) : Gate k m b H wd :=
  .inr (.inr (.inr (.inr (.inl a))))
abbrev gXor (p : Fin m) : Gate k m b H wd := .inr (.inr (.inr (.inr (.inr (.inl p)))))
abbrev gBit (a : Bool × Fin (H + 1) × Fin (b ^ H) × Fin wd) : Gate k m b H wd :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
abbrev gMin (a : Bool × Fin H × Fin (b ^ H) × (Fin b → Fin (2 ^ wd))) : Gate k m b H wd :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
abbrev gFin (a : Bool × Fin (2 ^ wd)) : Gate k m b H wd :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
abbrev gOut : Gate k m b H wd :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))

/-- The `r`-th child index of node `i` (wrapped; only used without wrapping). -/
def chi {n : ℕ} (b : ℕ) (i : Fin n) (r : ℕ) : Fin n := ⟨(b * i + r) % n, Nat.mod_lt _ i.pos⟩

end Ctors

section Defs

variable (k m L m' b H wd : ℕ)

/-- The literal feeding leaf `i` of a tree: an XOR output (tree `false`), an auxiliary input
(tree `true`), or nothing beyond the real range. -/
def leafIns (tag : Bool) (i : Fin (b ^ H)) : Finset ((Var k m L ⊕ Gate k m b H wd) × Bool) :=
  match tag with
  | false => if h : i.val < m then {(Sum.inr (gXor ⟨i, h⟩), true)} else ∅
  | true => if h : i.val < L then {(Sum.inl (Var.aux ⟨i, h⟩), true)} else ∅

def orF : Gate k m b H wd → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr (.inl _)))) => false
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => false
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => false
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))) => true

def levelF : Gate k m b H wd → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => 6 + 2 * a.2.1.val
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => 7 + 2 * a.2.1.val
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => 7 + 2 * H
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))) => 8 + 2 * H

def insF [NeZero b] [NeZero wd] :
    Gate k m b H wd → Finset ((Var k m L ⊕ Gate k m b H wd) × Bool)
  | .inl s => {(Sum.inl (Var.val s), true), (Sum.inl (Var.mask s), true)}
  | .inr (.inl g) => Finset.univ.image fun j : Fin (2 ^ k) => (Sum.inr (gSite (g, j)), true)
  | .inr (.inr (.inl a)) =>
    insert (Sum.inr (gGroup a.2.2), true)
      (Finset.univ.image fun j : Fin k =>
        (Sum.inl (Var.addr a.1 a.2.1 j), (a.2.2 : ℕ).testBit j))
  | .inr (.inr (.inr (.inl a))) =>
    Finset.univ.image fun g : Fin (2 ^ k) => (Sum.inr (gSelAnd (a.1, a.2, g)), true)
  | .inr (.inr (.inr (.inr (.inl a)))) =>
    Finset.univ.image fun w : Fin 3 => (Sum.inr (gSel (w, a.1)), a.2 w)
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) =>
    (Finset.univ.filter fun c : Fin 3 → Bool => ((c 0 ^^ c 1) ^^ c 2) = true).image
      fun c => (Sum.inr (gXorAnd (p, c)), true)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) =>
    Fin.cases (motive := fun _ => Finset ((Var k m L ⊕ Gate k m b H wd) × Bool))
      (if a.2.2.2.val = 0 then leafIns k m L b H wd a.1 a.2.2.1 else ∅)
      (fun j => (Finset.univ.filter fun c : Fin b → Fin (2 ^ wd) =>
          (∑ r, (c r : ℕ)).testBit a.2.2.2 = true).image
        fun c => (Sum.inr (gMin (a.1, j, a.2.2.1, c)), true))
      a.2.1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) =>
    Finset.univ.image fun rt : Fin b × Fin wd =>
      (Sum.inr (gBit (a.1, a.2.1.castSucc, chi b a.2.2.1 rt.1, rt.2)),
        (a.2.2.2 rt.1 : ℕ).testBit rt.2)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) =>
    insert (Sum.inr (gBit (true, Fin.last H, 0, 0)), a.1)
      (Finset.univ.image fun t : Fin wd =>
        (Sum.inr (gBit (false, Fin.last H, 0, t)), (a.2 : ℕ).testBit t))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))) =>
    (Finset.univ.filter fun ac : Bool × Fin (2 ^ wd) =>
        (ac.1 ^^ decide ((ac.2 : ℕ) ≤ m')) = true).image
      fun ac => (Sum.inr (gFin ac), true)

theorem insF_wf [NeZero b] [NeZero wd] (g : Gate k m b H wd)
    (p : (Var k m L ⊕ Gate k m b H wd) × Bool) (hp : p ∈ insF k m L m' b H wd g)
    (g' : Gate k m b H wd) (hg' : p.1 = Sum.inr g') :
    levelF k m b H wd g' < levelF k m b H wd g := by
  rcases g with s | g | a | a | a | q | ⟨tag, j, i, t⟩ | a | a | u
  · simp only [insF, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp at hg'
  · simp only [insF, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    cases hg'
    simp [levelF]
  · simp only [insF, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · cases hg'
      simp [levelF]
    · simp at hg'
  · simp only [insF, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    cases hg'
    simp [levelF]
  · simp only [insF, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    cases hg'
    simp [levelF]
  · simp only [insF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨j, -, rfl⟩ := hp
    cases hg'
    simp [levelF]
  · induction j using Fin.cases with
    | zero =>
      simp only [insF, Fin.cases_zero] at hp
      split at hp
      · cases tag
        · simp only [leafIns] at hp
          split at hp
          · rw [Finset.mem_singleton] at hp
            subst hp
            cases hg'
            simp [levelF]
          · simp at hp
        · simp only [leafIns] at hp
          split at hp
          · rw [Finset.mem_singleton] at hp
            subst hp
            simp at hg'
          · simp at hp
      · simp at hp
    | succ j =>
      simp only [insF, Fin.cases_succ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨c, -, rfl⟩ := hp
      cases hg'
      simp only [levelF, Fin.val_succ]
      omega
  · simp only [insF, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    cases hg'
    simp [levelF]
  · simp only [insF, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · cases hg'
      simp [levelF]
    · cases hg'
      simp [levelF]
  · simp only [insF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨j, -, rfl⟩ := hp
    cases hg'
    simp [levelF]

/-- The circuit at scale `k`. -/
def circ [NeZero b] [NeZero wd] : ACircuit (Var k m L) (Gate k m b H wd) where
  isOr := orF k m b H wd
  ins := insF k m L m' b H wd
  level := levelF k m b H wd
  wf := insF_wf k m L m' b H wd

end Defs

section Sem

variable {k m L m' b H wd : ℕ} [NeZero b] [NeZero wd] (x : Var k m L → Bool)

omit x in
theorem circ_ins (g : Gate k m b H wd) :
    (circ k m L m' b H wd).ins g = insF k m L m' b H wd g := rfl

theorem eval_site (s : Site k) :
    (circ k m L m' b H wd).eval x (gSite s) = (x (.val s) && x (.mask s)) := by
  rw [Bool.eq_iff_iff, ACircuit.eval_and _ _ rfl]
  simp [circ_ins, insF]

theorem eval_group (g : Fin (2 ^ k)) :
    (circ k m L m' b H wd).eval x (gGroup g) = groupOut x g := by
  rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl]
  simp [circ_ins, insF, groupOut, eval_site]

theorem eval_selAnd (w : Fin 3) (p : Fin m) (g : Fin (2 ^ k)) :
    (circ k m L m' b H wd).eval x (gSelAnd (w, p, g)) =
      decide ((∀ j : Fin k, x (.addr w p j) = (g : ℕ).testBit j) ∧ groupOut x g = true) := by
  rw [Bool.eq_iff_iff, ACircuit.eval_and _ _ rfl]
  simp only [circ_ins, insF, Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_univ,
    forall_const, ACircuit.lit_inr, ACircuit.lit_inl, eval_group, beq_iff_eq, decide_eq_true_eq]
  exact and_comm

theorem eval_sel (w : Fin 3) (p : Fin m) :
    (circ k m L m' b H wd).eval x (gSel (w, p)) = selBit x w p := by
  rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl]
  simp [circ_ins, insF, selBit, eval_selAnd]

theorem eval_xorAnd (p : Fin m) (c : Fin 3 → Bool) :
    (circ k m L m' b H wd).eval x (gXorAnd (p, c)) = decide (∀ w, selBit x w p = c w) := by
  rw [Bool.eq_iff_iff, ACircuit.eval_and _ _ rfl]
  simp [circ_ins, insF, eval_sel]

theorem eval_xor (p : Fin m) :
    (circ k m L m' b H wd).eval x (gXor p) = xorBit x p := by
  rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl]
  simp only [circ_ins, insF, Finset.exists_mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    ACircuit.lit_inr, eval_xorAnd, beq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [xorBit, h 0, h 1, h 2]
    exact hc
  · intro h
    exact ⟨fun w => selBit x w p, h, fun _ => rfl⟩

end Sem

section Count

/-- The number of true values of `f` on `[lo, lo + len)`. -/
def cnt (f : ℕ → Bool) (lo len : ℕ) : ℕ := ∑ q ∈ Finset.range len, if f (lo + q) then 1 else 0

theorem cnt_le (f : ℕ → Bool) (lo len : ℕ) : cnt f lo len ≤ len := by
  unfold cnt
  calc _ ≤ ∑ _q ∈ Finset.range len, 1 := Finset.sum_le_sum fun q _ => by split <;> simp
    _ = len := by simp

theorem cnt_mul (f : ℕ → Bool) (lo len r : ℕ) :
    cnt f lo (r * len) = ∑ q ∈ Finset.range r, cnt f (lo + q * len) len := by
  induction r with
  | zero => simp [cnt]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, add_one_mul]
    unfold cnt
    rw [Finset.sum_range_add]
    simp only [add_assoc]

theorem cnt_one (f : ℕ → Bool) (lo : ℕ) : cnt f lo 1 = if f lo then 1 else 0 := by
  unfold cnt
  rw [Finset.sum_range_one, add_zero]

theorem cnt_fin {m n : ℕ} (g : Fin m → Bool) (h : m ≤ n) :
    cnt (fun q => if h : q < m then g ⟨q, h⟩ else false) 0 n =
      (Finset.univ.filter fun a => g a = true).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cnt
  rw [Finset.sum_range_add, Finset.sum_range, Finset.card_filter]
  simp

theorem eq_of_testBit_fin {wd a c : ℕ} (ha : a < 2 ^ wd) (hc : c < 2 ^ wd)
    (h : ∀ t : Fin wd, a.testBit t = c.testBit t) : a = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < wd
  · exact h ⟨i, hi⟩
  · have hle : 2 ^ wd ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hle)]

end Count

section Tree

variable {k m L m' b H wd : ℕ} [NeZero b] [NeZero wd] (x : Var k m L → Bool)

/-- The leaves of the two trees, padded by `false`. -/
def leafN (tag : Bool) (q : ℕ) : Bool :=
  match tag with
  | false => if h : q < m then xorBit x ⟨q, h⟩ else false
  | true => if h : q < L then x (.aux ⟨q, h⟩) else false

theorem eval_leafIns (tag : Bool) (i : Fin (b ^ H)) :
    (∃ p ∈ leafIns k m L b H wd tag i, (circ k m L m' b H wd).lit x p = true) ↔
      leafN x tag i = true := by
  cases tag <;> simp only [leafIns, leafN] <;> split <;> simp [eval_xor]

theorem eval_bit (hn : b ^ H < 2 ^ wd) (tag : Bool) (j : Fin (H + 1)) :
    ∀ i : Fin (b ^ H), i.val < b ^ (H - j.val) → ∀ t : Fin wd,
      (circ k m L m' b H wd).eval x (gBit (tag, j, i, t)) =
        (cnt (leafN x tag) (i * b ^ j.val) (b ^ j.val)).testBit t := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction j using Fin.induction with
  | zero =>
    intro i _ t
    rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl, circ_ins]
    simp only [insF, Fin.cases_zero, Fin.val_zero, pow_zero, mul_one, cnt_one]
    by_cases ht : t.val = 0
    · simp only [ht, ite_true]
      rw [eval_leafIns]
      cases leafN x tag i <;> simp
    · have h1 : ∀ v : Bool, (if v = true then 1 else 0 : ℕ).testBit t = false := by
        intro v
        apply Nat.testBit_lt_two_pow
        calc (if v = true then 1 else 0 : ℕ) ≤ 1 := by split <;> simp
          _ < 2 ^ t.val := Nat.one_lt_two_pow ht
      simp [ht, h1]
  | succ j ih =>
    intro i hi t
    have ih' : ∀ i : Fin (b ^ H), i.val < b ^ (H - j.val) → ∀ t : Fin wd,
        (circ k m L m' b H wd).eval x (gBit (tag, j.castSucc, i, t)) =
          (cnt (leafN x tag) (i * b ^ j.val) (b ^ j.val)).testBit t := ih
    have hi' : i.val < b ^ (H - (j.val + 1)) := hi
    have hjH : j.val < H := j.2
    have hpow : b ^ (H - j.val) = b * b ^ (H - (j.val + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hchild : ∀ r : Fin b, b * i + r < b ^ (H - j.val) := by
      intro r
      rw [hpow]
      calc b * i + r < b * i + b := by have := r.2; omega
        _ = b * (i + 1) := by ring
        _ ≤ b * b ^ (H - (j.val + 1)) := Nat.mul_le_mul_left _ hi'
    have hle : b ^ (H - j.val) ≤ b ^ H := Nat.pow_le_pow_right hb (Nat.sub_le _ _)
    have hchi : ∀ r : Fin b, (chi b i r).val = b * i + r :=
      fun r => Nat.mod_eq_of_lt (lt_of_lt_of_le (hchild r) hle)
    let v : Fin b → ℕ := fun r => cnt (leafN x tag) ((b * i + r) * b ^ j.val) (b ^ j.val)
    have hv : ∀ r, v r < 2 ^ wd := fun r =>
      lt_of_le_of_lt ((cnt_le _ _ _).trans (Nat.pow_le_pow_right hb (le_of_lt hjH))) hn
    have hbit : ∀ (r : Fin b) (t : Fin wd),
        (circ k m L m' b H wd).eval x (gBit (tag, j.castSucc, chi b i r, t)) =
          (v r).testBit t := by
      intro r t
      rw [ih' (chi b i r) (by rw [hchi]; exact hchild r) t, hchi]
    have hmin : ∀ c : Fin b → Fin (2 ^ wd),
        (circ k m L m' b H wd).eval x (gMin (tag, j, i, c)) =
          decide (∀ r, (c r : ℕ) = v r) := by
      intro c
      rw [Bool.eq_iff_iff, ACircuit.eval_and _ _ rfl, circ_ins]
      simp only [insF, Finset.forall_mem_image, Finset.mem_univ, forall_const, ACircuit.lit_inr,
        beq_iff_eq, decide_eq_true_eq, Prod.forall, hbit]
      constructor
      · intro h r
        exact (eq_of_testBit_fin (hv r) (c r).2 fun t => h r t).symm
      · intro h r t
        rw [h r]
    have hsum : cnt (leafN x tag) (i * b ^ (j.val + 1)) (b ^ (j.val + 1)) = ∑ r : Fin b, v r := by
      rw [pow_succ', cnt_mul, Finset.sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      show cnt _ _ _ = cnt _ _ _
      congr 1
      ring
    rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl, circ_ins]
    simp only [insF, Fin.cases_succ, Finset.exists_mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, ACircuit.lit_inr, hmin, beq_true, decide_eq_true_eq, Fin.val_succ]
    rw [hsum]
    constructor
    · rintro ⟨c, hc, h⟩
      have : ∑ r, v r = ∑ r, (c r : ℕ) := Finset.sum_congr rfl fun r _ => (h r).symm
      rw [this]
      exact hc
    · intro h
      exact ⟨fun r => ⟨v r, hv r⟩, h, fun _ => rfl⟩

theorem eval_root (hn : b ^ H < 2 ^ wd) (tag : Bool) (t : Fin wd) :
    (circ k m L m' b H wd).eval x (gBit (tag, Fin.last H, 0, t)) =
      (cnt (leafN x tag) 0 (b ^ H)).testBit t := by
  have := eval_bit (m' := m') x hn tag (Fin.last H) 0 (by simp) t
  simpa using this

omit [NeZero b] in
theorem cnt_xor (hm : m ≤ b ^ H) : cnt (leafN x false) 0 (b ^ H) = xorWeight x :=
  cnt_fin (fun p => xorBit x p) hm

omit [NeZero b] in
theorem cnt_aux (hL : L ≤ b ^ H) :
    cnt (leafN x true) 0 (b ^ H) = (Finset.univ.filter fun a => x (.aux a) = true).card :=
  cnt_fin (fun a => x (.aux a)) hL

theorem eval_fin (hn : b ^ H < 2 ^ wd) (a : Bool) (c : Fin (2 ^ wd)) :
    (circ k m L m' b H wd).eval x (gFin (a, c)) =
      decide (a = (cnt (leafN x true) 0 (b ^ H)).testBit 0 ∧
        (c : ℕ) = cnt (leafN x false) 0 (b ^ H)) := by
  have hX : cnt (leafN x false) 0 (b ^ H) < 2 ^ wd := lt_of_le_of_lt (cnt_le _ _ _) hn
  have h0 : ((0 : Fin wd) : ℕ) = 0 := by simp
  rw [Bool.eq_iff_iff, ACircuit.eval_and _ _ rfl, circ_ins]
  simp only [insF, Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_univ,
    forall_const, ACircuit.lit_inr, beq_iff_eq, eval_root x hn, decide_eq_true_eq, h0]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, (eq_of_testBit_fin hX c.2 h2).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun t => by rw [h2]⟩

theorem eval_out (hn : b ^ H < 2 ^ wd) :
    (circ k m L m' b H wd).eval x gOut =
      ((cnt (leafN x true) 0 (b ^ H)).testBit 0 ^^
        decide (cnt (leafN x false) 0 (b ^ H) ≤ m')) := by
  have hX : cnt (leafN x false) 0 (b ^ H) < 2 ^ wd := lt_of_le_of_lt (cnt_le _ _ _) hn
  rw [Bool.eq_iff_iff, ACircuit.eval_or _ _ rfl, circ_ins]
  simp only [insF, Finset.exists_mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    ACircuit.lit_inr, eval_fin x hn, beq_true, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, c, hacc, rfl, hc⟩
    rw [← hc]
    exact hacc
  · intro h
    exact ⟨_, ⟨_, hX⟩, h, rfl, rfl⟩

/-- Correctness of the circuit at one scale. -/
theorem circ_correct (hm : m ≤ b ^ H) (hL : L ≤ b ^ H) (hn : b ^ H < 2 ^ wd) :
    (circ k m L m' b H wd).eval x gOut = (auxParity x ^^ decide (xorWeight x ≤ m')) := by
  rw [eval_out x hn, cnt_xor x hm, cnt_aux x hL, Nat.testBit_zero]
  rfl

theorem circ_level_lt (g : Gate k m b H wd) : (circ k m L m' b H wd).level g < 9 + 2 * H := by
  show levelF k m b H wd g < 9 + 2 * H
  rcases g with s | g | a | a | a | q | a | a | a | u <;> simp only [levelF]
  all_goals omega

end Tree

section Wires

variable (k m L m' b H wd : ℕ) [NeZero b] [NeZero wd]

theorem sum_le_of_le {α : Type} [Fintype α] (f : α → ℕ) (B : ℕ) (h : ∀ a, f a ≤ B) :
    ∑ a, f a ≤ Fintype.card α * B := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f B fun a _ => h a

/-- A bound for the number of wires of `circ`, one summand per kind of gate. -/
def wireBound : ℕ :=
  2 ^ k * 2 ^ k * 2 + (2 ^ k * 2 ^ k + (3 * (m * 2 ^ k) * (k + 1) + (3 * m * 2 ^ k +
    (m * 2 ^ 3 * 3 + (m * 2 ^ 3 + (2 * ((H + 1) * (b ^ H * wd)) * ((2 ^ wd) ^ b + 1) +
      (2 * (H * (b ^ H * (2 ^ wd) ^ b)) * (b * wd) + (2 * 2 ^ wd * (wd + 1) + 2 * 2 ^ wd))))))))

theorem circ_wires : (circ k m L m' b H wd).wires ≤ wireBound k m b H wd := by
  unfold ACircuit.wires wireBound
  simp only [Fintype.sum_sum_type, circ_ins]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_
    (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_))))))))
  · refine (sum_le_of_le _ 2 fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_le_two
  · refine (sum_le_of_le _ (2 ^ k) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans_eq (by simp)
  · refine (sum_le_of_le _ (k + 1) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans_eq (by simp)))
  · refine (sum_le_of_le _ (2 ^ k) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans_eq (by simp)
  · refine (sum_le_of_le _ 3 fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans_eq (by simp)
  · refine (sum_le_of_le _ (2 ^ 3) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp))
  · refine (sum_le_of_le _ ((2 ^ wd) ^ b + 1) fun s => ?_).trans_eq (by simp)
    obtain ⟨tag, j, i, t⟩ := s
    induction j using Fin.cases with
    | zero =>
      simp only [insF, Fin.cases_zero]
      refine le_trans ?_ (Nat.le_add_left _ _)
      split
      · cases tag <;> simp only [leafIns] <;> split <;> simp
      · simp
    | succ j =>
      simp only [insF, Fin.cases_succ]
      exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  · refine (sum_le_of_le _ (b * wd) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans_eq (by simp)
  · refine (sum_le_of_le _ (wd + 1) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans_eq (by simp)))
  · refine (sum_le_of_le _ (2 * 2 ^ wd) fun s => ?_).trans_eq (by simp)
    simp only [insF]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp))

end Wires

end VectorScores
