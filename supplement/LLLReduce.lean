import LLLPass

/-! Exact LLL, δ=3/4. The input basis is in columns. Internally `b` contains
integer row combinations and `μ,B` the triangular Gram data. Materializing
all updates is essential: repeated lookup through unevaluated Schur complements
or row updates can otherwise recompute a whole tree of entries. -/

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Matrix Finset

variable {d : ℕ}
abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev State (d : ℕ) := Data d ℚ

def tab {α : Type} (f : Fin d → α) : Fin d → α :=
  let a := Vector.ofFn f
  fun i => a[i]

def dense {α : Type} (A : Matrix (Fin d) (Fin d) α) : Matrix (Fin d) (Fin d) α :=
  Matrix.of (tab (fun i => tab (A i)))

def store (s : State d) : State d := ⟨dense s.b, dense s.μ, tab s.B⟩

@[simp] theorem tab_eq {α : Type} (f : Fin d → α) : tab f = f := by funext i; simp [tab]
@[simp] theorem dense_eq {α : Type} (A : Matrix (Fin d) (Fin d) α) : dense A = A := by
  ext; simp [dense]
@[simp] theorem store_eq (s : State d) : store s = s := by simp [store]

def gram (A : Mat d) : QMat d := dense ((Aᵀ * A).map (Int.castRingHom ℚ))

def pivots (G : QMat d) : ℕ → QMat d
  | 0 => G
  | m+1 =>
    let H := pivots G m
    if h : m < d then dense (pivotOn H ⟨m,h⟩) else H

theorem pivots_eq (G : QMat d) {m} (hm : m ≤ d) : pivots G m = pivoted G m := by
  induction m with
  | zero => simp [pivots]
  | succ m ih =>
    rw [pivots, dite_eq_left (show m < d from hm), dense_eq, ih (by omega)]
    exact pivotOn_pivoted G ⟨m,hm⟩

def init (G : QMat d) : State d :=
  let H := pivots G d
  store ⟨1, 1 + of (fun a b => if b < a then H a b / H b b else 0), fun a => H a a⟩

theorem init_eq (G : QMat d) : init G = start G := by
  have e : (fun a b => if b < a then pivoted G d a b / pivoted G d b b else 0) = gsMu G :=
    funext fun a => funext fun b => (gsMu_eq_pivoted G b.isLt.le).symm
  rw [init, store_eq, pivots_eq G le_rfl, e]
  exact congrArg (Data.mk 1 (1 + of (gsMu G))) (funext fun i => pivoted_diag G i.isLt.le)

def sweep (s : State d) (k : Fin d) (v : List (Fin d)) :=
  v.foldl (fun t j => store (t.reduce k j)) s

theorem sweep_eq (s : State d) (k : Fin d) (v : List (Fin d)) : sweep s k v = s.sweep k v := by
  simp [sweep, Data.sweep]

/-- One pass and the number of dense state rewrites it executes. -/
def step (s : State d) (i : ℕ) (hi : i < d) : (State d × ℕ) × ℕ :=
  match i with
  | 0 => ((s, 1), 0)
  | j+1 =>
    let k : Fin d := ⟨j+1, hi⟩
    let p : Fin d := ⟨j, by omega⟩
    let t := store (s.reduce k p)
    if t.Short p k then ((store (t.exchange p k), j), 2)
    else
      let v := below d j
      ((sweep t k v, j+2), 1 + v.length)

theorem step_spec (s : State d) {i : ℕ} (hi : i < d) :
    Pass (s,i) (step s i hi).1 ∧ (step s i hi).2 ≤ d + 1 := by
  cases i with
  | zero => exact ⟨.first hi, Nat.zero_le _⟩
  | succ j =>
    let k : Fin d := ⟨j+1,hi⟩
    let p : Fin d := ⟨j, by omega⟩
    simp only [step, store_eq, sweep_eq]
    split
    next h => exact ⟨Pass.one (p := p) (k := k) rfl h, by dsimp; omega⟩
    next h =>
      refine ⟨Pass.two (p := p) (k := k) rfl h, ?_⟩
      simp only [below, List.length_reverse, List.length_take, List.length_finRange]; omega

/-- Stop on the first terminal state. Fuel and rewrite counts are separate:
a zero-index pass does no row work but consumes fuel. -/
def loop : ℕ → State d × ℕ → (State d × ℕ) × ℕ
  | 0, x => (x, 0)
  | n+1, x =>
    if h : x.2 < d then
      let y := step x.1 x.2 h
      let z := loop n y.1
      (z.1, y.2 + z.2)
    else (x, 0)

variable {G : QMat d} {C : ℚ}

theorem loop_spec (hg : Integral G C) (n : ℕ) (x : State d × ℕ) (hx : Reached G x)
    (hsize : Sized G C x) (hn : passesLeft G 1 x ≤ n) :
    Reached G (loop n x).1 ∧ Sized G C (loop n x).1 ∧ d ≤ (loop n x).1.2 ∧
    (loop n x).2 ≤ n * (d + 1) := by
  induction n generalizing x with
  | zero =>
    simp only [passesLeft] at hn
    exact ⟨hx, hsize, by simp only [loop]; omega, Nat.zero_le _⟩
  | succ n ih =>
    rw [loop]
    split
    next h =>
      obtain ⟨pass, cost⟩ := step_spec x.1 h
      have v := hg.valid hx.occurs
      have dec : passesLeft G 1 (step x.1 x.2 h).1 < passesLeft G 1 x :=
        pass.passesLeft_lt v (by norm_num : (0:ℚ) < 1) (hg.one_le_pot v)
      obtain ⟨r, z, done, c⟩ := ih _ (hx.pass hg.posDef pass)
        (hg.sized pass hx.occurs hx.situation hsize) (by omega)
      exact ⟨r, z, done, by dsimp only; rw [Nat.succ_mul]; omega⟩
    next h => exact ⟨hx, hsize, le_of_not_gt h, Nat.zero_le _⟩

def bits (A : Mat d) := univ.sup fun i => univ.sup fun j => (A i j).natAbs.size

def beta (d b : ℕ) := d + 2*b

def fuel (d b : ℕ) := 2 * (3 * (beta d b * d * d) + 1) + d

theorem entry (A : Mat d) (i j : Fin d) : (A i j).natAbs ≤ 2 ^ bits A := by
  exact (Nat.size_le.mp (le_trans (le_sup (f := fun j => (A i j).natAbs.size) (mem_univ j))
    (le_sup (f := fun i => univ.sup fun j => (A i j).natAbs.size) (mem_univ i)))).le

theorem gram_bits (A : Mat d) (i j : Fin d) : ((Aᵀ * A) i j).natAbs ≤ 2 ^ beta d (bits A) := by
  rw [mul_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, 2 ^ bits A * 2 ^ bits A := sum_le_sum fun k _ => by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (entry A k i) (entry A k j)
    _ = d * (2 ^ bits A * 2 ^ bits A) := by simp
    _ ≤ _ := by
      rw [beta, two_mul, pow_add, pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem gram_int (A : Mat d) (ha : A.det ≠ 0) : Integral (gram A) (2 ^ beta d (bits A)) := by
  rw [gram, dense_eq]
  refine ⟨?_, ⟨_, rfl⟩, ?_, one_le_pow₀ (by norm_num)⟩
  · let B := A.map (Int.castRingHom ℚ)
    have hb : B.det ≠ 0 := by
      rw [show B.det = (A.det : ℚ) from (Int.cast_det _).symm]
      exact_mod_cast ha
    rw [Matrix.map_mul, transpose_map, ← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self B (mulVec_injective_of_det_ne_zero hb)
  · intro i
    change (((Aᵀ * A) i i : ℤ) : ℚ) ≤ _
    have h : (Aᵀ * A) i i ≤ (2:ℤ) ^ beta d (bits A) := by
      exact Int.le_natAbs.trans (by exact_mod_cast gram_bits A i i)
    exact_mod_cast h

def reduce (A : Mat d) :=
  let a := dense A
  loop (fuel d (bits a)) (init (gram a), 1)

theorem reduce_spec (A : Mat d) (ha : A.det ≠ 0) :
    let x := (reduce A).1
    Reached (gram A) x ∧ Sized (gram A) (2 ^ beta d (bits A)) x ∧ d ≤ x.2 ∧
      (reduce A).2 ≤ fuel d (bits A) * (d+1) := by
  have hg := gram_int A ha
  simp only [reduce, dense_eq, init_eq]
  exact loop_spec hg _ _ reached_start hg.sized_start (hg.passesLeft_start le_rfl)

theorem reduced (A : Mat d) (ha : A.det ≠ 0) :
    IsUnit (reduce A).1.1.b.det ∧ IsLLL (rowsGram (gram A) (reduce A).1.1.b) := by
  obtain ⟨hx, _, done, _⟩ := reduce_spec A ha
  have v := (gram_int A ha).valid hx.occurs
  exact ⟨v.unit, hx.situation.isLLL v done⟩

theorem norm_eq (A U : Mat d) (i : Fin d) :
    rowsGram (gram A) U i i = ((∑ j, (A.mulVec (U i) j).natAbs ^ 2 : ℕ) : ℚ) := by
  have e : U * (Aᵀ * A) * Uᵀ = (A * Uᵀ)ᵀ * (A * Uᵀ) := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [gram, dense_eq, rowsGram_intCast, e, Matrix.map_apply, Int.coe_castRingHom, mul_apply]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  let x := A.mulVec (U i) j
  change (x : ℚ) * (x : ℚ) = (x.natAbs : ℚ) ^ 2
  rw [← sq, ← Int.cast_pow, ← Int.natAbs_sq]
  norm_cast

def first (A : Mat d) (hd : 0 < d) : Vec d :=
  let a := dense A
  tab (a.mulVec ((reduce a).1.1.b ⟨0,hd⟩))

theorem first_spec (A : Mat d) (hd : 0 < d) (ha : A.det ≠ 0) :
    let v := first A hd
    v ≠ 0 ∧ (∃ z, A.mulVec z = v) ∧
      (∑ i, (v i).natAbs ^ 2) ^ d ≤ 2 ^ (d * (d - 1) / 2) * A.det.natAbs ^ 2 := by
  obtain _ | n := d
  · omega
  have hx := (reduce_spec A ha).1
  have v := (gram_int A ha).valid hx.occurs
  let U := (reduce A).1.1.b
  have e : (gram A).det = ((A.det.natAbs ^ 2 : ℕ) : ℚ) := by
    rw [gram, dense_eq, show ((Aᵀ * A).map (Int.castRingHom ℚ)).det = (((Aᵀ * A).det : ℤ) : ℚ)
      from (Int.cast_det _).symm, det_mul, det_transpose, ← sq, ← Int.natAbs_sq]
    norm_cast
  have h := (reduced A ha).2.first_pow_le v.posDef
  have hp : 0 < rowsGram (gram A) U 0 0 := v.posDef.diag_pos
  rw [norm_eq] at hp
  rw [norm_eq, det_rowsGram v.unit, e] at h
  simp only [first, dense_eq, tab_eq]
  refine ⟨?_, ⟨_, rfl⟩, ?_⟩
  · change A.mulVec (U 0) ≠ 0
    intro hz
    simp [hz] at hp
  · simp only [Nat.add_sub_cancel]
    exact_mod_cast h

/-- The Cauchy loss leaves enough slack even for odd dimensions. -/
theorem all_dims {D : ℕ} {v : Vec d} (hd : 0 < d)
    (h : (∑ i, (v i).natAbs ^ 2) ^ d ≤ 2 ^ (d * (d - 1) / 2) * D ^ 2) :
    mass v ^ d ≤ allowance d D := by
  by_cases he : d / 2 * 2 = d
  · exact allowance_of_lll he h
  have hs : mass v ^ 2 ≤ d * ∑ i, (v i).natAbs ^ 2 := by
    simpa [mass] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1 : ℕ))
      (fun i => (v i).natAbs)
  have slack : 2 ^ (d * (d-1) / 2) ≤ d ^ d * (2 ^ ((d/2)^2))^2 := by
    by_cases ho : d = 1
    · subst d; decide
    have e : d * (d-1) = (d/2)^2 * 4 + d/2 * 2 := by
      have h1 : d = d/2*2+1 := by omega
      have h2 : d-1 = d/2*2 := by omega
      rw [h2]; conv_lhs => lhs; rw [h1]
      ring
    rw [← pow_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ d by omega) d))
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
  refine (Nat.pow_le_pow_left hs d).trans ?_
  rw [mul_pow, allowance, mul_pow, mul_pow, sq (d^d)]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ slack)).trans ?_
  exact le_of_eq (by ring)

def reducer : Reducer where
  run A _ hd _ _ := first A hd
  spec A D hd hD ha := by
    obtain ⟨hn, hm, hs⟩ := first_spec A hd (by rw [ha]; omega)
    rw [ha, Int.natAbs_natCast] at hs
    exact ⟨hn, hm, all_dims hd hs⟩

end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.loop_spec
#print axioms NoisyRecovery.LLL.reduce_spec
#print axioms NoisyRecovery.LLL.reduced
#print axioms NoisyRecovery.LLL.first_spec
#print axioms NoisyRecovery.LLL.reducer
