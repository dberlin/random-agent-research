module
public import Widths
public import Resources

@[expose] public section
namespace Oracle.PH
open Word

/-- Eliminate repetitions caused by quantifying all p-bit strings. -/
theorem gate_mod (pol : Bool) (f : ℕ → Bool) {z n : ℕ} (hz : 0 < z) (hn : z ≤ n) :
    gate pol (fun i => f (i%z)) n = gate pol f z := by
  rw [Bool.eq_iff_iff]
  cases pol with
  | true =>
    rw [gate_or,gate_or]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i%z,Nat.mod_lt i hz,h⟩,
      fun ⟨i,hi,h⟩ => ⟨i,hi.trans_le hn,by simpa [Nat.mod_eq_of_lt hi]⟩⟩
  | false =>
    rw [Seed.all_gate,Seed.all_gate]
    exact ⟨fun h i hi => by simpa [Nat.mod_eq_of_lt hi] using h i (hi.trans_le hn),
      fun h i _ => h _ (Nat.mod_lt i hz)⟩

/-- A genuine tree: one gate of width z, then gates of width w. The
accumulator is the mixed-radix rank of the path so far. -/
def levels (w : ℕ) (last : ℕ → Bool) : ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, rank, _ => last rank
  | k+1, z, rank, pol => gate pol (fun i => levels w last k w (rank*z+i) (!pol)) z

def digits (z w rank : ℕ) (bs : List ℕ) := match bs with
  | [] => rank
  | b::l => l.foldl (fun a c => a*w + c%w) (rank*z+b%z)

theorem digit_cons (z w rank b : ℕ) (bs : List ℕ) :
    digits z w rank (b::bs) = digits w w (rank*z+b%z) bs := by
  cases bs <;> rfl

theorem unroll (p w : ℕ) (f : List ℕ → Bool) (last : ℕ → Bool) (hw : 0 < w) (hwp : w ≤ 2^p)
    (k z rank : ℕ) (pol : Bool) (bs : List ℕ) (hz : 0 < z) (hzp : z ≤ 2^p)
    (he : ∀ tail : List ℕ, tail.length = k → f (bs ++ tail) = last (digits z w rank tail)) :
    blocks p f k pol bs = levels w last k z rank pol := by
  induction k generalizing z rank pol bs with
  | zero => simpa [blocks,levels,digits] using he [] rfl
  | succ k ih =>
    rw [blocks,levels,← gate_mod _ _ hz hzp]
    apply congrArg (fun g => gate pol g (2^p))
    funext i
    apply ih w _ _ _ hw hwp
    intro tail ht
    simpa [digit_cons] using he (i::tail) (by simp [ht])

def bottomRow (k m : ℕ) (A : Tape) (rank : ℕ) :=
  let pol := decide (k%2 = 0)
  gate pol (fun r => if pol then !(A (rank*m+r)) else A (rank*m+r)) m

noncomputable def topWidth (m : ℕ) := ⌊(2:ℝ)^m*Forms.partialLog (2*m)⌋₊
noncomputable def midWidth (m : ℕ) := ⌊(m:ℝ)*2^m*Real.log 2⌋₊

/-- The imported theorem's read-once formula. No padding or reduction
modulo the number of variables occurs here. -/
noncomputable def readOnce (k m : ℕ) (side : Bool) (A : Tape) : Bool :=
  let b := levels (midWidth m) (bottomRow k m A) k (topWidth m) 0 true
  if side then b else !b

theorem exact_top (m : ℕ) : fan m 1 = topWidth m := by
  simp [topWidth,Forms.fan_floor,terms]

theorem gate_ext (pol : Bool) (n : ℕ) {f g : ℕ → Bool} (h : ∀ r < n, f r = g r) :
    gate pol f n = gate pol g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gate,gate,h n (by omega),ih (fun r hr => h r (by omega))]

theorem tree_eq (k t : ℕ) (side : Bool) (hk : 1 ≤ k) (m : ℕ) (hm : m = t/(8*(k+1)))
    (h : 2 ≤ m) (he : fan m m = midWidth m) : tree k t side = readOnce k m side := by
  have hv := fan_range m 1 h (by decide) (by omega)
  have hw := fan_range m m h (by omega) le_rfl
  have ht : 2^(2*m) ≤ 2^(t+2) := by
    have h₁ : 8*(k+1)*m ≤ t := by rw [hm]; exact Nat.mul_div_le ..
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  funext A
  unfold tree readOnce
  simp only [← hm,← he,← exact_top,ite_eq_left h]
  suffices eq : blocks (t+2) (fun bs => gate (decide (k%2 = 0)) (fun r =>
      let y := A (leafRank m bs r % 2^t)
      if decide (k%2 = 0) then !y else y) m) k true [] =
      levels (fan m m) (bottomRow k m A) k (fan m 1) 0 true by rw [eq]
  apply unroll _ _ _ _ hw.1 (hw.2.trans ht) _ _ _ _ _ hv.1 (hv.2.trans ht)
  intro bs hb
  rw [List.nil_append]
  have hr (r : ℕ) (hr : r < m) : leafRank m bs r % 2^t =
      digits (fan m 1) (fan m m) 0 bs * m + r := by
    have hl : leafRank m bs r < 2^t := by
      subst m
      exact leaf_bound k t bs r hb h hr
    rw [Nat.mod_eq_of_lt hl]
    cases bs with
    | nil => simp at hb; omega
    | cons => simp [leafRank,rankWith,digits]
  apply gate_ext
  intro r h'
  simp only [hr r h']

theorem widen {s w d : ℕ} {pol : Bool} {f : Predicate} (h : Shape s d pol f) (hw : s ≤ w) :
    Shape w d pol f := by
  induction d generalizing pol f with
  | zero => exact h
  | succ d ih =>
    obtain ⟨m,hm,g,hg,he⟩ := h
    exact ⟨m,hm.trans hw,g,fun i => ih (hg i),he⟩

/-- A fixed polynomial in t is eventually below 2^(floor(t/d)), with
no computable crossover stage required. -/
theorem power_growth (c d : ℕ) (hd : 0 < d) : Later fun t => 2*((t+2)^c) ≤ 2^(t/d) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2*c+1)
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨(N+2*d+3)*d,fun t ht => ?_⟩
  let n := t/d
  have hn : N+2*d+3 ≤ n := (Nat.le_div_iff_mul_le hd).mpr ht
  have h₁ := hN n (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(2*c+1)),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n),one_mul] at h₁
  have h₂ : n^(2*c+1) ≤ 2^n := by exact_mod_cast h₁
  have h₃ : t < (n+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self n)
  have h₄ : t+2 ≤ n^2 := by nlinarith
  apply le_trans _ h₂
  rw [pow_succ,pow_mul,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h₄ _) (by omega)

/-- Exact external circuit-theoretic statement in exponential-in-m units.
Each competing formula is alternating, has the opposite root and exactly
k+1 layers. All fresh coordinates beyond the tree leaves are allowed.
Bounding fan-in by 2^(2^(m/c)) bounds the gate count by its fixed power. -/
def ReadOnceHardness : Prop := ∀ k, 1 ≤ k → ∀ side : Bool, ∃ c : ℕ, 0 < c ∧
  Later fun m => ∀ n, m*topWidth m*(midWidth m)^(k-1) ≤ n → ∀ f : Predicate,
    Shape (2^(2^(m/c))) (k+1) (!side) f →
      prob n (fun A => f A == readOnce k m side A) ≤ 1/2 + reserve (m/c)

theorem exact_reduction (H : ReadOnceHardness) : OppositeRootBound := by
  intro k hk side e
  obtain ⟨c,hc,N,hN⟩ := H k hk side
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp Forms.exact_inner_width
  let d := 8*(k+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P,hP⟩ := power_growth e (d*c) (by positivity)
  refine ⟨d*c,by positivity,P+(N+M+2)*d,fun t ht n hn f hf => ?_⟩
  let m := t/d
  have hm : N+M+2 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have he : fan m m = midWidth m := hM m (by omega)
  have hs : m*topWidth m*(midWidth m)^(k-1) ≤ n := by
    rw [← exact_top,← he]
    have hv := fan_range m 1 (by omega) (by omega) (by omega)
    have hw := fan_range m m (by omega) (by omega) le_rfl
    have hm' : m ≤ 2^(2*m) := (Nat.lt_two_pow_self (n := m)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine (Nat.mul_le_mul (Nat.mul_le_mul hm' hv.2) (Nat.pow_le_pow_left hw.2 (k-1))).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    have hdt : m*(8*(k+1)) ≤ t := Nat.div_mul_le_self ..
    apply le_trans _ hn
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.sub_le k 1])
  have hg := hP t (by omega)
  have hcap : fanCap ((t+2)^e) ≤ 2^(2^(m/c)) := by
    rw [fanCap,← pow_add,← two_mul,show m/c = t/(d*c) from Nat.div_div_eq_div_mul ..]
    exact Nat.pow_le_pow_right (by decide) hg
  rw [tree_eq k t side hk m rfl (by omega) he,← Nat.div_div_eq_div_mul]
  exact hN m (by omega) n hs f (widen hf hcap)

/-- The same explicit martingale and two fixed verifiers at every level.
These hypotheses are the outstanding analytical inputs, not axioms. -/
theorem immunity_from_circuits (H : ReadOnceHardness) (B : BoundedIndependenceBound) :
    single empty = 1 ∧ Fair single ∧
    (∀ w, 0 < single w ∧ single w ≤ 2^len w ∧
      ∃ z : ℕ, z ≤ 2^(len w + places (len w)) ∧ single w = z / (2:ℚ)^places (len w)) ∧
    (∀ A, ¬ Wins single A → (∀ k, 1 ≤ k → Dual A k) ∧
      (∀ k, 1 ≤ k → level A k true ≠ level A k false) ∧ ¬ collapse A) ∧
    (∀ A, collapse A ∨ level A 1 true = level A 1 false → Wins single A) := by
  obtain ⟨h₀,hf,h⟩ := martingale
  exact ⟨h₀,hf,fun w => ⟨(h w).1,(h w).2.1,output Seed.source w⟩,
    relativizedImmunity (exact_reduction H) B,collapse_success (exact_reduction H) B⟩

#print axioms tree_eq
#print axioms exact_reduction
#print axioms immunity_from_circuits
end Oracle.PH
