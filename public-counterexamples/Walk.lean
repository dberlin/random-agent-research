module
public import Transfer
@[expose] public section

/-! A concentration proof for the independent walks. Prefixes are stored in
reverse order. The ideal branch never has to be computed by an algorithm. -/
namespace Public
abbrev Prefix := List Bool
abbrev Policy := Prefix → Law Bool

def walk (C : Policy) : ℕ → Law Prefix
  | 0 => Law.pure []
  | i+1 => (walk C i).bind fun p => (C p).map fun b => b :: p

theorem step_mass (C : Policy) (i : ℕ) (p : Prefix) (b : Bool) :
    (C p).mass b * (walk C i).mass p ≤ (walk C (i+1)).mass (b::p) := by
  let f := fun q : Prefix => (C q).avg (fun a => if a::q = b::p then (1 : ℚ) else 0)
  have h := (walk C i).charge p (f := f) (fun q => (C q).nonneg (by intro a; split <;> norm_num))
  have hp : f p = (C p).mass b := by simp [f,Law.mass]
  rw [hp] at h
  exact h

inductive Probe | same | left | right | look

def origin (p : Prefix) : Probe → Prefix
  | .look => false :: p
  | _ => p

def branch : Probe → Option Bool
  | .left => some false
  | .right => some true
  | _ => none

def dest (p : Prefix) : Probe → Prefix
  | .left | .look => false :: p
  | .right => true :: p
  | .same => p

/-- One length. `d` is the input cap and `e` the circuit cap. The tail
premise is a bound on a random tape table, independent of all prefixes.
`clock` samples a walk depth; a dyadic implementation may oversample zero. -/
structure Stage where
  k : ℕ
  depth : ℕ
  d : ℚ
  e : ℚ
  γ : ℚ
  err : ℚ
  width : ℚ
  k1 : 1 ≤ (k : ℚ)
  γ0 : 0 < γ
  small : γ ≤ e/4
  err0 : 0 ≤ err
  accumulated : depth * err ≤ 1/2
  reply : Prefix → Law Reply
  tail : ∀ p, k * (reply p).avg (accident d) ≤ γ/8
  edge : ∀ p a, Edge (reply (origin p a)) (branch a) k (value (reply (dest p a)))
  choose : Policy
  high : ∀ p, e/2 < value (reply (false::p)) → 1-err ≤ (choose p).mass false
  low : ∀ p, value (reply (false::p)) < γ → 1-err ≤ (choose p).mass true
  clock : Law ℕ
  width0 : 0 < width
  cover : ∀ i, i < depth → 1 ≤ width * clock.mass i
  leaf : Prefix → Score
  valid : Prefix → Prop
  sound : ∀ p : Prefix, p.length = depth → 0 < value (reply p) → valid p
  fixed : ∀ p : Prefix, p.length = depth → d < (leaf p).s →
    value (reply p) ≤ (reply p).avg (accident d)
  recover : ∀ p : Prefix, p.length = depth → valid p →
    (walk choose depth).mass p ≤ (leaf p).h

namespace Stage
variable (T : Stage)

def pool (A : Prefix → Law Score) := T.clock.bind fun i => (walk T.choose i).bind A

def src (a : Probe) (p : Prefix) := (T.reply (origin p a)).map Reply.score

def dst (a : Probe) (p : Prefix) := (T.edge p a).profile

def output := (walk T.choose T.depth).map T.leaf

def Quiet : Prop := (∀ a, T.width * T.k * risk T.d (T.pool (T.src a)) ≤ T.γ/16) ∧
  (∀ a, T.width * T.k * risk T.e (T.pool (T.dst a)) ≤ T.γ/16) ∧ risk T.d T.output < 1/4

theorem localize {A : Prefix → Law Score} {d : ℚ}
    (budget : T.width * T.k * risk d (T.pool A) ≤ T.γ/16)
    {i : ℕ} (hi : i < T.depth) {p : Prefix} (hp : 1/2 ≤ (walk T.choose i).mass p) :
    T.k * risk d (A p) ≤ T.γ/8 := by
  let g := fun j => (walk T.choose j).avg fun q => risk d (A q)
  have gn : ∀ j, 0 ≤ g j := fun j => (walk T.choose j).nonneg (fun q => risk_nn d (A q))
  have hc := T.clock.charge i gn
  have hw : g i ≤ T.width * T.clock.avg g := by
    linarith only [mul_le_mul_of_nonneg_left hc T.width0.le,
      mul_le_mul_of_nonneg_left (T.cover i hi) (gn i)]
  have hn := (walk T.choose i).charge p (fun q => risk_nn d (A q))
  have hl : risk d (A p) ≤ 2 * (T.width * T.clock.avg g) := by
    change _ ≤ g i at hn
    linarith only [hn,hw,mul_le_mul_of_nonneg_left hp (risk_nn d (A p))]
  change T.width * T.k * T.clock.avg g ≤ _ at budget
  linarith only [budget,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℚ) T.k)]

theorem promote (Q : T.Quiet) {i : ℕ} (hi : i < T.depth) {p : Prefix}
    (hp : 1/2 ≤ (walk T.choose i).mass p) (a : Probe)
    (h : T.γ ≤ (T.reply (origin p a)).avg (mask (branch a))) :
    T.e/2 < value (T.reply (dest p a)) := by
  exact (T.edge p a).gap T.k1 (by linarith [T.small,T.γ0]) T.γ0
    (T.localize (Q.1 a) hi hp) (T.tail _) (T.localize (Q.2.1 a) hi hp) h

theorem advance (Q : T.Quiet) {i : ℕ} (hi : i < T.depth) {p : Prefix}
    (hp : 1/2 ≤ (walk T.choose i).mass p) (live : T.γ ≤ value (T.reply p)) :
    ∃ b, 1-T.err ≤ (T.choose p).mass b ∧ T.γ ≤ value (T.reply (b::p)) := by
  by_cases h : T.γ ≤ value (T.reply (false::p))
  · exact ⟨false,T.high p (T.promote Q hi hp .look h),h⟩
  have g := T.γ0
  have se := T.small
  have ht : T.e/2 < value (T.reply p) := T.promote Q hi hp .same live
  have hz : (T.reply p).avg (mask (some false)) < T.γ := by
    by_contra! hh
    have high : T.e/2 < value (T.reply (false::p)) := T.promote Q hi hp .left hh
    linarith
  have ho : T.γ ≤ (T.reply p).avg (mask (some true)) := by
    linarith [split_bits (T.reply p)]
  have high : T.e/2 < value (T.reply (true::p)) := T.promote Q hi hp .right ho
  exact ⟨true,T.low p (lt_of_not_ge h),by linarith⟩

theorem half {i : ℕ} (hi : i ≤ T.depth) : 1/2 ≤ 1 - i*T.err := by
  have c : (i : ℚ) ≤ T.depth := by exact_mod_cast hi
  linarith only [T.accumulated,mul_le_mul_of_nonneg_right c T.err0]

theorem concentrate (Q : T.Quiet) (live : T.γ ≤ value (T.reply []))
    (i : ℕ) (hi : i ≤ T.depth) : ∃ p : Prefix, p.length = i ∧
      1-i*T.err ≤ (walk T.choose i).mass p ∧ T.γ ≤ value (T.reply p) := by
  induction i with
  | zero => exact ⟨[],rfl,by simp [walk, Law.mass, Law.pure], live⟩
  | succ i ih =>
    obtain ⟨p, plen, m, h⟩ := ih (by omega)
    obtain ⟨b,hb,ht⟩ := T.advance Q hi ((T.half (by omega)).trans m) h
    refine ⟨b::p,by simp [plen],?_,ht⟩
    apply le_trans _ (step_mass T.choose i p b)
    have h0 : 0 ≤ 1-T.err := by linarith [T.half (i := 1) (by omega)]
    have hm : 0 ≤ (walk T.choose i).mass p := by linarith [T.half (i := i) (by omega)]
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left m h0, mul_le_mul_of_nonneg_right hb hm,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) i) (sq_nonneg T.err)]

/-- A second, independent walk recovers the canonical leaf with at least the
same atom mass. Exposing the square of that mass contradicts quietness. -/
theorem root (Q : T.Quiet) : value (T.reply []) < T.γ := by
  by_contra! live
  obtain ⟨p,plen,m,h⟩ := T.concentrate Q live T.depth le_rfl
  have hm := (T.half le_rfl).trans m
  have hv := T.sound p plen (T.γ0.trans_le h)
  have hs : (T.leaf p).s ≤ T.d := by
    by_contra! bad
    have ht := h.trans (T.fixed p plen bad)
    linarith only [T.tail p, T.γ0, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) T.k),
      mul_le_mul_of_nonneg_right T.k1 T.γ0.le]
  have he : 1/2 ≤ exposed T.d (T.leaf p) := by
    simpa [exposed,hs] using hm.trans (T.recover p plen hv)
  have charged := (walk T.choose T.depth).charge p (fun q => exposed_nn T.d (T.leaf q))
  change _ ≤ risk T.d T.output at charged
  linarith only [Q.2.2,charged,mul_le_mul he hm (by norm_num) (by linarith)]
end Stage

#print axioms Stage.root
end Public
