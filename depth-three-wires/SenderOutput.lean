import SenderPretest

/-! A single distinguished residue at the output, one pretest layer above
the split. The column message encodes a whole subset of labels, not just a
single label. Its decoding uses only addition in `ZMod m`. -/
namespace DepthThree.Sender.Output
open Finset Nested Pretest Placement Classical
noncomputable section

variable {V X : Type*} {S : V → Type*} {W m : ℕ}

/-- The last two layers. Each wire occurrence has its own unary map.
`offset` includes subtraction of the distinguished residue. -/
structure Modular (V : Type*) (W m : ℕ) (S : V → Type*) where
  src : Fin W → V
  incoming : V → Finset (Fin W)
  bias : ∀ v, S v
  pin : ∀ v, ∀ e, S (src e) → S v
  taps : Finset (Fin W)
  vote : ∀ e, S (src e) → ZMod m
  offset : ZMod m
  negate : Bool

def Row (T : X → X → ∀ v, S v) (v : V) := ∀ x y, T x y v = T x x v

def OneSided (T : X → X → ∀ v, S v) :=
  ∀ v, Row T v ∨ ∀ x y, T x y v = T y y v

/-- Capacity of any residue message, without linearity or a field hypothesis. -/
theorem binary_capacity {I : Type*} [Fintype X] [Fintype I] (hm : 2 ≤ m)
    (dim : Fintype.card I ≤ 1 + m * W) {enc : (X → Bool) → I → ZMod m}
    (inj : Function.Injective enc) : 2 ^ Fintype.card X ≤ m ^ (1 + m * W) := by
  let : NeZero m := ⟨by omega⟩
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_bool,ZMod.card] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) dim)

namespace Modular
variable (C : Modular V W m S) [∀ v, CommMonoid (S v)]

def state (z : ∀ v, S v) (v : V) :=
  C.bias v * ∏ e ∈ C.incoming v, C.pin v e (z (C.src e))

def score (z : ∀ v, S v) :=
  C.offset + ∑ e : C.taps, C.vote e (C.state z (C.src e))

def out (z : ∀ v, S v) := xor C.negate (decide (C.score z ≠ 0))

variable (T : X → X → ∀ v, S v)

def left (v : V) (x : X) :=
  C.bias v * ∏ e ∈ C.incoming v with Row T (C.src e), C.pin v e (T x x (C.src e))

def right (v : V) (y : X) :=
  ∏ e ∈ C.incoming v with ¬Row T (C.src e), C.pin v e (T y y (C.src e))

/-- Classify sources, not occurrences. Constants are put on the row side. -/
theorem split (one : OneSided T) (x y : X) (v : V) :
    C.state (T x y) v = C.left T v x * C.right T v y := by
  unfold state left right
  rw [mul_assoc, ← prod_filter_mul_prod_filter_not (C.incoming v) (fun e => Row T (C.src e))]
  refine congrArg (C.bias v * ·) (congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun e he => congrArg (C.pin v e) ?_
    exact (mem_filter.mp he).2 x y
  · refine prod_congr rfl fun e he => congrArg (C.pin v e) ?_
    exact ((one _).resolve_left (mem_filter.mp he).2) x y

/-- One coordinate for the offset and one for every possible partial
state at each output wire, including repeated uses of the same gate. -/
abbrev Coord := Option (Σ e : C.taps, S (C.src e))

def column (y : X) : C.Coord → ZMod m
  | none => C.offset
  | some ⟨e,r⟩ => C.vote e (r * C.right T (C.src e) y)

def read (x : X) (z : C.Coord → ZMod m) :=
  z none + ∑ e : C.taps, z (some ⟨e,C.left T (C.src e) x⟩)

variable [Fintype X]

def encode (b : X → Bool) (i : C.Coord) :=
  ∑ y, if b y then C.column T y i else 0

lemma read_encode (one : OneSided T) (b : X → Bool) (x : X) :
    C.read T x (C.encode T b) = ∑ y, if b y then C.score (T x y) else 0 := by
  unfold read encode
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  cases hb : b y <;> simp [column,score,C.split T one]

/-- To recover a bit, test zero versus the diagonal entry. No diagonal
entry is cancelled or inverted, even when the modulus is composite. -/
theorem encode_injective (one : OneSided T)
    (diag : ∀ x y, C.score (T x y) ≠ 0 ↔ x = y) :
    Function.Injective (C.encode T) := by
  have bit (b : X → Bool) (x : X) :
      C.read T x (C.encode T b) ≠ 0 ↔ b x = true := by
    rw [C.read_encode T one, sum_eq_single x]
    · cases hb : b x <;> simp [diag]
    · intro y _ ne
      have zero := not_not.mp (mt (diag x y).mp ne.symm)
      simp [zero]
    · simp
  intro b c eq
  funext x
  have h := bit b x
  rw [eq,bit c x] at h
  exact Bool.eq_iff_iff.mpr h.symm

variable [∀ v, Fintype (S v)]

omit [∀ v, CommMonoid (S v)] in
theorem dimension (small : ∀ v, Fintype.card (S v) ≤ m) :
    Fintype.card C.Coord ≤ 1 + m * W := by
  unfold Coord
  rw [Fintype.card_option,Fintype.card_sigma,add_comm]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _e : C.taps, m := sum_le_sum fun e _ => small _
    _ = m * C.taps.card := by simp [mul_comm]
    _ ≤ m * W := Nat.mul_le_mul_left _ (by simpa using card_le_univ C.taps)

/-- There are `2^|X|` binary vectors but at most `m^(1+mW)` messages. -/
theorem binary_bound (hm : 2 ≤ m) (small : ∀ v, Fintype.card (S v) ≤ m)
    (one : OneSided T) (diag : ∀ x y, C.score (T x y) ≠ 0 ↔ x = y) :
    2 ^ Fintype.card X ≤ m ^ (1 + m * W) :=
  binary_capacity hm (C.dimension small) (C.encode_injective T one diag)

end Modular

/-- Exact (unrounded) bit bound, including non-prime-power moduli. -/
theorem log_bound {D : ℕ} (h : 2 ^ D ≤ m ^ (1 + m * W)) :
    (D : ℝ) ≤ (1 + (m : ℝ) * W) * Real.logb 2 m := by
  have r : (2 : ℝ)^D ≤ (m : ℝ)^(1 + m * W) := by exact_mod_cast h
  have le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) r
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at le
  simpa using le

private theorem dominates (c d : ℕ) : ∃ b₀ : ℕ, ∀ b ≥ b₀, c * b^d < 2^b := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)).const_mul (c : ℝ)
  rw [mul_zero] at ht
  obtain ⟨b₀,hb⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨b₀,fun b large => ?_⟩
  have h : (c : ℝ) * ((b : ℝ)^d / 2^b) < 1 := hb b large
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

/-- At `a = ⌊n^(49/100)⌋` even a quadratic wire budget cannot encode all
subsets of the `2^a` labels. Only the upper rounding inequality is needed. -/
theorem eventual_obstruction (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a W : ℕ, n^49 < (a+1)^100 → W ≤ n*n →
      m ^ (1 + m * W) < 2 ^ (2 ^ a) := by
  let c := 2 * (m * (1 + m))
  obtain ⟨b₀,hb⟩ := dominates c 200
  refine ⟨b₀^100+1,fun n hn a W round wire => ?_⟩
  have size : n < (a+1)^100 :=
    (Nat.le_self_pow (by decide : 49 ≠ 0) n).trans_lt round
  have large : b₀ ≤ a+1 := by
    by_contra! lt
    have := Nat.pow_le_pow_left lt.le 100
    omega
  have sq : W ≤ (a+1)^200 := by
    refine wire.trans ((Nat.mul_le_mul size.le size.le).trans_eq ?_)
    rw [← pow_add]
  have big : 1 ≤ (a+1)^200 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have bound : m * (1 + m * W) < 2^a := by
    suffices h₂ : 2 * (m * (1 + m * W)) < 2 * 2^a from Nat.lt_of_mul_lt_mul_left h₂
    calc
      _ ≤ 2 * (m * ((a+1)^200 + m * (a+1)^200)) := by gcongr
      _ = c * (a+1)^200 := by unfold c; rw [mul_assoc 2,mul_assoc m,add_mul,one_mul]
      _ < 2^(a+1) := hb _ large
      _ = _ := pow_succ' _ _
  calc
    _ ≤ (2^m)^(1 + m * W) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = 2^(m * (1 + m * W)) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) bound

open First.Frozen

variable {a b n k h M nodes loss : ℕ} {U : Finset (Fin n)} {d : Fin n → ℕ}
  {w : ℕ → ℕ} {g : G} {Y : Type}

/-- Column witnesses retain both the base label and the physical data.
The row supplies both new fields in `feed`. -/
def input (col : Y → Bits b × Data) (r : Bits k) (p : Bank.Program k) (u : Y) :=
  ((col u).1,feed r p (col u).2)

def fibre (B : Bank M k Y) (o : Bank.Outer M k) (col : Y → Bits b × Data)
    (t : Bits M) : Set (Bits b × Data) :=
  {z | ∃ (r : Bits k) (p : Bank.Program k) (u : Y), u ∈ B.live t ∅ ∧
    (∀ i, t i = B.protocol o u r p i (past t i)) ∧ z = input col r p u}

variable [∀ v, CommMonoid (S v)]

/-- Specialize the last priority cut to the actual released table. No
agreement across rows is required of their chosen physical programs. -/
theorem table_split (F : Layer V W S (Bits b × Data)) (stop : V → ℕ → Bool)
    {D E : Set (Bits b × Data)} (loc : ∀ v, F.Local owns pairEq v D 0)
    (sub : E ⊆ D) (history : ∀ z ∈ E, ∀ z' ∈ E, F.sent 0 stop z z')
    (col : Y → Bits b × Data) (r : X → Bits k) (p : X → Bank.Program k) (u : X → Y)
    (live : ∀ x y, input col (r x) (p x) (u y) ∈ E) :
    OneSided (fun x y v => F.eval v (input col (r x) (p x) (u y))) := by
  intro v
  rcases F.last stop owns pairEq loc sub history v with row | column
  · exact Or.inl fun x y => row _ (live x y) _ (live x x) ⟨rfl,rfl⟩
  right
  intro x y
  refine column _ (live x y) _ (live y y) ⟨rfl,?_⟩
  rintro (_|i) hi
  · omega
  · rfl

/-- Ordinary modular output obstruction after release. Only the final
priority history and the circuit's correctness on physical inputs are
needed from the lower layers. Choose zero shift and use the orientation
matching the output polarity to force nonzero residue exactly at equality. -/
theorem released_modular [∀ v, Fintype (S v)]
    (C : Modular V W m S) (hm : 2 ≤ m) (small : ∀ v, Fintype.card (S v) ≤ m)
    (F : Layer V W S (Bits b × Data)) (stop : V → ℕ → Bool)
    (q : Packed U d w (script g k h w)) (hh : 2 ≤ h)
    (B : Bank M k Y) (o : Bank.Outer M k) (col : Y → Bits b × Data)
    (observe : ∀ u ∈ B.raw, truncate k (output h w (col u).2) = B.output u)
    (built : Bank.Built M B (2*k) nodes loss)
    (room : nodes * 16^k + 2^B.slotsᶜ.card * Bank.price k ((k/32+1)/4) loss < 2^k * 16^k)
    (ha : 0 < a) (space : 16*a^2+2 ≤ (k/32+1)/4+1)
    (c : G) (hc : Five c) (f : G → Bool) (hg : f g = false) (hgc : f (g*c) = true)
    (cut : ∀ t, ∃ D, (∀ v, F.Local owns pairEq v D 0) ∧ fibre B o col t ⊆ D ∧
      ∀ z ∈ fibre B o col t, ∀ z' ∈ fibre B o col t, F.sent 0 stop z z')
    (correct : ∀ (r : Bits k) (p : Bank.Program k), ∀ u ∈ B.raw,
      C.out (fun v => F.eval v (input col r p u)) =
      f (List.ofFn (q.raw (feed r p (col u).2))).prod) :
    2 ^ (2 ^ a) ≤ m ^ (1 + m * W) := by
  obtain ⟨t,r,p,u,mu,ok,val⟩ := released_readout q hh B o (fun u => (col u).2)
    observe built room ha space c hc
  obtain ⟨D,loc,sub,hist⟩ := cut t
  let s : Setting a := (fun _ => false,C.negate)
  have match_iff (x y : Bits a) : Match x y s ↔ x = y := by
    simp [Match,s,funext_iff]
  let T := fun x y v => F.eval v (input col (r x) (p x s) (u y))
  have one : OneSided T := table_split F stop loc sub hist col r (fun x => p x s) u
    (fun x y => ⟨_,_,_,mu y,ok x s y,rfl⟩)
  have diag (x y : Bits a) : C.score (T x y) ≠ 0 ↔ x = y := by
    have eq := correct (r x) (p x s) (u y) (mem_filter.mp (mu y)).1
    rw [val x y s] at eq
    by_cases e : x = y
    · rw [ite_eq_left ((match_iff x y).mpr e)] at eq
      cases hn : C.negate <;> simpa [Modular.out,s,hn,hg,hgc,T,e] using eq
    · rw [ite_eq_right (mt (match_iff x y).mp e)] at eq
      cases hn : C.negate <;> simpa [Modular.out,s,hn,hg,hgc,T,e] using eq
  simpa [Bits] using C.binary_bound T hm small one diag

#check binary_capacity
#print axioms binary_capacity
#check eventual_obstruction
#print axioms eventual_obstruction
#check Modular.split
#print axioms Modular.split
#check Modular.encode_injective
#print axioms Modular.encode_injective
#check Modular.dimension
#print axioms Modular.dimension
#check Modular.binary_bound
#print axioms Modular.binary_bound
#check log_bound
#print axioms log_bound
#check table_split
#print axioms table_split
#check released_modular
#print axioms released_modular

end
end DepthThree.Sender.Output
