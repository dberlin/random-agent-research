module
public import CachedWiring

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses
open LocalRead

variable {N t B : ℕ} {l : List ℕ}

/- The counters observe word steps and largest unsigned register value.
   A step is an arithmetic operation (including multiplication), a transfer
   or loop control; fixed charges below reserve these operations, not bit
   gates. Vectors represent sequentially filled banks, not VM costs. -/
structure Batch (α : Type) (n : ℕ) where
  data : Vector α n
  cursor : ℕ
  steps : ℕ
  peak : ℕ

/-- Step through a stride by addition, retaining the one-past cursor. Four
    units per item for loop control, increment, cursor update and push. -/
def sweep {α : Type} (f : ℕ → α × ℕ × ℕ) (x d : ℕ) : (n : ℕ) → Batch α n
  | 0 => ⟨#v[], x, 2, max x d⟩
  | n+1 =>
    let prev := sweep f x d n
    let item := f prev.cursor
    let y := prev.cursor + d
    ⟨prev.data.push item.1, y, prev.steps + item.2.1 + 4,
      max prev.peak (max (n+1) (max y item.2.2))⟩

private theorem sweep_spec {α : Type} (f : ℕ → α × ℕ × ℕ) (x d n c : ℕ)
    (hd : d ≤ B) (hn : n ≤ B) (endpt : x + d*n ≤ B)
    (body : ∀ i < n, (f (x + d*i)).2.1 = c ∧ (f (x + d*i)).2.2 ≤ B) :
    ∃ h ≤ B, sweep f x d n =
      ⟨Vector.ofFn (fun i => (f (x + d*i.val)).1), x + d*n, 2+n*(c+4), h⟩ := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at endpt
    refine ⟨max x d, max_le endpt hd, ?_⟩
    simp only [sweep, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    congr 1
  | succ n ih =>
    rw [Nat.mul_succ] at endpt
    obtain ⟨h,hh,eq⟩ := ih (by omega) (by omega) (fun i hi => body i (by omega))
    obtain ⟨cost,cap⟩ := body n (by omega)
    rw [sweep, eq]
    dsimp only
    have y : x + d*n + d ≤ B := by omega
    refine ⟨_, max_le hh (max_le hn (max_le y cap)), ?_⟩
    rw [cost, Nat.mul_succ d n, Nat.succ_mul n, ← Nat.add_assoc x, ← Nat.add_assoc 2,
      ← Nat.add_assoc (2 + n*(c+4))]
    congr 1
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_push, Vector.getElem_ofFn]
    split
    · rw [Vector.getElem_ofFn]
    · have : i = n := by omega
      subst i
      rfl

structure Parent (N : ℕ) where
  low : Vector ℕ (groups N)
  rank : ℕ
  slot : ℕ

/-- Children are written in increasing order. The final child cursor is
    exactly the start of the rank. Reserve four units for subtraction,
    slot addition and the two shared parent fields. -/
def row (N u x : ℕ) : Parent N × ℕ × ℕ :=
  let kids := sweep (fun y => (y,0,y)) x u (groups N)
  let s := kids.cursor + (groups N - labels N)
  (⟨kids.data,kids.cursor,s⟩, kids.steps + 4, max kids.peak s)

def addresses (N u x : ℕ) : Parent N :=
  ⟨Vector.ofFn (fun j => x + u*j.val), x + u*groups N, x + u*groups N + (groups N - labels N)⟩

private theorem row_spec (u x : ℕ) (hk : groups N ≤ B) (hu : u ≤ B)
    (hx : x + u*groups N + (groups N - labels N) ≤ B) :
    (row N u x).1 = addresses N u x ∧ (row N u x).2.1 = 2 + groups N*4 + 4 ∧
      (row N u x).2.2 ≤ B := by
  obtain ⟨h,hh,eq⟩ := sweep_spec (fun y => (y,0,y)) x u (groups N) 0 hu hk
    (by omega) (fun i hi => ⟨rfl, by dsimp; have := Nat.mul_le_mul_left u hi.le; omega⟩)
  simp only [row, eq, addresses]
  exact ⟨trivial,trivial,max_le hh hx⟩

/-- Type indices track stage order; the old bank is shared, not copied. -/
inductive Bank (N : ℕ) : List ℕ → Type
  | seed (addr : ℕ) : Bank N []
  | layer {t : ℕ} {l : List ℕ} (u w : ℕ)
      (rows : Vector (Parent N) (groups N ^ l.length)) (old : Bank N l) : Bank N (t :: l)

/-- `p` counts old occurrences, `d` is the degree exponent, `w` the old
    slot width. `top` is the exclusive upper boundary of the next block. -/
structure State (N : ℕ) (l : List ℕ) where
  p : ℕ
  count : p = groups N ^ l.length
  d : ℕ
  w : ℕ
  top : ℕ
  bank : Bank N l
  steps : ℕ
  peak : ℕ

def initial (N seed : ℕ) : State N [] :=
  ⟨1, rfl, 0, 0, seed, .seed seed, 8, max (max (bits N) (groups N)) (max (labels N) (seed+1))⟩

/-- Read one reversed schedule digit. Only the arithmetic on the current
    registers is executed: no exponentiation, suffix sums or old-bank scans.
    Reserve 32 units for stage setup, register updates and the layer write. -/
def advance (s : State N l) (t : ℕ) : State N (t :: l) :=
  let u := 2*t + 23
  let r := s.w + ((groups N - labels N) + u*groups N)
  let z := r*s.p
  let a := s.top - z
  let out := sweep (row N u) a r s.p
  let d := s.d + bits N + t
  let w := u + 4 + d
  let p := s.p * groups N
  ⟨p, by simp only [p, s.count, List.length_cons, pow_succ], d, w, a,
    .layer u s.w (s.count ▸ out.data) s.bank, s.steps + out.steps + 32,
    max s.peak (max out.peak (max z (max p (max w u))))⟩

/-- Fold the actual schedule in chronological order. The dependent pair
    retains the processed suffix so that every vector access is typed. -/
def loop (s : Σ l, State N l) (t : ℕ) : Σ l, State N l := ⟨t :: s.1, advance s.2 t⟩

def run (N seed : ℕ) : (l : List ℕ) → State N l
  | [] => initial N seed
  | t :: l => advance (run N seed l) t

theorem reverse_run (N seed : ℕ) (l : List ℕ) :
    l.reverse.foldl loop (⟨[], initial N seed⟩ : Σ l, State N l) = ⟨l, run N seed l⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.reverse_cons, List.foldl_append, ih]; rfl

/-- Reference layout at absolute tape origin `a`. The head is newest and
    occupies the low block. The initial seed lies above every block. -/
def layout (N a : ℕ) : (l : List ℕ) → Bank N l
  | [] => .seed a
  | t :: l =>
    .layer (2*t+23) (weightBits (bits N) l)
      (Vector.ofFn fun i => addresses N (2*t+23) (a + radixBits N t l*i.val))
      (layout N (a + block N t l) l)

def cost (N : ℕ) : List ℕ → ℕ
  | [] => 8
  | _ :: l => cost N l + (2 + groups N ^ l.length * (2 + groups N*4 + 4 + 4)) + 32

private theorem stage_spec (a : ℕ) (hk : groups N ≤ B)
    (hp : 0 < groups N) (cap : a + block N t l ≤ B) :
    ∃ h ≤ B, sweep (row N (2*t+23)) a (radixBits N t l) (groups N ^ l.length) =
      ⟨Vector.ofFn (fun i => addresses N (2*t+23) (a + radixBits N t l*i.val)),
       a + block N t l, 2 + groups N ^ l.length * (2 + groups N*4 + 4 + 4), h⟩ := by
  have up := Nat.le_mul_of_pos_right (2*t+23) hp
  have pos : 0 < radixBits N t l := by unfold radixBits; omega
  have p := Nat.le_mul_of_pos_left (groups N ^ l.length) pos
  have r := Nat.le_mul_of_pos_right (radixBits N t l) (Nat.pow_pos (n:=l.length) hp)
  unfold block at cap
  have small : 2*t+23 ≤ B := by unfold radixBits at *; omega
  have body (i : ℕ) (hi : i < groups N ^ l.length) :=
    row_spec (2*t+23) (a + radixBits N t l*i) hk small (by
      have h := Nat.mul_le_mul_left (radixBits N t l) hi
      rw [Nat.mul_succ] at h
      unfold radixBits at *
      omega)
  obtain ⟨h,hh,eq⟩ := sweep_spec (row N (2*t+23)) a (radixBits N t l)
    (groups N ^ l.length) (2 + groups N*4 + 4) (by omega : radixBits N t l ≤ B)
    (by omega) cap (fun i hi => (body i hi).2)
  refine ⟨h,hh,?_⟩
  rw [eq]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact (body i hi).1

/-- All accumulated registers and all actual writes on a suffix. `B` must
    cover the input tape, fixed parameters and the next slot width. -/
theorem run_spec (a : ℕ) (fit : Fits N l) (hk : groups N ≤ B) (hm : labels N ≤ B)
    (ha : bits N ≤ B) (hw : 3*budget N + 27 ≤ B) (cap : a + indexBits N l ≤ B) :
    ∃ h ≤ B, run N (a + (indexBits N l - 1)) l =
      ⟨groups N ^ l.length, rfl, l.length * bits N + l.sum, weightBits (bits N) l,
        a, layout N a l, cost N l, h⟩ := by
  induction l generalizing a with
  | nil =>
    simp only [run, initial, indexBits, Nat.sub_self, Nat.add_zero, List.length_nil,
      List.sum_nil, Nat.zero_mul, pow_zero, weightBits, layout, cost] at *
    exact ⟨_, max_le (max_le ha hk) (max_le hm cap), rfl⟩
  | cons t l ih =>
    have pos := indexBits_pos N l
    change a + (indexBits N l + block N t l) ≤ B at cap
    have ptr : a + (indexBits N (t :: l) - 1) =
        a + block N t l + (indexBits N l - 1) := by
      change a + (indexBits N l + block N t l - 1) = _
      omega
    have hp : 0 < groups N := Nat.two_pow_pos _
    obtain ⟨h,hh,old⟩ := ih (a + block N t l) fit.tail.1 (by omega)
    obtain ⟨g,hg,rows⟩ := stage_spec (t:=t) (l:=l) a hk hp (by omega)
    have next : l.length * bits N + l.sum + bits N + t =
        (t :: l).length * bits N + (t :: l).sum := by
      rw [List.length_cons, List.sum_cons, Nat.succ_mul]; omega
    have wt : 2*t+23 + 4 + ((t :: l).length * bits N + (t :: l).sum) =
        weightBits (bits N) (t :: l) := by rw [weightBits]; omega
    have wcap : weightBits (bits N) (t :: l) ≤ B := by
      have := fit.tail.2
      unfold Fits at fit
      rw [weightBits]; omega
    have pc : groups N ^ l.length * groups N ≤ B := by
      have : groups N ≤ radixBits N t l := by
        have := Nat.le_mul_of_pos_left (groups N) (by omega : 0 < 2*t+23)
        unfold radixBits; omega
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ this).trans
        ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans cap))
    have ub : 2*t + 23 ≤ B := by have := fit.tail.2; omega
    rw [run, ptr, old]
    have stride : weightBits (bits N) l + ((groups N - labels N) + (2*t+23)*groups N) =
        radixBits N t l := rfl
    have span : radixBits N t l * groups N ^ l.length = block N t l := rfl
    have bc : block N t l ≤ B := by omega
    simp only [advance, stride, span, Nat.add_sub_cancel, rows, next, wt, layout, cost]
    refine ⟨_, max_le hh (max_le hg (max_le bc (max_le pc (max_le wcap ub)))), ?_⟩
    simp only [List.length_cons, pow_succ]

/-- Pack using just the widths from the bank and the numerical child
    index. In particular no exponent of a mixed radix is needed. -/
def pack (u w : ℕ) (j : Group N) (slot low : ℕ) (b : Bool) : ℕ :=
  let d := u+1+bits N+w
  ((word d).symm fun i =>
    if i.val < u then low.testBit i.val
    else if i.val = u then b
    else if i.val < u+1+bits N then j.val.testBit (i.val-(u+1))
    else slot.testBit (i.val-(u+1+bits N))).val

theorem pack_eq (t : ℕ) (l : List ℕ) (j : Group N) (s x : ℕ) (b : Bool) :
    pack (2*t+23) (weightBits (bits N) l) j s x b = finish t l j s x b := by
  let y := (⟨finish t l j s x b, finish_lt t l j s x b⟩ :
    Fin (2^(2*t+24+bits N+weightBits (bits N) l)))
  change _ = y.val
  unfold pack
  apply congrArg Fin.val
  apply (word _).symm_apply_eq.mpr
  funext i
  rw [word_bit]
  have h := (finish_bit t l j s x b i.val).symm
  rw [ite_eq_left i.isLt] at h
  exact h

def fetch (T : OrderedFiber.Table N) (b : ℕ → Bool) (u w : ℕ) (r : Parent N)
    (old : ℕ) (j : Group N) : ℕ :=
  let q := rowBit T j old (readField b r.rank (groups N-labels N))
  pack u w j (readField b r.slot w) (readField b r.low[j.val] u) q.1

/-- Actual numerical quotient and remainder, with no recursive `Place`
    calculation in the evaluator. -/
def indices (N t : ℕ) (l : List ℕ) (z : Fin (groups N ^ (t :: l).length)) :
    Fin (groups N ^ l.length) × Group N :=
  finProdFinEquiv.symm (finCongr (pow_succ (groups N) l.length) z)

theorem position_indices (z : Fin (groups N ^ (t :: l).length)) :
    position N (t :: l) z =
      (position N l (indices N t l z).1, (indices N t l z).2) ∧
    z.val = (indices N t l z).1.val * groups N + (indices N t l z).2.val := by
  refine ⟨rfl, ?_⟩
  change z.val = z.val / groups N * groups N + z.val % groups N
  rw [Nat.mul_comm, Nat.div_add_mod]

def evaluate (T : OrderedFiber.Table N) (b : ℕ → Bool) :
    {l : List ℕ} → Bank N l → Bool × Vector ℕ (groups N ^ l.length)
  | [], .seed a => (b a, Vector.ofFn fun _ => (b a).toNat)
  | t :: l, .layer u w rows old =>
    let prev := evaluate T b old
    (prev.1, Vector.ofFn fun z =>
      let ij := indices N t l z
      fetch T b u w rows[ij.1.val] prev.2[ij.1.val] ij.2)

private theorem fetch_eq (v : Valid N) (a : ℕ) (b : ℕ → Bool)
    (x : Fin (termCount N (t :: l))) (src : ∀ i, b (a+i) = stream x.val i)
    (i : Fin (groups N ^ l.length)) (j : Group N) (old : ℕ) :
    fetch (OrderedFiber.table v) b (2*t+23) (weightBits (bits N) l)
      (addresses N (2*t+23) (a + radixBits N t l*i.val)) old j =
      let d := (unpack N (t :: l) x).2 (position N l i)
      (flatten N t (weight (bits N) l) ((d.1,()), j, symbol v t old d.2 j)).val := by
  have read (s w : ℕ) : readField b (a+s) w = window x.val s w := by
    have shift : readField b (a+s) w = readField (stream x.val) s w := by
      unfold readField
      simp only [Nat.add_assoc, src]
    exact shift.trans (readField_spec _ _ _)
  obtain ⟨slot,pat,low⟩ := fields x (position N l i) j
  simp only [start, Equiv.symm_apply_apply] at slot pat low
  simp only [fetch, addresses, Vector.getElem_ofFn, Nat.add_assoc, read, ← slot, ← pat, ← low,
    rowBit_spec, pack_eq]
  exact assemble_eq v j old _

/-- One absolute tape serves every historical block. Shifting its origin
    by a whole block changes the represented integer to the old index. -/
theorem evaluate_layout (v : Valid N) (b : ℕ → Bool) (a : ℕ)
    (x : Fin (termCount N l)) (src : ∀ i, b (a+i) = stream x.val i) :
    evaluate (OrderedFiber.table v) b (layout N a l) =
      (colorAt N l (unpack N l x), (materialize v l (unpack N l x)).1) := by
  induction l generalizing a with
  | nil =>
    have seed : b a = finTwoEquiv x := (src 0).trans
      ((by decide : ∀ i : Fin 2, stream i.val 0 = finTwoEquiv i) x)
    simp only [layout, evaluate, seed, materialize, colorAt, unpack]
    rfl
  | cons t l ih =>
    have shift (i : ℕ) : b (a + block N t l + i) = stream (parent x).val i := by
      rw [Nat.add_assoc, src, parent_val, stream, stream, Nat.div_div_eq_div_mul, pow_add]
    have prev : unpack N l (parent x) = (unpack N (t :: l) x).1 := rfl
    rw [layout, evaluate, ih (a + block N t l) (parent x) shift, prev, materialize, colorAt]
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, (position_indices _).1, Equiv.symm_apply_apply,
      fetch_eq v a b x src]

/-- A sizing pass avoids taking `indexBits` or an externally supplied seed
    address as a primitive. The seed is the sum of all block lengths, not
    the length of the tape. -/
structure Size where
  p : ℕ
  d : ℕ
  w : ℕ
  seed : ℕ
  steps : ℕ
  peak : ℕ

def grow (N : ℕ) (s : Size) (t : ℕ) : Size :=
  let u := 2*t+23
  let r := s.w + ((groups N - labels N) + u*groups N)
  let seed := s.seed + r*s.p
  let p := s.p * groups N
  let d := s.d + bits N + t
  let w := u + 4 + d
  ⟨p,d,w,seed,s.steps+24,max s.peak (max seed (max w (max p r)))⟩

/-- Reserve 24 steps per stage, including reversal, reads and loop control. -/
def measure (N : ℕ) (l : List ℕ) : Size :=
  l.reverse.foldl (grow N)
    ⟨1,0,0,0,8,max (max (bits N) (groups N)) (max (labels N) 1)⟩

theorem measure_spec (fit : Fits N l) (hk : groups N ≤ B) (hm : labels N ≤ B)
    (ha : bits N ≤ B) (hw : 3*budget N + 27 ≤ B) (cap : indexBits N l ≤ B) :
    ∃ h ≤ B, measure N l =
      ⟨groups N ^ l.length, l.length * bits N + l.sum, weightBits (bits N) l,
        indexBits N l - 1, 8 + l.length*24, h⟩ := by
  induction l with
  | nil =>
    refine ⟨_, max_le (max_le ha hk) (max_le hm (show 1 ≤ B by omega)), ?_⟩
    simp [measure, weightBits, indexBits]
  | cons t l ih =>
    rw [indexBits] at cap
    obtain ⟨h,hh,old⟩ := ih fit.tail.1 (by omega)
    have hp : 0 < groups N := Nat.two_pow_pos _
    have pos := indexBits_pos N l
    have small : groups N ≤ radixBits N t l := by
      have := Nat.le_mul_of_pos_left (groups N) (by omega : 0 < 2*t+23)
      unfold radixBits; omega
    have bc : radixBits N t l * groups N ^ l.length ≤ B := by omega
    have pc : groups N ^ l.length * groups N ≤ B := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ small).trans bc
    have rc := (Nat.le_mul_of_pos_right (radixBits N t l)
      (Nat.pow_pos (n:=l.length) hp)).trans bc
    have wc : 2*t+23+4+(l.length * bits N + l.sum + bits N + t) ≤ B := by
      have := fit.tail.2
      unfold Fits at fit
      rw [List.length_cons, List.sum_cons, Nat.succ_mul] at fit
      omega
    have sc : indexBits N l - 1 + radixBits N t l * groups N ^ l.length ≤ B := by omega
    unfold measure at old ⊢
    rw [List.reverse_cons, List.foldl_append, old]
    refine ⟨_, max_le hh (max_le sc (max_le wc (max_le pc rc))), ?_⟩
    have stride : weightBits (bits N) l + ((groups N - labels N) + (2*t+23)*groups N) =
        radixBits N t l := rfl
    have seed : indexBits N l - 1 + radixBits N t l * groups N ^ l.length =
        indexBits N l + radixBits N t l * groups N ^ l.length - 1 := by omega
    simp only [List.foldl_cons, List.foldl_nil, grow, indexBits, stride, seed, Size.mk.injEq]
    simp only [weightBits, List.length_cons, List.sum_cons, Nat.succ_mul l.length, pow_succ]
    repeat' first | constructor | omega

/-- Compile both passes from the stage list alone. The `run` recursion
    implements the chronological fold of `reverse_run`. -/
def compile (N : ℕ) (l : List ℕ) : State N l :=
  let len := measure N l
  let out := run N len.seed l
  { out with steps := len.steps + out.steps, peak := max len.peak out.peak }

private theorem cost_bound (N : ℕ) (l : List ℕ) :
    8 + l.length*24 + cost N l ≤ 16 + 72*lookups N l := by
  induction l with
  | nil => simp [cost, lookups]
  | cons t l ih =>
    have hp : 0 < groups N := Nat.two_pow_pos _
    have one : 0 < groups N ^ l.length := Nat.pow_pos hp
    have many := Nat.le_mul_of_pos_right (groups N ^ l.length) hp
    simp only [cost, lookups, List.length_cons, pow_succ, Nat.succ_mul,
      Nat.mul_add, ← Nat.mul_assoc (groups N ^ l.length) (groups N)]
    omega

/-- Including sizing, at most 160 N charged word steps. Both observations
    also fit the indicated width. Constants `bits`, `groups`, `labels` and
    the plan are inputs to this accounting; the consumer is not charged. -/
theorem compile_spec (large : 16 ≤ depth N) :
    let s := compile N (plan N)
    (measure N (plan N)).seed = indexBits N (plan N)-1 ∧ s.top = 0 ∧
    s.bank = layout N 0 (plan N) ∧ s.steps ≤ 160*N ∧ s.peak ≤ 80*N ∧
    max s.steps s.peak < 2^(Nat.log 2 N+9) := by
  obtain ⟨_,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  have fit : Fits N (plan N) := (plan_spec large).2.2.2.2.2.1.le
  have width := (bit_scale large).2.2
  have cap := (a.indexBits_bounds large size).2.trans (Nat.mul_le_mul_left 80 width)
  have base : 0 < N := by have := base_size large; omega
  have g : groups N ≤ N := (Nat.le_mul_of_pos_left (groups N)
    (by decide : 0 < 2^51)).trans (scale large).1
  have hk : groups N ≤ 80*N := by omega
  have hm := (valid large).le.trans hk
  have ha : bits N ≤ 80*N := Nat.lt_two_pow_self.le.trans hk
  have hw : 3*budget N + 27 ≤ 80*N := by
    have := Nat.log_le_self 2 N
    unfold budget; omega
  obtain ⟨h,hh,first⟩ := measure_spec fit hk hm ha hw cap
  obtain ⟨g,hg,second⟩ := run_spec 0 fit hk hm ha hw (by simpa only [Nat.zero_add] using cap)
  rw [Nat.zero_add] at second
  have steps : 8 + (plan N).length*24 + cost N (plan N) ≤ 160*N := by
    have := (lookup_bound large fit).1
    have := cost_bound N (plan N)
    omega
  have wide : 160*N < 2^(Nat.log 2 N+9) := by
    rw [show Nat.log 2 N+9 = Nat.log 2 N+1+8 by omega, pow_add]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    omega
  simp only [compile, first, second]
  exact ⟨trivial,trivial,trivial,steps,max_le hh hg,
    lt_of_le_of_lt (max_le steps ((max_le hh hg).trans (by omega))) wide⟩

/-- Zero-width slots or ranks may start at the boundary. No read ever
    crosses it, and the seed itself is a genuine in-range address. -/
def InTape (limit : ℕ) : {l : List ℕ} → Bank N l → Prop
  | [], .seed a => a < limit
  | _ :: l, .layer u w rows old =>
    InTape limit old ∧
    ∀ i : Fin (groups N ^ l.length),
      rows[i.val].slot + w ≤ limit ∧ rows[i.val].rank + (groups N - labels N) ≤ limit ∧
      ∀ j : Group N, rows[i.val].low[j.val] + u ≤ limit

private theorem layout_safe (a : ℕ) (cap : a + indexBits N l ≤ B) :
    InTape B (layout N a l) := by
  induction l generalizing a with
  | nil => exact cap
  | cons t l ih =>
    change a + (indexBits N l + block N t l) ≤ B at cap
    rw [layout, InTape]
    refine ⟨ih (a + block N t l) (by omega), fun i => ?_⟩
    have fit := fits (t:=t) (position N l i)
    simp only [start, Equiv.symm_apply_apply, radixBits] at fit
    simp only [Vector.getElem_ofFn, addresses, radixBits]
    exact ⟨by omega, by omega, fun j => by have := within (t:=t) j; omega⟩

theorem compile_safe (large : 16 ≤ depth N) :
    InTape (indexBits N (plan N)) (compile N (plan N)).bank := by
  rw [(compile_spec large).2.2.1]
  exact layout_safe 0 (by rw [Nat.zero_add])

/-- The index consumer uses the computed absolute addresses and the actual
    systematic sweep directory. It returns the complete ordered vector. -/
def generate (large : 16 ≤ depth N) (x : Fin (termCount N (plan N))) :=
  let T := Systematic.full (build N).1 (valid large).le
  evaluate T (extend (tape N x)) (compile N (plan N)).bank

theorem generate_spec (large : 16 ≤ depth N) (x : Fin (termCount N (plan N))) :
    generate large x = ((emitTerm N large x).1, (emitTerm N large x).2.1) := by
  rw [generate, (compile_spec large).2.2.1, build_spec, Systematic.directory_eq large]
  apply evaluate_layout (valid large) _ 0 x
  intro i
  rw [Nat.zero_add]
  by_cases hi : i < indexBits N (plan N)
  · rw [extend, dite_eq_left hi, tape, Nat.testBit_eq_decide_div_mod_eq, stream]
    apply Bool.eq_iff_iff.mpr
    simp
  · have bound := x.isLt.trans_le ((termCount_dyadic N (plan N)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    simp [extend, hi, stream, Nat.div_eq_of_lt bound]

/-- The address bank and the cached dense circuit refer to the same printed
    family. No uniform Turing-machine runtime is asserted here. -/
theorem indexed_bank (large : 16 ≤ depth N) :
    ∃ P : Printed N,
      P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.size ≤ 2^(80*P.width) ∧ N < 2^68 * bdeg P.family.promise ∧
      (∀ x b, (cachedCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      (compile N (plan N)).steps ≤ 160*N ∧
      (compile N (plan N)).peak < 2^(Nat.log 2 N+9) ∧
      ∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
        (places : Fin (groups N ^ (plan N).length) ≃ P.L),
        ∀ i, (generate large i).1 = P.family.color (terms i).val ∧
          ∀ j : Fin (groups N ^ (plan N).length),
            (generate large i).2[j.val] = (P.family.key (terms i).val (places j)).val := by
  obtain ⟨P,width,size,_,_,_,hard,_,_,⟨terms,places,idx⟩,_,_,_,ports,_⟩ := explicit_linear large
  obtain ⟨_,_,_,steps,_,peak⟩ := compile_spec large
  rw [cachedCircuit_eq]
  refine ⟨P,width,size,hard,ports,steps,lt_of_le_of_lt (le_max_right _ _) peak,
    terms,places,fun i => ?_⟩
  rw [generate_spec]
  exact ⟨(idx i).1,(idx i).2.2⟩

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses
