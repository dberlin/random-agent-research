module
public import Headline
public import Work
@[expose] public section
namespace BinaryBound
namespace Work

/- This is the executable evaluator. It stores actual bits, not closures
for functions on assignments: even an output with many uses is computed
just once per row. Counts and reference scans can be repeated on every
row, as allowed for in the cost below. -/
def run (H : List ℕ) (d : ℕ) (S : List Bool) (z : ℕ) : Shape → Bool × List Bool
  | .leaf i => (S[i]?.getD false,[])
  | .node shared u v =>
    let a := u.costs H d
    let b := v.costs H (d+u.gates)
    let t := a.choose b z
    let r := z-a.beginAt b t
    let w := b.get t.swap.checks
    let l := run H d S (r/w) u
    let m := run H (d+u.gates) (if shared then S else S++l.2) (r%w) v
    let x := t.eval l.1 m.1
    (x,l.2++m.2++[x])

variable {n N d k u z : ℕ}

theorem run_eq (H : List ℕ) (d z : ℕ) (S : List (Table n)) (t : Shape) (x : Fin n → Bool) :
    run H d (S.map (· x)) z t = ((t.load H d S z).1 x, (t.load H d S z).2.map (· x)) := by
  induction t generalizing d S z with
  | leaf i => simp only [run,Shape.load,List.getElem?_map]; cases S[i]? <;> rfl
  | node b l r hl hr =>
    simp only [run,Shape.load,hl]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,← List.map_append,hr,Gate.value] <;>
      simp only [List.map_append,List.map_singleton,Gate.value]

/-- A scan or count pass visits two children and performs a bounded
number of linear traversals of the current dictionary, subtree and hit
list (lookup, append, `gates`, `range'`, membership). A load additionally
recomputes both children's counts, rather than assuming a free oracle. -/
def walkTicks (N : ℕ) : Shape → ℕ
  | .leaf _ => 100*(N+1)
  | .node _ l r => 100*(N+1)+walkTicks N l+walkTicks N r

def loadTicks (N : ℕ) : Shape → ℕ
  | .leaf _ => 100*(N+1)
  | .node _ l r => 200*(N+1)+walkTicks N l+walkTicks N r+loadTicks N l+loadTicks N r

theorem walk_time (N) (t : Shape) : walkTicks N t=(2*t.gates+1)*(100*(N+1)) := by
  induction t <;> simp only [walkTicks,Shape.gates, *] <;> ring

theorem load_time (N) (t : Shape) : loadTicks N t ≤ (2*t.gates+1)^2*(200*(N+1)) := by
  induction t with
  | leaf => simp [loadTicks,Shape.gates]
  | node b l r hl hr =>
    rw [loadTicks,walk_time,walk_time,Shape.gates]
    apply le_trans (Nat.add_le_add (Nat.add_le_add_left hl _) hr)
    ring_nf; omega

theorem scan_size (d) (A) (t : Shape) : (t.scan d A).length=t.gates+1 := by
  induction t generalizing d A with
  | leaf => rfl
  | node b l r hl hr => rw [Shape.scan,List.length_append,hl,hr,Shape.gates]; omega

theorem run_size (H d S z) (t : Shape) : (run H d S z t).2.length=t.gates := by
  induction t generalizing S d z with
  | leaf => rfl
  | node b l r hl hr => simp only [run, List.length_append,hl,hr,List.length_singleton,Shape.gates]

/-- Uniform bound on both counters, hence on every block endpoint and
width used by `choose`, even on a malformed input. -/
theorem counts (H d) (t : Shape) :
    (t.costs H d).safe ≤ (t.costs H d).all ∧ (t.costs H d).all ≤ 5^t.gates := by
  induction t generalizing d with
  | leaf => simp [Shape.costs,Shape.gates]
  | node b l r hl hr =>
    have a := hl d; have c := hr (d+l.gates)
    simp only [Shape.costs,Count.pair,Count.beginAt,Count.width,Count.get,Tag.swap,Tag.checks,
      ite_true,Bool.false_eq_true,ite_false,Shape.gates]
    constructor
    · split <;> omega
    · rw [pow_succ,pow_add]
      linarith only [Nat.mul_le_mul a.2 c.2,Nat.mul_le_mul (a.1.trans a.2) (c.1.trans c.2),
        Nat.mul_le_mul a.2 (c.1.trans c.2),Nat.mul_le_mul (a.1.trans a.2) c.2]

/-- Big-step semantics for one concrete evaluation. The judgement fixes
the result, dictionary, ranked recursive calls and accumulated charge.
Bounds on the operands are obligations, not assumptions on input codes. -/
inductive Emits (N : ℕ) (H : List ℕ) : ℕ → List Bool → ℕ → Shape → Bool × List Bool → ℕ → Prop where
  | leaf {d i z : ℕ} {S : List Bool} (hd : d≤2*N) (hs : S.length≤d) (hz : z≤bound N) :
      Emits N H d S z (.leaf i) (S[i]?.getD false,[]) (100*(N+1))
  | node {d z i j : ℕ} {S : List Bool} {u v : Shape} {shared : Bool}
      {a b : Count} {t : Tag} {r w : ℕ} {l m : Bool × List Bool}
      (hd : d+(u.gates+v.gates+1)≤2*N) (hs : S.length≤d) (hz : z≤bound N)
      (ca : a=u.costs H d) (cb : b=v.costs H (d+u.gates))
      (ba : a.all≤radix N) (bb : b.all≤radix N)
      (ct : t=a.choose b z) (cr : r=z-a.beginAt b t) (cw : w=b.get t.swap.checks)
      (left : Emits N H d S (r/w) u l i)
      (right : Emits N H (d+u.gates) (if shared then S else S++l.2) (r%w) v m j) :
      Emits N H d S z (.node shared u v) (t.eval l.1 m.1,l.2++m.2++[t.eval l.1 m.1])
        (200*(N+1)+walkTicks N u+walkTicks N v+i+j)

theorem emits (H) (t : Shape) {S} (g : t.gates≤N) (hd : d+t.gates≤2*N)
    (hs : List.length S≤d) (hz : z≤bound N) :
    Emits N H d S z t (run H d S z t) (loadTicks N t) := by
  induction t generalizing d S z with
  | leaf => exact .leaf hd hs hz
  | node b l r hl hr =>
    rw [Shape.gates] at g hd
    rw [run,loadTicks]
    refine .node hd hs hz rfl rfl
      ((counts H d l).2.trans (smallPower _ _ (by decide) (by omega)))
      ((counts H (d+l.gates) r).2.trans (smallPower _ _ (by decide) (by omega))) rfl rfl rfl
      (hl (by omega) (by omega) hs ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hz))) ?_
    apply hr (by omega) (by omega) _ ((Nat.mod_le ..).trans ((Nat.sub_le ..).trans hz))
    split; omega
    rw [List.length_append,run_size]; omega

/-- Header parsing and the scaled rank for one output row. -/
structure Header where
  cutParam : ℕ
  size : ℕ
  rank : ℕ
  polarity : Bool

def parse (N z : ℕ) : Header :=
  let m := (z-2)/2
  ⟨m%(N+1),m/(N+1)%(N+1),m/(N+1)/(N+1),decide ((z-2)%2=1)⟩

def key (h : Header) := h.rank * den h.cutParam h.size / num h.cutParam h.size

def piece (n : ℕ) (h : Header) := unrank (cut n h.cutParam) n h.size (key h)

def hits (n : ℕ) (h : Header) := (piece n h).obj.scan n (List.replicate n 0)

def labels (n : ℕ) (h : Header) := h.rank-start (num h.cutParam h.size) (den h.cutParam h.size) (piece n h).start

def row (h : Header) (x : Fin n → Bool) :=
  let a := piece n h
  let H := a.obj.scan n (List.replicate n 0)
  let z := h.rank-start (num h.cutParam h.size) (den h.cutParam h.size) a.start
  xor h.polarity (run H n (List.ofFn x) z a.obj).1

theorem row_eq (h : Header) (x : Fin n → Bool) :
    row h x = flip h.polarity (decodeAt n h.cutParam h.size h.rank) x := by
  have p := run_eq (hits n h) n (labels n h) (primary n) (piece n h).obj x
  rw [primary,List.map_ofFn] at p
  exact congrArg (xor h.polarity) (congrArg Prod.fst p)

theorem header_size (p : z < 2^N) : let h := parse N z
    h.cutParam≤N ∧ h.size≤N ∧ h.rank<2^N ∧ key h≤bound N := by
  have a : (parse N z).cutParam ≤ N := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos N))
  have b : (parse N z).size ≤ N := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos N))
  have r : (parse N z).rank < 2^N := lt_of_le_of_lt
    ((Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans (Nat.sub_le ..)))) p
  refine ⟨a,b,r,(Nat.div_le_self ..).trans ?_⟩
  have g : 2^N≤radix N := Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans (Nat.mul_le_mul (r.le.trans g) (scales a b).2)
  rw [rb,mul_comm,← pow_succ]; exact Nat.pow_le_pow_right (by unfold radix; positivity) (by omega)

/-- Worst-case word charge for a row: header, three loops computing
powers, stack construction, one tree unranking, one reference pass,
and the postorder evaluator. -/
def rowTicks (N cost : ℕ) (t : Shape) := 500*(N+1) + cost + walkTicks N t + loadTicks N t

def rowLimit (N : ℕ) := 500*(N+1) + (2*N+1)*(10000*(N+1)^5) +
  (2*N+1)*(100*(N+1)) + (2*N+1)^2*(200*(N+1))

/-- All variable-length products/sums in the machine fit the register
budget. Prefixes of the nonnegative convolutions and split sums are
bounded by their completed values. The short straight-line expressions
between registers get eight times the register width. -/
structure Envelope (N : ℕ) : Prop where
  catalan : ∀ k ≤ N, fastCat k ≤ bound N
  volume : ∀ d k c, d+k≤2*N → k≤N → capacity c d k ≤ bound N
  split : ∀ d k c i, d+(k+1)≤2*N → k+1≤N → i≤k+1 → offset c d k i ≤ bound N
  shift : ∀ i ≤ N,∀ c d, half c d i ≤ bound N
  header : ∀ k ≤ N,∀ i ≤ N, num k i ≤ bound N ∧ den k i ≤ bound N
  tags : ∀ t : Shape, t.gates≤N → ∀ H d, (t.costs H d).safe ≤ (t.costs H d).all ∧
    (t.costs H d).all ≤ bound N
  temporary : 256 * bound N ^ 4 < 2 ^ (8*(bits N+1))

theorem envelope (N) : Envelope N := by
  have r := tiny N
  have g := subrad N
  have b : radix N^2≤bound N := by rw [rb]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_,fun _ _ _ u v => cap_word u v _,fun _ _ _ _ u v w => off_word u v _ w,
    fun _ u => half_word u,?_,?_,?_⟩
  · intro k e
    rw [← cat_impl]
    exact (cat_upper k).trans ((Nat.mul_le_mul (show 2≤radix N by omega)
      (smallPower (N:=N) 4 k (by decide) (by omega))).trans (by rw [← sq]; exact b))
  · intro k h i t
    exact ⟨(scales h t).1.trans b,(scales h t).2.trans b⟩
  · intro t h H d
    exact ⟨(counts H d t).1,(counts H d t).2.trans ((smallPower _ _ (by decide) (by omega)).trans g)⟩
  · unfold bound
    rw [show 256=2^8 by decide,← pow_mul,← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have hp : 0<bits N := by unfold bits; positivity
    omega

structure Plan (N n : ℕ) (h : Header) (t : ℕ) : Prop where
  inputSize : n≤N
  registers : Envelope N
  groupSize : h.cutParam≤N
  size : h.size≤N
  rank : h.rank<2^N
  walk : Visit N (cut n h.cutParam) n h.size (key h) (piece n h) t
  start : (piece n h).start ≤ bound N
  width : (piece n h).width ≤ bound N
  flags : (hits n h).length ≤ N+1
  load : ∀ x : Fin n → Bool,Emits N (hits n h) n (List.ofFn x) (labels n h) (piece n h).obj
    (run (hits n h) n (List.ofFn x) (labels n h) (piece n h).obj) (loadTicks N (piece n h).obj)
  ticks : rowTicks N t (piece n h).obj ≤ rowLimit N

theorem plan (hn : n≤N) (p : z<2^N) : ∃ t,Plan N n (parse N z) t := by
  let h := parse N z
  obtain ⟨hc,hu,hr,hz⟩ := header_size p
  obtain ⟨t,v,b,g,s,w⟩ := visit (cut n h.cutParam) (d:=n) (by omega) hu hz
  change (piece n h).obj.gates=h.size at g
  change h.size≤N at hu
  refine ⟨t,hn,envelope N,hc,hu,hr,v,s.trans hz,w.trans ((smallPower 44 (h.size+1) (by decide) (by omega)).trans (subrad _)),?_,?_,?_⟩
  · change (hits n h).length ≤ N+1; rw [hits,scan_size,g]; omega
  · intro x
    apply emits _ _ (g.le.trans hu) (by omega) (by simp)
    have a : 2^N≤radix N := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.sub_le ..).trans (hr.le.trans (a.trans (subrad _)))
  · change rowTicks N t (piece n h).obj ≤ _
    rw [rowTicks,rowLimit,walk_time,g]
    have x := load_time N (piece n h).obj; rw [g] at x
    apply Nat.add_le_add _ (x.trans (by gcongr))
    apply Nat.add_le_add _ (by gcongr)
    apply Nat.add_le_add_left; exact b.trans (by gcongr)

end Work

/-- A single algorithm for all arities. Each output coordinate evaluates
under its concrete Boolean assignment, never by unfolding the DAG. -/
def uniform (n : ℕ) (code : BitVec (2^n-1)) : Table n :=
  if code.toNat<2 then fun _ => decide (code.toNat=1)
  else Work.row (Work.parse (2^n) code.toNat)

theorem uniform_eq (n) (code : BitVec (2^n-1)) : uniform n code=decoder n code := by
  unfold uniform decoder decode
  split; rfl
  funext x; exact Work.row_eq _ _

/-- The bit cost charges a cubic tariff in the word width (including
integer square root and division). The extra factor `2^n` pays for all
assignments, even if the decoder shares nothing between rows. -/
def bitCost (N : ℕ) := N * (Work.rowLimit N + 100*(N+1)) * (8*(Work.bits N+1))^3

def chargeRows (N n : ℕ) (h : Work.Header) (t : ℕ) :=
  N * (Work.rowTicks N t (Work.piece n h).obj + 100*(N+1)) * (8*(Work.bits N+1))^3

def Executes (n : ℕ) (code : BitVec (2^n-1)) (f : Table n) :=
  let N := 2^n
  let h := Work.parse N code.toNat
  let a := Work.piece n h
  ∃ t,Work.Plan N n h t ∧ chargeRows N n h t ≤ bitCost N ∧
    ∀ x, if code.toNat<2 then f x = decide (code.toNat=1)
      else ∃ y, Work.Emits N (Work.hits n h) n (List.ofFn x) (Work.labels n h) a.obj y
        (Work.loadTicks N a.obj) ∧ f x = xor h.polarity y.1

theorem uniform_cost (n) (code : BitVec (2^n-1)) :
    Executes n code (uniform n code) ∧
    bitCost (2^n) ≤ 10^23 * (2^n+1)^13 := by
  obtain ⟨t,p⟩ := Work.plan (n:=n) Nat.lt_two_pow_self.le
    (code.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  refine ⟨⟨t,p,Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right p.ticks _)),?_⟩,?_⟩
  · intro x
    split
    next h => rw [uniform,ite_eq_left h]
    next h => exact ⟨_,p.load x,by rw [uniform,ite_eq_right h]; rfl⟩
  generalize (2:ℕ)^n=N
  have a : Work.rowLimit N+100*(N+1) ≤ 50000*(N+1)^6 := by
    unfold Work.rowLimit; ring_nf; omega
  have b : 8*(Work.bits N+1) ≤ 100000*(N+1)^2 := by unfold Work.bits; nlinarith
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show N ≤ N+1 by omega) a) (Nat.pow_le_pow_left b 3))
  apply le_trans _ (Nat.mul_le_mul_right ((N+1)^13) (by decide : 50000*100000^3 ≤ 10^23))
  exact le_of_eq (by ring)

/-- Full binary-basis coverage together with a uniform polynomial cost
certificate for every code word, not just ranks used by the encoder. -/
theorem uniform_decoder :
    (∀ n (x : BitVec (2^n-1)),Executes n x (uniform n x) ∧
      bitCost (2^n) ≤ 10^23 * (2^n+1)^13) ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : Table n, Circuit (cutoff n) f → ∃ x, uniform n x=f := by
  refine ⟨uniform_cost,?_⟩
  simpa only [uniform_eq] using decoder_covers

#print axioms cat_impl
#print axioms Work.envelope
#print axioms uniform_eq
#print axioms uniform_cost
#print axioms uniform_decoder
end BinaryBound
