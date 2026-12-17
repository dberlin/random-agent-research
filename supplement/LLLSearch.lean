import LLLPrep

namespace NoisyRecovery.Runtime
open Finset Roots

/-! Scalar instruction counts. Powers use repeated multiplication; binomials
use falling factorial divided by factorial (not the Pascal recursion). Each
iteration charges arithmetic, a counter advance, test and transfer. -/

def power (x : ℤ) : ℕ → ℤ × ℕ
  | 0 => (1,1)
  | n+1 => let a := power x n; (a.1*x,a.2+4)

def falling (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let a := falling n k; ((n-k)*a.1,a.2+5)

def binom (n k : ℕ) : ℕ × ℕ :=
  let a := falling n k
  let b := falling k k
  (a.1/b.1,a.2+b.2+1)

@[simp] theorem power_eq (x : ℤ) (n : ℕ) : power x n = (x^n,1+4*n) := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, ih, pow_succ, Nat.mul_succ, ← add_assoc]

@[simp] theorem falling_eq (n k : ℕ) : falling n k = (n.descFactorial k,1+5*k) := by
  induction k with
  | zero => simp [falling]
  | succ k ih => rw [falling, ih, Nat.descFactorial_succ, Nat.mul_succ, ← add_assoc]

@[simp] theorem binom_eq (n k : ℕ) : binom n k = (n.choose k,3+10*k) := by
  simp only [binom, falling_eq, Nat.descFactorial_self, Nat.choose_eq_descFactorial_div_factorial]
  congr 1; omega

/-- Eager summation of a table, including a load and loop control. -/
def total {ι : Type} (s : Finset ι) (f : ι → ℤ × ℕ) : ℤ × ℕ :=
  let a := s.val.map f
  (a.map Prod.fst |>.sum, (a.map Prod.snd).sum + 4*s.card + 1)

theorem total_eq {ι : Type} (s : Finset ι) (f : ι → ℤ × ℕ) :
    total s f = (∑ i ∈ s, (f i).1, (∑ i ∈ s, (f i).2) + 4*s.card + 1) := by
  simp only [total,Multiset.map_map]; rfl

theorem total_le {ι : Type} (s : Finset ι) {f : ι → ℤ × ℕ} {n c : ℕ} (hs : s.card ≤ n)
    (h : ∀ i ∈ s, (f i).2 ≤ c) : (total s f).2 ≤ n*c + 4*n + 1 := by
  rw [total_eq]; dsimp only
  have a := sum_le_card_nsmul s (fun i => (f i).2) c h
  rw [smul_eq_mul] at a
  gcongr; exact a.trans (Nat.mul_le_mul_right _ hs)

def eval {d : ℕ} (B s center : ℕ) (v : Vec d) (x : ℕ) : ℤ × ℕ :=
  let y : ℤ := (s:ℤ)*x-center
  let r := total univ fun i : Fin d =>
    let a := power y i.val
    let b := power B (d-1-i.val)
    (v i * a.1 * b.1, a.2+b.2+5)
  (r.1, r.2+3)

def evalOps (d : ℕ) := d * (1+4*d+(1+4*d)+5) + 4*d + 1 + 3

theorem eval_spec {d : ℕ} (B s center : ℕ) (v : Vec d) (x : ℕ) :
    (eval B s center v x).1 = value B v ((s:ℤ)*x-center) ∧
    (eval B s center v x).2 ≤ evalOps d := by
  constructor
  · simp [eval,total_eq,value]
  · unfold eval evalOps; dsimp only
    apply Nat.add_le_add_right
    apply total_le _ (by simp)
    intro i _; simp only [power_eq]; omega

def diff (f : ℕ → ℤ × ℕ) (j x : ℕ) : ℤ × ℕ :=
  total (range (j+1)) fun k =>
    let a := power (-1) (j-k)
    let b := binom j k
    let c := f (x+k)
    (a.1*b.1*c.1,a.2+b.2+c.2+4)

def diffOps (d : ℕ) := d * (1+4*d+(3+10*d)+evalOps d+4) + 4*d + 1

variable {d : ℕ} {f : ℕ → ℤ × ℕ}

theorem diff_eq (f : ℕ → ℤ × ℕ) (j x : ℕ) :
    (diff f j x).1 = Roots.jet (fun x => (f x).1) j x := by
  simp [diff,total_eq,Roots.jet]

theorem diff_le (hf : ∀ x, (f x).2 ≤ evalOps d) {j : ℕ} (hj : j < d) (x : ℕ) :
    (diff f j x).2 ≤ diffOps d := by
  apply total_le _ (by rw [card_range]; exact hj)
  intro k hk
  have := hf (x+k)
  simp only [power_eq,binom_eq]; rw [mem_range] at hk; omega

/-- Evaluate both endpoint values and both full difference tables, even
when the first value is zero. A sign product is taken once per row. -/
def live (f : ℕ → ℤ × ℕ) (d l r : ℕ) : Bool × ℕ :=
  let a := f l
  let b := f r
  let terms := LLL.tab fun j : Fin d =>
    let x := diff f j l
    let y := diff f j r
    (x.1*y.1, x.2+y.2+6)
  (decide (a.1 = 0 ∨ b.1 = 0 ∨ ∃ j, (terms j).1 < 0), a.2+b.2+5+∑ j, (terms j).2)

def liveOps (d : ℕ) := evalOps d + evalOps d + 5 + d*(diffOps d+diffOps d+6)

theorem live_eq (f : ℕ → ℤ × ℕ) (d l r : ℕ) :
    (live f d l r).1 = true ↔ Live (fun x => (f x).1) d l r := by
  simp only [live, LLL.tab_eq, decide_eq_true_eq, diff_eq, Live, mem_range]
  apply or_congr_right; apply or_congr_right
  exact ⟨fun ⟨j,hj⟩ => ⟨j,j.isLt,hj⟩, fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩

theorem live_le (hf : ∀ x, (f x).2 ≤ evalOps d) (l r : ℕ) :
    (live f d l r).2 ≤ liveOps d := by
  simp only [live,LLL.tab_eq,liveOps]
  apply Nat.add_le_add (by gcongr <;> apply hf)
  simpa using sum_le_card_nsmul (univ : Finset (Fin d))
    (fun j => (diff f j l).2 + (diff f j r).2 + 6) (diffOps d+diffOps d+6)
    (fun j _ => Nat.add_le_add_right (Nat.add_le_add (diff_le hf j.isLt l) (diff_le hf j.isLt r)) _)

/-- Frontier held as a list with no duplicates. The two children have
different parity, and division by two recovers their parent. -/
def kids (xs : List ℕ) := xs.flatMap fun i => [2*i, 2*i+1]

theorem kids_mem {i : ℕ} {xs : List ℕ} : i ∈ kids xs ↔ i/2 ∈ xs := by
  simp only [kids,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨j,hj,he⟩; rwa [show i/2=j by omega]
  · exact fun h => ⟨i/2,h,by omega⟩

theorem kids_nodup {xs : List ℕ} (h : xs.Nodup) : (kids xs).Nodup := by
  induction xs with
  | nil => simp [kids]
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    change ((2*x) :: (2*x+1) :: kids xs).Nodup
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,kids_mem,kids_mem]
    exact ⟨by rw [show 2*x/2=x by omega]; exact fun q => q.elim (by omega) h.1,
      by rw [show (2*x+1)/2=x by omega]; exact h.1, ih h.2⟩

def frontier (f : ℕ → ℤ × ℕ) (d : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | _,0 => ([0],1)
  | n,m+1 =>
    let z := frontier f d (n+1) m
    let a := (kids z.1).map fun i => (i,live f d (left n i) (right n i))
    ((a.filter fun p => p.2.1).map Prod.fst, z.2 + (a.map fun p => p.2.2 + 18).sum + 3)

theorem frontier_eq (f : ℕ → ℤ × ℕ) (d n m : ℕ) :
    (frontier f d n m).1.Nodup ∧
    (frontier f d n m).1.toFinset = boxes (fun x => (f x).1) d n m := by
  induction m generalizing n with
  | zero => simp [frontier,boxes]
  | succ m ih =>
    obtain ⟨hn,he⟩ := ih (n+1)
    rw [frontier]; dsimp only
    rw [List.filter_map,List.map_map]
    simp only [Function.comp_def,List.map_id_fun',id_eq]
    refine ⟨(kids_nodup hn).filter _, ?_⟩
    ext i
    simp only [List.mem_toFinset,List.mem_filter,kids_mem,live_eq,boxes,mem_filter,mem_biUnion,
      mem_insert,mem_singleton,← he]
    apply and_congr_left; intro _
    exact ⟨fun h => ⟨i/2,h,by omega⟩, fun ⟨j,hj,q⟩ => by rwa [show i/2=j by omega]⟩

theorem frontier_range {n m i : ℕ} (hi : i ∈ (frontier f d n m).1) : i < 2^m := by
  induction m generalizing n i with
  | zero => simp [frontier] at hi; simp [hi]
  | succ m ih =>
    rw [frontier] at hi
    simp only [List.mem_map,List.mem_filter] at hi
    obtain ⟨_,⟨⟨j,hj,rfl⟩,_⟩,rfl⟩ := hi
    have := ih (kids_mem.mp hj)
    rw [pow_succ]; dsimp; omega

theorem endpoint_range {n m i : ℕ} (hi : i ∈ kids (frontier f d (n+1) m).1) :
    left n i < 2^(n+(m+1)) ∧ right n i < 2^(n+(m+1)) := by
  have := frontier_range (kids_mem.mp hi)
  have h : i+1 ≤ 2^(m+1) := by rw [pow_succ]; omega
  have he := Nat.mul_le_mul_right (2^n) h
  rw [← pow_add, Nat.add_comm (m+1), Nat.succ_mul] at he
  unfold left right; rw [Nat.succ_mul]; have hp : 0 < 2^n := by positivity
  omega

def levelOps (d : ℕ) := (2*d^2)*(liveOps d + 18)+3

private theorem list_le {α : Type} (l : List α) (g : α → ℕ) {c} (h : ∀ a, g a ≤ c) :
    (l.map g).sum ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; have := h a; omega

theorem frontier_spec (hf : ∀ x, (f x).2 ≤ evalOps d)
    (hw : ∀ n m, (boxes (fun x => (f x).1) d n m).card ≤ d^2) (n m : ℕ) :
    (frontier f d n m).1.length ≤ d^2 ∧ (frontier f d n m).2 ≤ 1 + m*levelOps d := by
  constructor
  · obtain ⟨hn,he⟩ := frontier_eq f d n m
    rw [← List.toFinset_card_of_nodup hn,he]; apply hw
  · induction m generalizing n with
    | zero => simp [frontier]
    | succ m ih =>
      obtain ⟨hn,he⟩ := frontier_eq f d (n+1) m
      have hlen : (kids (frontier f d (n+1) m).1).length ≤ 2*d^2 := by
        have aux (xs : List ℕ) : (kids xs).length = 2*xs.length := by
          induction xs with
          | nil => simp [kids]
          | cons i xs ih => change (kids xs).length + 1 + 1 = _; rw [ih,List.length_cons]; omega
        rw [aux,← List.toFinset_card_of_nodup hn,he]; exact Nat.mul_le_mul_left _ (hw _ _)
      rw [frontier]; dsimp only; rw [List.map_map, Nat.succ_mul]
      have le := list_le (kids (frontier f d (n+1) m).1)
        (fun i => (live f d (left n i) (right n i)).2 + 18)
        (fun _ => Nat.add_le_add_right (live_le hf _ _) 18)
      have c := le.trans (Nat.mul_le_mul_right _ hlen)
      have prev := ih (n+1)
      unfold levelOps at *; simp only [Function.comp_def]; omega

/-- Only the last frontier is tested for exact equality and divisibility.
No cross-window deduplication is performed. -/
def finish (N : ℕ) (f : ℕ → ℤ × ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,1)
  | x::xs =>
    let a := f x
    let z := finish N f xs
    (if a.1 = 0 ∧ 1 < x ∧ x < N ∧ x ∣ N then max x z.1 else z.1, z.2+a.2+10)

theorem finish_spec (hf : ∀ x, (f x).2 ≤ evalOps d) (N : ℕ) (l : List ℕ) :
    (finish N f l).1 = (l.toFinset.filter fun x => (f x).1 = 0 ∧ 1 < x ∧ x < N ∧ x ∣ N).sup id ∧
    (finish N f l).2 ≤ 1 + l.length*(evalOps d+10) := by
  induction l with
  | nil => simp [finish]
  | cons x xs ih =>
    rw [finish]; dsimp only
    constructor
    · rw [ih.1, List.toFinset_cons, filter_insert]
      split <;> simp [sup_insert]
    · rw [List.length_cons, Nat.succ_mul]; have := hf x; omega

end NoisyRecovery.Runtime

#print axioms NoisyRecovery.Runtime.frontier_eq
#print axioms NoisyRecovery.Runtime.frontier_spec
#print axioms NoisyRecovery.Runtime.finish_spec
