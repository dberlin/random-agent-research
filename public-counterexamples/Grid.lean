module
public import Stream
@[expose] public section
namespace Public.Stream
open Expr

inductive Pin
  | bit (b : Bool)
  | input (i : ℕ)

def Pin.expr (k : ℕ) : Pin → Expr
  | bit b => lit b
  | input i => var (k+i)

def Pin.val (x : Bits) : Pin → Bool
  | bit b => b
  | input i => read x i

def Pin.fits (m : ℕ) : Pin → Prop
  | bit _ => True
  | input i => i ≤ m

theorem Pin.correct (x t : Bits) (p : Pin) :
    eval (read (t ++ x)) (p.expr t.length) = p.val x := by
  cases p <;> simp [expr,val,eval,Expr.read,List.getD,List.getElem?_append_right]

def B := 1024

structure View where
  bank : ℕ → Expr
  cursor : ℕ → Expr
  latch : Expr

def Agrees (x : Bits) (v : View) (s : State) (r : ℕ) :=
  (∀ i, i ≤ r → eval (read x) (v.bank i) = read s.bank i) ∧
  (∀ i, i ≤ r → eval (read x) (v.cursor i) = read s.cursor i) ∧
  eval (read x) v.latch = s.latch

def width (r : ℕ) := r+1+(r+1)+1

def frame (r : ℕ) : View :=
  ⟨fun i => var (addr B (width r) i),fun i => var (addr B (width r) (r+1+i)),var 0⟩

def update (v : View) (a b : Expr) : View :=
  let front := conj (neg b) (gate v.latch (v.cursor 0))
  let shift := fun i => if i = 0 then front else v.bank (i-1)
  ⟨fun i => mux a (shift i) (v.bank i),
   fun i => mux a (shift i) (mux b (v.bank i) (v.cursor (i+1))),
   mux a zero (mux b (v.cursor 0) v.latch)⟩

def layout (v : View) (r i : ℕ) :=
  if i < r+1 then v.bank i else if i < r+1+(r+1) then v.cursor (i-(r+1)) else v.latch

theorem update_ok {x : Bits} {v : View} {s : State} {r} (h : Agrees x v s (r+1)) (a b : Expr) :
    Agrees x (update v a b) (tick (eval (read x) a) (eval (read x) b) s) r := by
  have c : read s.cursor 0 = head s.cursor := by cases s.cursor <;> rfl
  have q (i) : read s.cursor.tail i = read s.cursor (i+1) := by
    cases s.cursor <;> simp [Expr.read,List.getD]
  have h' (i) (hi : i ≤ r) : eval (read x) (v.bank i) = read s.bank i := h.1 _ (by omega)
  have ht (i) (hi : i ≤ r) : eval (read x) (v.cursor (i+1)) = read s.cursor.tail i := by
    rw [q]; exact h.2.1 _ (by omega)
  have hc := (h.2.1 0 (by omega)).trans c
  have move (i) (hi : i ≤ r) :
      eval (read x) (if i = 0 then conj (neg b) (gate v.latch (v.cursor 0)) else v.bank (i-1)) =
      read ((if eval (read x) b then false else !(s.latch && head s.cursor))::s.bank) i := by
    cases i with
    | zero => cases e : eval (read x) b <;> simp [eval,h.2.2,hc,e,Expr.read,List.getD]
    | succ j => simpa [Expr.read,List.getD] using h.1 j (by omega)
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · simp only [update,eval_mux,move i hi,h' i hi]; unfold tick; split_ifs <;> simp_all [start]
  · simp only [update,eval_mux,move i hi,h' i hi,ht i hi]; unfold tick; split_ifs <;> simp_all [start]
  · simp only [update,eval_mux,hc,h.2.2,eval]; unfold tick; split_ifs <;> rfl

theorem frame_ok {x : Bits} {v : View} {s : State} {r} (h : Agrees x v s r) (y : Bits)
    (hy : ∀ i, i < width r → read y (addr B (width r) i) = eval (read x) (layout v r i)) :
    Agrees y (frame r) s r := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · exact (hy i (by unfold width; omega)).trans (by simp [layout,hi,h.1 i hi])
  · change read y _ = _
    rw [hy _ (by unfold width; omega)]
    simp [layout,show ¬ r+1+i ≤ r by omega,show r+1+i < r+1+(r+1) by omega,h.2.1 i hi]
  · have z := hy (r+1+(r+1)) (by unfold width; omega)
    simpa [addr,width,frame,eval] using z.trans (by simp [layout,show ¬ r+1+(r+1) ≤ r by omega,h.2.2] : _ = s.latch)

def Small (m : ℕ) (e : Expr) := e.size ≤ 3 ∧ e.maxRef ≤ m

def Sized (m r : ℕ) (v : View) :=
  (∀ i, i ≤ r → Small m (v.bank i)) ∧ (∀ i, i ≤ r → Small m (v.cursor i)) ∧ Small m v.latch

theorem frame_size {r m} (h : width r * B ≤ m) : Sized m r (frame r) := by
  have t (i : ℕ) : addr B (width r) i ≤ m := (Nat.mul_le_mul_right _ (by omega : width r-1-i ≤ width r)).trans h
  simp [Sized,frame,Small,size,maxRef,t]

theorem Pin.small {m k lim} {p : Pin} (hp : p.fits lim) (h : k+lim ≤ m) : Small m (p.expr k) := by
  cases p with
  | bit b => cases b <;> simp [Small,expr,lit,size,maxRef,neg]
  | input i => simp [fits] at hp; simp [Small,expr,size,maxRef]; omega

private theorem sizes {m : ℕ} {a b l u y z : Expr}
    (ha : Small m a) (hb : Small m b) (hl : Small m l) (hu : Small m u) (hy : Small m y) (hz : Small m z) :
    let ok := fun e : Expr => e.size ≤ B ∧ e.maxRef ≤ m
    let f := conj (neg b) (gate l u)
    ok (mux a f y) ∧ ok (mux a z y) ∧ ok (mux a f (mux b y z)) ∧
      ok (mux a z (mux b y u)) ∧ ok (mux a zero (mux b u l)) := by
  simp only [Small] at *
  simp only [B,mux,disj,conj,neg,size,maxRef,max_le_iff]
  omega

theorem bounded {v : View} {m r a b} (h : Sized m (r+1) v) (ha : Small m a) (hb : Small m b)
    (i) (_hi : i < width r) :
    let e := layout (update v a b) r i
    e.size ≤ B ∧ e.maxRef ≤ m := by
  have t {y z} (hy : Small m y) (hz : Small m z) := sizes ha hb h.2.2 (h.2.1 0 (by omega)) hy hz
  unfold layout; split
  · have f := t (h.1 i (by omega)) (h.1 (i-1) (by omega))
    simp only [update]; split
    · exact f.1
    · exact f.2.1
  · split
    · let j := i-(r+1)
      have hj : j ≤ r := by omega
      simp only [update]; split
      · exact (t (h.1 j (by omega)) (h.2.1 (j+1) (by omega))).2.2.1
      · exact (sizes ha hb h.2.2 (h.2.1 (j+1) (by omega)) (h.1 j (by omega))
          (h.1 (j-1) (by omega))).2.2.2.1
    · exact (t h.2.2 h.2.2).2.2.2.2

def span (r : ℕ) : ℕ := width r * B

def inserted : ℕ → ℕ
  | 0 => B
  | k+1 => span k + inserted k

def simulate (k : ℕ) (v : View) : List Pin → Bits
  | a::b::p =>
    let r := p.length / 2
    let z := update v (a.expr k) (b.expr k)
    layer B (layout z r) (width r) ++ simulate (span r+k) (frame r) p
  | _ => (v.bank 0).stride B 0

def Fits (m : ℕ) (p : List Pin) := ∀ a ∈ p, Pin.fits m a

theorem simulate_ok (x suffix : Bits) (s : State) (v : View) (t : Bits) (p : List Pin)
    (h : Agrees (t ++ x) v s (p.length/2)) (m : ℕ) (hs : Sized (t.length+m) (p.length/2) v)
    (hp : Fits m p) :
    ∃ y : Bits, y.length = inserted (p.length/2) ∧ head y = head (run (p.map (Pin.val x)) s).bank ∧
      run (simulate t.length v p ++ suffix) (start (t ++ x)) = run suffix (start (y ++ t ++ x)) := by
  match p with
  | [] | [_] =>
    obtain ⟨y,hy,ey,q⟩ := stride_ok (t ++ x) suffix (v.bank 0) [] B
      ((hs.1 0 (by simp)).1.trans (by decide : 3 ≤ B))
    refine ⟨y,by simpa [inserted] using hy,ey.trans ((h.1 0 (by simp)).trans ?_),?_⟩
    · simp [run,Expr.read,List.getD,head,List.head?_eq_getElem?]
    · simpa [simulate,List.append_assoc] using q
  | a::b::p =>
    let r := p.length/2
    let z := update v (a.expr t.length) (b.expr t.length)
    have eq : (a::b::p).length/2 = r+1 := by simp [r]; omega
    rw [eq] at h hs ⊢
    have hu : Agrees (t ++ x) z (tick (a.val x) (b.val x) s) r := by
      simpa only [Pin.correct] using update_ok h (a.expr t.length) (b.expr t.length)
    have bs (i) (hi : i < width r) : (layout z r i).size ≤ B := by
      exact (bounded hs (Pin.small (hp a (by simp)) le_rfl)
        (Pin.small (hp b (by simp)) le_rfl) i hi).1
    obtain ⟨l,hl,cl,vl⟩ := layer_ok (t ++ x) (simulate (span r+t.length) (frame r) p ++ suffix)
      B (width r) (layout z r) bs
    have vl' := frame_ok hu _ vl
    rw [← List.append_assoc] at vl'
    obtain ⟨y,hy,ey,cy⟩ := simulate_ok x suffix _ (frame r) (l ++ t) p vl' m
      (frame_size (by rw [List.length_append,hl]; unfold r; omega)) (fun j hj => hp j (by simp [hj]))
    refine ⟨y ++ l,?_,?_,?_⟩
    · rw [List.length_append,hy,hl,inserted,add_comm]; rfl
    · have yn : y ≠ [] := by
        intro e; rw [e] at hy
        cases e' : p.length/2 <;> simp [e',inserted,span,width,B] at hy; omega
      rw [List.map_cons,List.map_cons,run,← ey]
      cases y with
      | nil => contradiction
      | cons => rfl
    · rw [simulate,List.append_assoc,cl]
      simp only [List.length_append,hl,List.append_assoc,span] at cy ⊢
      exact cy
termination_by p.length

structure Job where
  input : List Pin
  program : List Pin
  want : Bool

def out (p x : Bits) := head (run p (start x)).bank

def Job.test (x : Bits) (j : Job) :=
  decide (out (j.program.map (Pin.val x)) (j.input.map (Pin.val x)) = j.want)

def Job.ok (m : ℕ) (j : Job) := Fits m j.input ∧ Fits m j.program ∧ j.program.length ≤ m ∧ j.input.length ≤ m

def Job.initial (k : ℕ) (j : Job) : View :=
  let v := fun i => (j.input.getD i (.bit false)).expr k
  ⟨v,v,.zero⟩

def Job.extra (j : Job) := inserted (j.program.length / 2)

def Job.combine (j : Job) := conj (if j.want then var 0 else neg (var 0)) (var j.extra)

def Job.write (k : ℕ) (j : Job) :=
  simulate k (j.initial k) j.program ++ j.combine.stride B 0

theorem extra_pos (i) : 0 < inserted i := by cases i <;> simp [inserted,span,width,B]

theorem Job.init_size {j : Job} {m} (hj : j.ok m) (k : ℕ) :
    Sized (k+m) (j.program.length/2) (j.initial k) := by
  have b (i : ℕ) : Small (k+m) ((j.input.getD i (.bit false)).expr k) := by
    apply Pin.small _ (le_refl _)
    by_cases hi : i < j.input.length
    · simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact hj.1 _ (List.getElem_mem _)
    · simp [List.getD,List.getElem?_eq_none (by omega : j.input.length ≤ i),Pin.fits]
  exact ⟨fun i _ => b i, fun i _ => b i,by simp [initial,Small,size,maxRef]⟩

theorem Job.combine_size (j : Job) : j.combine.size ≤ B ∧ j.combine.maxRef ≤ j.extra := by
  unfold combine; split <;> simp [size,B,maxRef,conj,neg]

theorem Job.write_ok (j : Job) (x t suffix : Bits) (ht : 0 < t.length) {m} (hj : j.ok m) :
    ∃ y : Bits, y.length = B+j.extra ∧ head y = (j.test x && head t) ∧
      run (j.write t.length ++ suffix) (start (t ++ x)) = run suffix (start (y ++ t ++ x)) := by
  have h (i : ℕ) : eval (read (t ++ x)) ((j.input.getD i (.bit false)).expr t.length) =
      read (j.input.map (Pin.val x)) i := by
    rw [Pin.correct]; simp only [Expr.read,List.getD,List.getElem?_map]; cases j.input[i]? <;> rfl
  have ha : Agrees (t ++ x) (j.initial t.length) (start (j.input.map (Pin.val x))) (j.program.length/2) :=
    ⟨fun i _ => h i,fun i _ => h i,rfl⟩
  obtain ⟨w,lw,ew,hw⟩ := simulate_ok x (j.combine.stride B 0 ++ suffix) _ _ _ _ ha m
    (init_size hj _) hj.2.1
  obtain ⟨y,ly,ey,hy⟩ := stride_ok (w ++ t ++ x) suffix j.combine [] B j.combine_size.1
  have h0 : read (w ++ t ++ x) 0 = head w := by
    have : 0 < w.length := lw.symm ▸ extra_pos _
    cases w with
    | nil => simp at this
    | cons => rfl
  have h1 : read (w ++ t ++ x) j.extra = head t := by
    change w.length = j.extra at lw
    rw [← lw,List.append_assoc]; cases t <;> simp_all [Expr.read,List.getD,head]
  refine ⟨y ++ w,by rw [List.length_append,ly,lw]; rfl,?_,?_⟩
  · have y0 : y ≠ [] := by intro e; simp [e,B] at ly
    have top : head (y ++ w) = head y := by cases y <;> first | contradiction | rfl
    rw [top,ey]
    rw [List.append_assoc] at h0 h1
    unfold combine test out; cases j.want <;> simp [eval,h0,h1,ew]
  · rw [write,List.append_assoc,hw]; simpa [List.append_assoc] using hy

def batch (k : ℕ) : List Job → Bits
  | [] => []
  | j::js => j.write k ++ batch (B+j.extra+k) js

def compile (js : List Job) := [true,false] ++ batch 1 js

theorem batch_ok {m} (x t suffix : Bits) (ht : 0 < t.length) (js : List Job)
    (h : ∀ j ∈ js, Job.ok m j) :
    ∃ y, head y = (js.all (Job.test x) && head t) ∧
      run (batch t.length js ++ suffix) (start (t ++ x)) = run suffix (start y) := by
  induction js generalizing t with
  | nil =>
    exact ⟨t ++ x,by cases t <;> simp_all [head],rfl⟩
  | cons j js ih =>
    obtain ⟨w,lw,ew,hw⟩ := j.write_ok x t (batch (B+j.extra+t.length) js ++ suffix) ht (h j (by simp))
    obtain ⟨y,ey,hy⟩ := ih (w ++ t) (by simp; omega) (fun i hi => h i (by simp [hi]))
    rw [List.length_append,lw] at hy
    refine ⟨y,?_,?_⟩
    · have top : head (w ++ t) = head w := by
        cases w with
        | nil => simp [B] at lw; omega
        | cons => rfl
      simp only [ey,top,ew,List.all_cons]; ac_rfl
    · rw [batch,List.append_assoc,hw,hy]

theorem pad_ok (n : ℕ) (s : State) : (run (List.replicate n false) s).bank = s.bank := by
  match n with
  | 0 | 1 => rfl
  | i+2 => rw [List.replicate_succ,List.replicate_succ,run,pad_ok]; rfl

theorem compile_ok {m} (x : Bits) (n : ℕ) (js : List Job) (h : ∀ j ∈ js, Job.ok m j) :
    out (compile js ++ List.replicate n false) x = js.all (Job.test x) := by
  obtain ⟨y,ey,hy⟩ := batch_ok x [true] (List.replicate n false) (by decide) js h
  unfold out compile; rw [List.append_assoc]
  change head (run (batch [true].length js ++ _) (start ([true] ++ x))).bank = _
  rw [hy,pad_ok]; simpa [start,head] using ey

def segmentCost (m s : ℕ) := 2*B + B*(4*(B + width m*B + (s+m) + B)+4)
def rowCost (m s : ℕ) := width m * segmentCost m s

theorem stride_length {m s} {e : Expr} (h : e.size ≤ B) (r : e.maxRef ≤ s+m) :
    (e.stride B 0).length ≤ segmentCost m s := by
  rw [stride,List.length_append,zeros,List.length_replicate,segmentCost]
  apply Nat.add_le_add (by omega)
  exact (length_gen _ _).trans (Nat.mul_le_mul h (by omega))

theorem sim_length {k m s : ℕ} {p : List Pin} {v : View}
    (hv : Sized (k+m) (p.length/2) v) (hp : Fits m p) (l : p.length ≤ m)
    (hk : k + inserted (p.length/2) ≤ s) :
    (simulate k v p).length ≤ (p.length/2+1)*rowCost m s := by
  have ks : k ≤ s := by omega
  match p with
  | [] | [_] =>
    have h := hv.1 0 (by simp)
    have h1 := stride_length (m := m) (s := s) (h.1.trans (by decide : 3 ≤ B)) (h.2.trans (by omega))
    simp only [simulate,rowCost]
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by unfold width; omega : 0 < width m)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  | a::b::p =>
    let r := p.length/2
    have eq : (a::b::p).length/2 = r+1 := by simp [r]; omega
    rw [eq] at hv hk ⊢
    rw [inserted] at hk
    have l' : p.length ≤ m := by simp at l; omega
    have tail := sim_length (v := frame r) (k := span r + k) (s := s)
      (frame_size (by change width r * B ≤ _; unfold span; omega))
      (p := p) (fun j hj => hp j (by simp [hj])) l' (by change _ + inserted r ≤ s; omega)
    have w : width r ≤ width m := by unfold width r; omega
    rw [simulate,List.length_append,Nat.succ_mul (r+1),add_comm _ (rowCost m s)]
    apply Nat.add_le_add _ tail
    have bound := bounded hv (Pin.small (hp a (by simp)) le_rfl)
      (Pin.small (hp b (by simp)) le_rfl)
    apply (layer_length B (width r) (k+m) _ bound).trans
    unfold rowCost segmentCost; gcongr
termination_by p.length

def space (m : ℕ) := B + (B + m*span m)
def reserve (m : ℕ) := 1+m*space m
def codeLimit (m : ℕ) := 2 + m * ((m+1)*rowCost m (reserve m)+segmentCost m (reserve m))

theorem inserted_le {i m} (hi : i ≤ m) : inserted i ≤ B + i*span m := by
  induction i with
  | zero => simp [inserted]
  | succ i ih =>
    rw [inserted,Nat.succ_mul]
    have := ih (by omega)
    have : span i ≤ span m := by unfold span width; gcongr <;> omega
    omega

theorem batch_length {js : List Job} {m k : ℕ} (hk : k+js.length*space m ≤ reserve m)
    (h : ∀ j ∈ js, Job.ok m j) :
    (batch k js).length ≤ js.length*((m+1)*rowCost m (reserve m)+segmentCost m (reserve m)) := by
  induction js generalizing k with
  | nil => simp [batch]
  | cons j js ih =>
    have hj := h j (by simp)
    have l := hj.2.2.1
    have b : j.program.length/2 ≤ m := by omega
    have r : B + j.extra ≤ space m := by
      unfold space Job.extra; have := inserted_le b
      have := Nat.mul_le_mul_right (span m) b; omega
    rw [List.length_cons,Nat.succ_mul] at hk
    rw [batch,List.length_append,List.length_cons,Nat.succ_mul,add_comm (js.length*_)]
    apply Nat.add_le_add _ (ih (by omega) (fun i hi => h i (by simp [hi])))
    rw [Job.write,List.length_append]
    apply Nat.add_le_add
    · exact (sim_length (s := reserve m) (j.init_size hj k) hj.2.1 l
        (by unfold Job.extra at r; omega)).trans (Nat.mul_le_mul_right _ (by omega))
    · exact stride_length j.combine_size.1 (j.combine_size.2.trans (by omega))

theorem compile_length {js : List Job} {m : ℕ} (hl : js.length ≤ m) (h : ∀ j ∈ js, Job.ok m j) :
    (compile js).length ≤ codeLimit m := by
  rw [compile,List.length_append,codeLimit]
  exact Nat.add_le_add le_rfl ((batch_length (k := 1) (by unfold reserve; gcongr) h).trans
    (Nat.mul_le_mul_right _ hl))

#print axioms compile_ok
#print axioms compile_length
end Public.Stream
