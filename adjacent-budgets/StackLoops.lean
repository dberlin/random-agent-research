module
public import StackCode
public import StackBaseMacros
public import Runtime

@[expose] public section
namespace Adjacent.StackCode
namespace Iteration

open Machine Adjacent.Runtime


private def count (n : ℕ) (d : Bits) := unary n ++ false::d
private theorem inc (n : ℕ) : unary (n+1) = true::unary n := List.replicate_succ
private theorem stop (a b c d : Bits) (p : Code) :
    Run (.repeatPop 3 p) (regs a b c (false::d)) (regs a b c d) 1 := by
  rw [← upd3 a b c (false::d) d]; exact Run.stopPop rfl

private theorem repeat_count (p : Code) (a b d : ℕ → Bits) (N K : ℕ)
    (step : ∀ i n, i+n+1 = N → ∃ t, t+1 ≤ K ∧
      Run p (regs (a i) (b i) [] (count n (d i)))
        (regs (a (i+1)) (b (i+1)) [] (count n (d (i+1)))) t) :
    ∃ t, t ≤ N*K+1 ∧ Run (.repeatPop 3 p) (regs (a 0) (b 0) [] (count N (d 0)))
      (regs (a N) (b N) [] (d N)) t := by
  suffices h : ∀ n i, i+n = N → ∃ t, t ≤ n*K+1 ∧
      Run (.repeatPop 3 p) (regs (a i) (b i) [] (count n (d i)))
        (regs (a N) (b N) [] (d N)) t from h N 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst i
    exact ⟨1,by omega,stop ..⟩
  | succ n ih =>
    intro i hi
    obtain ⟨t,ht,rt⟩ := step i n (by omega)
    obtain ⟨u,hu,ru⟩ := ih (i+1) (by omega)
    refine ⟨t+u+1,by rw [Nat.succ_mul]; omega,?_⟩
    rw [count,inc]
    refine Run.morePop rfl ?_ ru
    rw [upd3]; exact rt

private def park := Code.repeatPop 3 (.push 2 true)
private def restore := Code.seq (.push 3 false) (.repeatPop 2 (.push 3 true))

private theorem runPark (a b d : Bits) (n : ℕ) :
    Run park (regs a b [] (count n d)) (regs a b (unary n) d) (2*n+1) := by
  suffices h : ∀ m, Run park (regs a b (unary m) (count n d))
      (regs a b (unary (n+m)) d) (2*n+1) from h 0
  induction n with
  | zero => intro m; rw [Nat.zero_add]; exact stop ..
  | succ n ih =>
    intro m
    rw [count,inc,show n+1+m = n+(m+1) by omega,show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    refine Run.morePop rfl ?_ (ih (m+1))
    rw [upd3,inc]; exact Run.push2 true

private theorem runRestore (a b d : Bits) (n : ℕ) :
    Run restore (regs a b (unary n) d) (regs a b [] (count n d)) (1+(2*n+1)) := by
  refine Run.seq (Run.push3 false) ?_
  suffices h : ∀ m, Run (.repeatPop 2 (.push 3 true)) (regs a b (unary n) (count m d))
      (regs a b [] (count (n+m) d)) (2*n+1) from h 0
  induction n with
  | zero =>
    intro m
    rw [Nat.zero_add,← upd2 a b (unary 0) (count m d) []]
    exact Run.stopPop rfl
  | succ n ih =>
    intro m
    rw [inc,show n+1+m = n+(m+1) by omega,show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    refine Run.morePop rfl ?_ (ih (m+1))
    rw [upd2]; unfold count; rw [inc]; exact Run.push3 true

private def save := Code.whileSome 0
  (.seq (.pop 0 (.push 3 true) (.push 3 false)) (.push 3 true))
private def load := Code.repeatPop 3 (.pop 3 (.push 0 true) (.push 0 false))
private def text (w d : Bits) := enc w.reverse ++ d

private theorem runSave (w b c acc d : Bits) :
    Run save (regs w b c (text acc d)) (regs [] b c (text (acc++w) d)) (4*w.length+1) := by
  induction w generalizing acc with
  | nil => rw [List.append_nil]; exact Run.stopSome rfl
  | cons x w ih =>
    rw [List.length_cons,show 4*(w.length+1)+1 = (1+1+1)+(4*w.length+1)+1 by omega,
      show acc ++ x::w = (acc++[x])++w by simp]
    refine Run.moreSome (by exact List.cons_ne_nil _ _) ?_ (ih (acc++[x]))
    simp only [text,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,enc]
    refine Run.seq ?_ (Run.push3 true)
    apply Run.pop0
    cases x <;> exact Run.push3 _

private theorem runLoad (w b d : Bits) :
    Run load (regs [] b [] (text w d)) (regs w b [] d) (3*w.length+1) := by
  suffices h : ∀ z a : Bits, Run load (regs a b [] (enc z ++ d))
      (regs (z.reverse++a) b [] d) (3*z.length+1) by simpa [text] using h w.reverse []
  intro z
  induction z with
  | nil => intro a; exact stop ..
  | cons x z ih =>
    intro a
    rw [List.length_cons,show 3*(z.length+1)+1 = (1+1)+(3*z.length+1)+1 by omega,
      List.reverse_cons,List.append_assoc,enc]
    refine Run.morePop rfl ?_ (ih (x::a))
    rw [upd3]; apply Run.pop
    rw [upd3]; cases x <;> exact Run.push0 _

private def bump := Code.seq (.push 1 true) (.push 1 true)

private theorem runBump (i : ℕ) (r : Frames) (d : Bits) :
    Run bump (regs [] (store (unary i :: r)) [] d)
      (regs [] (store (unary (i+1) :: r)) [] d) 2 := by
  rw [inc]; exact Run.seq (Run.push1 true) (Run.push1 true)

private def callCap (ei ef n : ℕ) := clock ef (2*clock ei n+2+n)
private def stepCap (eb ei ef n : ℕ) :=
  10*clock eb n + 10*clock ei n + 10*callCap ei ef n + 20

private theorem call_bound (ei ef : ℕ) (x : Bits) (r : Frames)
    (hx : x.length ≤ clock ei (store r).length) :
    clock ef (store (x::r)).length ≤ callCap ei ef (store r).length := by
  rw [length_store_cons]
  exact Nat.pow_le_pow_left (by omega) _

private theorem cap (eb ea ei ef : ℕ) :
    PolyLength (fun n => clock eb n * stepCap eb ei ef n + 10*clock eb n +
      clock ea n + clock ei n + 4*(clock eb n * callCap ei ef n) + 20) := by
  have pc (e : ℕ) : PolyLength (clock e) := ⟨e,fun _ => le_rfl⟩
  have pf : PolyLength (callCap ei ef) :=
    poly_pow ef (poly_add (poly_add (poly_add (poly_mul (poly_const 2) (pc ei))
      (poly_const 2)) poly_id) (poly_const 2))
  have pk : PolyLength (stepCap eb ei ef) :=
    poly_add (poly_add (poly_add (poly_mul (poly_const 10) (pc eb))
      (poly_mul (poly_const 10) (pc ei))) (poly_mul (poly_const 10) pf)) (poly_const 20)
  exact poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (pc eb) pk)
    (poly_mul (poly_const 10) (pc eb))) (pc ea)) (pc ei))
    (poly_mul (poly_const 4) (poly_mul (pc eb) pf))) (poly_const 20)

end Iteration

open Iteration Machine

theorem Compiled.loop {b a f : Fn} (hb : Compiled b) (ha : Compiled a) (hf : Compiled f)
    (h : ∃ e, ∀ r i, i ≤ (b r).length →
      ((fun x => f (x :: r))^[i] (a r)).length ≤ clock e (store r).length) :
    Compiled (fun r => (fun x => f (x :: r))^[(b r).length] (a r)) := by
  obtain ⟨pb,eb,hb⟩ := hb
  obtain ⟨pa,ea,ha⟩ := ha
  obtain ⟨pf,ef,hf⟩ := hf
  obtain ⟨ei,hi⟩ := h
  obtain ⟨e,he⟩ := cap eb ea ei ef
  let body := Code.seq pushFrame (.seq pf popFrame)
  refine ⟨.seq pb (.seq counter (.seq pa (.repeatPop 3 body))),e,?_⟩
  intro r d
  let n := (store r).length
  let N := (b r).length
  let acc := fun i : ℕ => (fun x => f (x :: r))^[i] (a r)
  obtain ⟨tb,bt,rb⟩ := hb r d
  obtain ⟨ta,atime,ra⟩ := ha r (Iteration.count N d)
  have bn : N ≤ clock eb n := by unfold N n; omega
  obtain ⟨t,ht,rt⟩ := repeat_count body acc (fun _ => store r) (fun _ => d)
      N (stepCap eb ei ef n) (by
    intro i j hij
    have ix : (acc i).length ≤ clock ei n := hi r i (by change i ≤ N; omega)
    obtain ⟨tf,ft,rf⟩ := hf (acc i :: r) (Iteration.count j d)
    have cf := call_bound ei ef (acc i) r ix
    have next : acc (i+1) = f (acc i :: r) := Function.iterate_succ_apply' ..
    rw [next]
    refine ⟨_,?_,Run.seq (run_pushFrame ..) (Run.seq rf (run_popFrame ..))⟩
    unfold n at ix
    unfold stepCap n; omega)
  refine ⟨_,?_,Run.seq rb (Run.seq (run_counter ..) (Run.seq ra rt))⟩
  apply le_trans _ (he n)
  have last := hi r N le_rfl
  have mul := Nat.mul_le_mul_right (stepCap eb ei ef n) bn
  unfold N n at *
  dsimp only
  omega

#print axioms Compiled.loop

/-- The top frame counts up. The remaining counter sits above the reversed
encoded prefix on stack 3; park it on stack 2 while extending the prefix. -/
theorem Compiled.emit {b f : Fn} (hb : Compiled b) (hf : Compiled f) :
    Compiled (fun r => (List.range (b r).length).flatMap fun i => f (unary i :: r)) := by
  obtain ⟨pb,eb,hb⟩ := hb
  obtain ⟨pf,ef,hf⟩ := hf
  obtain ⟨e,he⟩ := cap eb 0 eb ef
  let body := Code.seq pf (.seq park (.seq save (.seq restore bump)))
  let finish := Code.seq (.repeatPop 3 body) (.seq popFrame load)
  refine ⟨.seq (.push 3 false) (.seq pb (.seq counter (.seq pushFrame finish))),e,?_⟩
  intro r d
  let n := (store r).length
  let N := (b r).length
  let piece := fun i => f (unary i :: r)
  let acc := fun i => (List.range i).flatMap piece
  have next (i : ℕ) : acc (i+1) = acc i ++ piece i := by
    simp [acc,List.range_succ]
  obtain ⟨tb,bt,rb⟩ := hb r (false::d)
  have bn : N ≤ clock eb n := by unfold N n; omega
  have call (i : ℕ) (hi : i ≤ N) (s : Bits) : ∃ t,
      t + (piece i).length ≤ callCap eb ef n ∧
      Run pf (regs [] (store (unary i :: r)) [] s)
        (regs (piece i) (store (unary i :: r)) [] s) t := by
    obtain ⟨t,ht,rt⟩ := hf (unary i :: r) s
    exact ⟨t,ht.trans (call_bound eb ef (unary i) r (by
      simpa [unary] using hi.trans bn)),rt⟩
  have len (i : ℕ) (hi : i ≤ N) : (acc i).length ≤ i * callCap eb ef n := by
    induction i with
    | zero => simp [acc]
    | succ i ih =>
      obtain ⟨_,ht,_⟩ := call i (by omega) d
      rw [next,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (by omega)
  obtain ⟨t,ht,rt⟩ := repeat_count body (fun _ => []) (fun i => store (unary i :: r))
      (fun i => text (acc i) d) N (stepCap eb eb ef n) (by
    intro i j hij
    obtain ⟨tf,ft,rf⟩ := call i (by omega) (Iteration.count j (text (acc i) d))
    rw [next]
    refine ⟨_,?_,Run.seq rf (Run.seq (runPark _ _ _ j)
      (Run.seq (runSave _ _ _ (acc i) d) (Run.seq (runRestore _ _ _ j) (runBump i r _))))⟩
    unfold stepCap; omega)
  refine ⟨_,?_,Run.seq (Run.push3 false) (Run.seq rb (Run.seq (run_counter ..)
    (Run.seq (run_pushFrame [] r _) (Run.seq rt
      (Run.seq (run_popFrame (unary N) r [] _) (runLoad (acc N) _ d))))))⟩
  apply le_trans _ (he n)
  have last := (len N le_rfl).trans (Nat.mul_le_mul_right _ bn)
  have mul := Nat.mul_le_mul_right (stepCap eb eb ef n) bn
  change _ + (acc N).length ≤ _
  rw [show (unary N).length = N by simp [unary],List.length_nil]
  unfold N n at *
  dsimp only
  omega

#print axioms Compiled.emit
end Adjacent.StackCode
