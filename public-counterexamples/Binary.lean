module
public import Grid
@[expose] public section
namespace Public
open Public.Stream

def readWord (n : ℕ) (p : Prefix) : Word n := fun i => p[i.val]?.getD false

def bitAt {n} (x : Word n) := Expr.read (List.ofFn x)

theorem bitAt_of_lt {n} (x : Word n) (i : ℕ) (h : i < n) : bitAt x i = x ⟨i,h⟩ := by
  simp [bitAt,Expr.read,List.getD,h]

def slice {n} (x : Word n) (a b : ℕ) := (List.range b).map fun i => bitAt x (a+i)

theorem slice_get {n} (x : Word n) (a b i) (h : i < (slice x a b).length) :
    (slice x a b)[i] = bitAt x (a+i) := by simp [slice]

theorem zeroPad {p : Prefix} {n} (h : p.length ≤ n) :
    List.ofFn (readWord n p) = p ++ List.replicate (n-p.length) false := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _; rw [List.getElem_ofFn,readWord]
  by_cases e : i < p.length
  · simp [List.getElem_append_left e,List.getElem?_eq_getElem e]
  · simp [List.getElem_append_right (le_of_not_gt e),List.getElem?_eq_none (le_of_not_gt e)]

namespace Binary

/-- A validity bit followed by four equal banks: active primary inputs,
occupied header slots, literal values and a straight-line Boolean program.
Unused slots are zero; trailing zero pairs only move the read cursor. -/
def slots (n : ℕ) := (n-1)/4

def emit (n r : ℕ) (p code : Prefix) : Word n := fun i =>
  let t := slots n
  if i.val = 0 then true
  else if i.val ≤ t then decide (i.val ≤ r)
  else if i.val ≤ 2*t then decide (i.val ≤ t + p.length)
  else if i.val ≤ 3*t then Expr.read p (i.val-1-2*t)
  else Expr.read code (i.val-1-3*t)

def active {n} (x : Word n) (i : ℕ) := decide (i < slots n) && bitAt x (1+i)

def header {n} (x : Word n) :=
  ((List.range (slots n)).filter fun i => bitAt x (1+slots n+i)).map fun i => bitAt x (1+2*slots n+i)

def program {n} (x : Word n) := slice x (1+3*slots n) (slots n)

def canonical {n} (x w : Word n) :=
  (List.range n).all (fun i => !(bitAt w i) || active x i)

def check {n} (x w : Word n) :=
  bitAt x 0 && canonical x w && out (program x) (List.ofFn w)

theorem active_emit {n r} (p code : Prefix) (_h : 0 < n) (hr : r ≤ slots n) (i) :
    active (emit n r p code) i = decide (i < r) := by
  by_cases hi : i < slots n
  · have h1 : 1+i < n := by unfold slots at hi; omega
    rw [active,bitAt_of_lt _ _ h1]; simp [hi,emit,show 1+i ≤ slots n by omega]
    omega
  · simp [active,hi,show ¬i < r by omega]

theorem header_emit {n r} (p code : Prefix) (h : p.length ≤ slots n) :
    header (emit n r p code) = p := by
  let t := slots n
  have mask (k) (hk : k ≤ t) : ((List.range k).filter fun i => bitAt (emit n r p code) (1+t+i)) =
      List.range (min k p.length) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : 1+t+k < n := by unfold t slots at *; omega
      have b : bitAt (emit n r p code) (1+t+k) = decide (k < p.length) := by
        rw [bitAt_of_lt _ _ hk']; unfold emit; dsimp only; unfold t at *
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
        simp only [decide_eq_decide]; omega
      rw [List.range_succ,List.filter_append,ih (by omega)]
      by_cases q : k < p.length
      · simp [b,q,min_eq_left q.le,List.range_succ]
      · simp [b,q,min_eq_right (le_of_not_gt q),min_eq_right (show p.length ≤ k+1 by omega)]
  unfold header; rw [mask t le_rfl,min_eq_right h]
  apply List.ext_getElem (by simp); intro i hi hi'
  simp only [List.getElem_map,List.getElem_range]
  rw [bitAt_of_lt _ _ (by unfold slots at *; omega)]
  have e : i < slots n := by omega
  simp only [emit]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show 1+2*slots n+i-1-2*slots n=i by omega]
  simp [Expr.read,List.getD,List.getElem?_eq_getElem hi']

theorem program_emit {n r} (p code : Prefix) (h : code.length ≤ slots n) :
    program (emit n r p code) = code ++ List.replicate (slots n-code.length) false := by
  unfold program
  apply List.ext_getElem (by simp [slice]; omega)
  intro i hi _
  have e : i < slots n := by simpa [slice] using hi
  rw [slice_get,bitAt_of_lt _ _ (by unfold slots at *; omega)]
  simp only [emit]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show 1+3*slots n+i-1-3*slots n=i by omega]
  by_cases h' : i < code.length
  · simp [Expr.read,List.getD,List.getElem_append_left h',List.getElem?_eq_getElem h']
  · simp [Expr.read,List.getD,List.getElem_append_right (le_of_not_gt h'),List.getElem?_eq_none (le_of_not_gt h')]

theorem canonical_emit {n r} (p code : Prefix) (hn : 0 < n) (hr : r ≤ slots n) (w : Word n) :
    canonical (emit n r p code) w = true ↔ readWord n ((List.ofFn w).take r) = w := by
  simp only [canonical,List.all_eq_true,List.mem_range,active_emit p code hn hr]
  constructor
  · intro h; funext i
    have e := h i i.isLt
    rw [bitAt_of_lt _ _ i.isLt] at e
    unfold readWord
    by_cases t : i.val < r
    · simp [t,i.isLt]
    · simp [t] at e; simp [e,t]
  · intro h i hi
    by_cases t : i < r
    · simp [t]
    · have u := congrFun h ⟨i,hi⟩
      simp [readWord,t] at u
      rw [bitAt_of_lt _ _ hi]; simp [← u]

theorem emitted {n r m} (hn : 0 < n) (hr : r ≤ slots n) (p : Prefix) (js : List Job)
    (hj : ∀ j ∈ js, Job.ok m j) (hc : (compile js).length ≤ slots n) (w : Word n) :
    check (emit n r p (compile js)) w = true ↔
      readWord n ((List.ofFn w).take r) = w ∧ js.all (Job.test (List.ofFn w)) = true := by
  unfold check; rw [bitAt_of_lt _ 0 hn, program_emit p _ hc, compile_ok _ _ js hj]
  have he : emit n r p (compile js) ⟨0,hn⟩ = true := by simp [emit]
  rw [he,Bool.true_and,Bool.and_eq_true,canonical_emit p _ hn hr]

def ports (a b : ℕ) : List Pin := (List.range b).map fun i => .input (a+i)
def literals (p : Prefix) : List Pin := p.map Pin.bit

@[simp] theorem lit_values (x p : Prefix) : (literals p).map (Pin.val x) = p := by
  simp [literals,Function.comp_def,Pin.val]

theorem lit_fit (m) (p : Prefix) : Fits m (literals p) := by
  intro a h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; trivial

theorem vars_fit {m a b} (h : a+b ≤ m) : Fits m (ports a b) := by
  intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have e := List.mem_range.mp hi
  exact (by omega : a+i ≤ m)

theorem var_values {n} (w : Word n) (a b : ℕ) :
    (ports a b).map (Pin.val (List.ofFn w)) = slice w a b := by
  simp [ports,slice,Function.comp_def,Pin.val,bitAt]

theorem slice_eq {m n a} (w : Word m) (x : Word n)
    (h : ∀ i, i < n → bitAt w (a+i) = bitAt x i) :
    slice w a n = List.ofFn x := by
  apply List.ext_getElem (by simp [slice]); intro i h₁ h₂
  have hi : i < n := by simpa using h₂
  rw [slice_get,h i hi,bitAt_of_lt x i hi,List.getElem_ofFn]

def checkPin (i : ℕ) (b : Bool) : Job := ⟨[.input i],[],b⟩

theorem pin_ok {m i} (h : i < m) (b) : Job.ok m (checkPin i b) := by
  simp [Job.ok,Fits,checkPin,Pin.fits]; omega

theorem pin_test {n} (w : Word n) (i b) :
    Job.test (List.ofFn w) (checkPin i b) = decide (bitAt w i = b) := rfl

def mark (n i : ℕ) : Pin := if i < slots n then .input (1+i) else .bit false

def maskJob (n i : ℕ) : Job :=
  ⟨[.input (n+i),mark n i], literals (nand 1 1 ++ nand 0 1), true⟩

theorem mask_ok {m n i} (h : 2*n+20 ≤ m) (hi : i < n) : Job.ok m (maskJob n i) := by
  have a : (nand 1 1 ++ nand 0 1).length = 14 := by decide
  unfold Job.ok maskJob; dsimp only
  refine ⟨?_,lit_fit _ _,?_,?_⟩
  · intro j hj; simp at hj
    rcases hj with rfl | rfl
    · exact (by omega : n+i ≤ m)
    · unfold mark; split <;> simp [Pin.fits]; omega
  · rw [literals,List.length_map,a]; omega
  · simp; omega

theorem mask_test {m n} (z : Word m) (i : ℕ) :
    Job.test (List.ofFn z) (maskJob n i) =
      (!(bitAt z (n+i)) || (decide (i < slots n) && bitAt z (1+i))) := by
  have t (u v : Bool) : out (nand 1 1 ++ nand 0 1) [u,v] = (!u || v) := by
    cases u <;> cases v <;> decide
  simp only [Job.test,maskJob,lit_values,List.map_cons,List.map_nil,t]
  by_cases b : i < slots n <;> simp [mark,b,Pin.val,bitAt]

/-- Compile the binary verifier on the first two blocks of the primary input.
All tests are ordinary NAND streams, including the data-dependent program. -/
def verifier (n : ℕ) : List Job :=
  checkPin 0 true :: ⟨ports n n,ports (1+3*slots n) (slots n),true⟩ ::
    (List.range n).map (maskJob n)

theorem verifier_ok {n m} (h : 2*n+20 ≤ m) : ∀ j ∈ verifier n, Job.ok m j := by
  simp only [verifier,List.mem_cons,List.mem_map,List.mem_range]
  rintro _ (rfl|rfl|⟨i,hi,rfl⟩)
  · exact pin_ok (by omega) _
  · refine ⟨vars_fit (by omega),vars_fit (by unfold slots; omega),?_,?_⟩ <;>
      simp [ports,slots] <;> omega
  · exact mask_ok h hi

theorem verifier_ok_iff {m n} (hn : 0 < n) (z : Word m) (x w : Word n)
    (hx : ∀ i, i < n → bitAt z i = bitAt x i)
    (hw : ∀ i, i < n → bitAt z (n+i) = bitAt w i) :
    (verifier n).all (Job.test (List.ofFn z)) = check x w := by
  have prog : slice z (1+3*slots n) (slots n) = program x := by
    unfold program; apply List.ext_getElem (by simp [slice]); intro i hi _
    rw [slice_get,slice_get,hx]; simp [slice,slots] at hi; unfold slots; omega
  have test : Job.test (List.ofFn z) ⟨ports n n,ports (1+3*slots n) (slots n),true⟩ =
      out (program x) (List.ofFn w) := by
    simp [Job.test,var_values,prog,slice_eq z w hw]
  have masks : ((List.range n).map (maskJob n)).all (Job.test (List.ofFn z)) = canonical x w := by
    rw [List.all_map,canonical]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    simp only [List.mem_range] at hi
    rw [Function.comp_apply,mask_test,hw i hi,active]
    by_cases b : i < slots n
    · rw [hx _ (by unfold slots at b; omega)]
    · simp [b]
  rw [verifier,List.all_cons,List.all_cons,masks,test,pin_test,hx _ hn]
  simp [check,Bool.and_assoc,Bool.and_comm]

def lead (p : Prefix) :=
  (List.range p.length).map (fun i => checkPin i (Expr.read p.reverse i))

theorem lead_test {n} (z : Word n) {p : Prefix} (hp : p.length ≤ n) :
    (lead p).all (Job.test (List.ofFn z)) = true ↔ (List.ofFn z).take p.length = p.reverse := by
  simp only [lead,List.all_map,List.all_eq_true,Function.comp_apply,pin_test,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem (by simp [min_eq_left hp])
    intro i hi ht
    have hi' : i < p.length := by simpa using ht
    have b := h i hi'
    rw [bitAt_of_lt _ _ (by omega)] at b
    simpa [Expr.read,List.getD,List.getElem?_eq_getElem ht] using b
  · intro e i hi
    rw [← e]
    unfold bitAt Expr.read List.getD
    rw [List.getElem?_take_of_lt hi]

def solo (b : ℕ) (p : Prefix) : Job := ⟨ports 0 b,literals p,true⟩

def row (n : ℕ) (p tape : Prefix) : Job :=
  ⟨ports 0 n ++ literals tape,literals p,false⟩

def bundle {b k : ℕ} (n : ℕ) (p code : Prefix) (r : Fin k → Word b) :=
  verifier n ++ lead (p.take (2*n)) ++ List.ofFn (fun i => row n code (List.ofFn (r i)))

theorem bundle_ok {b k n m} (p code : Prefix) (r : Fin k → Word b)
    (h : 4*n+20+b+k+code.length ≤ m) :
    (bundle n p code r).length ≤ m ∧ ∀ j ∈ bundle n p code r, Job.ok m j := by
  constructor
  · simp [bundle,verifier,lead]; omega
  · simp only [bundle,List.mem_append,List.mem_ofFn]
    rintro j ((hv | hl) | ⟨i,rfl⟩)
    · exact verifier_ok (by omega) j hv
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      simp [List.mem_range] at hi
      exact pin_ok (by omega) _
    · refine ⟨?_,lit_fit _ _,?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with e | e
        · exact vars_fit (m := m) (a := 0) (b := n) (by omega) a e
        · exact lit_fit _ _ a e
      · simp [row,literals]; omega
      · simp [row,ports,literals]; omega

theorem bundle_spec {b k n m} (p code : Prefix) (r : Fin k → Word b)
    (hn : 0 < n) (hp : p.length ≤ 2*n) (hm : 2*n ≤ m) (z : Word m) (x w : Word n)
    (hx : ∀ i, i < n → bitAt z i = bitAt x i)
    (hw : ∀ i, i < n → bitAt z (n+i) = bitAt w i) :
    (bundle n p code r).all (Job.test (List.ofFn z)) = true ↔
      (check x w = true ∧ (List.ofFn z).take p.length = p.reverse) ∧
      ∀ i, out code (List.ofFn x ++ List.ofFn (r i)) = false := by
  have take : p.take (2*n) = p := List.take_of_length_le hp
  rw [bundle,List.all_append,List.all_append,take,verifier_ok_iff hn z x w hx hw,
    Bool.and_eq_true,Bool.and_eq_true,lead_test _ (hp.trans hm)]
  have xp : slice z 0 n = List.ofFn x := slice_eq z x (by simpa using hx)
  simp [List.all_eq_true,List.mem_ofFn,Job.test,row,var_values,xp]

/-- Push a block of literal input wires in front of the random tape. -/
def loads (x : Prefix) := x.reverse.flatMap (fun b => [true,!b])

theorem loads_run (x p y : Prefix) :
    out (loads x ++ p) y = out p (x ++ y) := by
  have eq (z w : Prefix) : run (loads z ++ w) (start y) = run w (start (z ++ y)) := by
    induction z generalizing w with
    | nil => rfl
    | cons b zs ih =>
      rw [show loads (b::zs) = loads zs ++ [true,!b] by simp [loads],List.append_assoc,ih]
      cases b <;> rfl
  unfold out; rw [eq]

#print axioms bundle_spec
#print axioms verifier_ok_iff
end Binary
end Public
