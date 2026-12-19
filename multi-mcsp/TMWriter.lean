module

public import TMExpr
public import Tape
public import GraphProg

@[expose] public section
namespace Multi.TM
open SignedRepair
open Multi.Exec (Writer Expr tapeEnv bitAt input push)

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {f g : X → Bits} {a b : X → ℕ}

theorem U.poly (h : U m Γ a) {p : ℕ → ℕ} (hp : Poly p) : U m Γ (fun x => p (a x)) := by
  induction hp with
  | const k => exact .const k
  | arg => exact h
  | add _ _ i j => exact i.op j .add
  | mul _ _ i j => exact i.op j .mul
  | pow _ k ih =>
    induction k with
    | zero => simp only [pow_zero]; exact .const 1
    | succ k hk => simp only [pow_succ]; exact hk.op ih .mul

private theorem scalar (h : C m Γ f) (i : U m Γ a) :
    U m Γ (fun x => if a x = 0 then (f x).length else 0) := by
  apply (i.bits.cond none h.length.bits C.nil).congr
  intro x
  dsimp only
  cases a x <;> simp [unary, List.replicate_succ]

theorem tape_ports (h : C m Γ f) (hc : C m Γ g) :
    Ports m Γ (fun x => tapeEnv (f x) (g x)) := by
  intro Y r k u hu j i hi
  have hf := (h.pull r).prefix hu
  have hg := (hc.pull r).prefix hu
  match j with
  | 0 => exact (scalar hf hi).congr fun y => by cases i y <;> simp [tapeEnv]
  | 1 => exact hf.bit hi
  | 2 => exact (scalar hg hi).congr fun y => by cases i y <;> simp [tapeEnv]
  | 3 => exact hg.bit hi
  | _+4 => exact .const 0

/-- A raw input port returns the length at every address, unlike the
    scalar length fields on the paired verifier tapes. -/
def wordEnv (x : Bits) : Exec.Env
  | 0, _ => x.length
  | 1, i => bitAt x i
  | _+2, _ => 0

theorem wordEnv_ofFn {n : ℕ} (w : Word n) : wordEnv (List.ofFn w) = input w := by
  funext j i
  match j with
  | 0 => simp [wordEnv,input]
  | 1 => by_cases h : i < n <;> simp [wordEnv,input,bitAt,h]
  | _+2 => rfl

theorem input_ports (h : C m Γ f) : Ports m Γ (fun x => wordEnv (f x)) := by
  intro Y r k u hu j i hi
  have hf := (h.pull r).prefix hu
  match j with
  | 0 => exact hf.length
  | 1 => exact hf.bit hi
  | _+2 => exact .const 0

private theorem C.reverse (h : C m Γ f) : C m Γ (fun x => (f x).reverse) := by
  let v (x : X) (i : ℕ) := ((f x).take i).reverse
  have acc := C.acc (Γ := Γ) f v ((h.bound.pull (fun y : StepsOf f => y.1)).mono
    (fun y => by simp [v]))
  refine (h.fold v (C.nil.congr fun x => by simp [v])
    (((h.rest v).cond (some true) (acc.cons true) (acc.cons false)).congr ?_)).congr ?_
  · intro y
    have hy := y.2.isLt
    simp only [v,List.head?_drop,List.take_add_one,List.getElem?_eq_getElem hy,List.reverse_append]
    cases (f y.1)[y.2.val] <;> rfl
  · intro x; simp [v]

theorem writer_term (w : Writer) :
    C List.length (fun x => [x]) (fun x => (w.run (wordEnv x)).1.reverse) := by
  have hx : C List.length (fun x : Bits => [x]) id := C.pick 0 (fun _ => rfl) (.input _)
  let n (x : Bits) := w.length.eval (wordEnv x)
  let s (x : Bits) := unary (n x)
  let bit (x : Bits) (i : ℕ) := decide (w.bit.eval (push (fun _ => i) (wordEnv x)) = 1)
  let v (x : Bits) (i : ℕ) := ((List.range i).map (bit x)).reverse
  have hn : U List.length (fun x => [x]) n := eval_term (input_ports hx) w.length
  have acc := C.acc (Γ := fun x => [x]) s v ((hn.bound.pull (fun y : StepsOf s => y.1)).mono
    (fun y => by simp only [v,List.length_reverse,List.length_map,List.length_range];
                 exact y.2.isLt.le.trans (by simp [s])))
  have hb := eval_term ((input_ports (hx.up s v)).pushConst (hn.bits.idx v)) w.bit
  have hz := (hb.op (U.const 1) .eq).bits
  refine ((hn.bits.fold v (C.nil.congr fun x => by simp [v])
    ((hz.cond none (acc.cons false) (acc.cons true)).congr ?_)).reverse).congr ?_
  · intro y
    dsimp only [id,v,bit,Exec.Op.apply]
    rw [List.range_succ,List.map_append,List.reverse_append]
    by_cases he : w.bit.eval (push (fun _ => y.2.val) (wordEnv y.1)) = 1 <;> simp [he,unary]
  · intro x; simp [v,n,bit,Writer.correct]

private def measure (z : Bits × Bits) := z.1.length + z.2.length
private def tapes (z : Bits × Bits) : Store := [z.1,z.2]

private theorem raw_left : C measure tapes Prod.fst := C.pick 0 (fun _ => rfl)
  ((Bound.input measure).mono fun _ => Nat.le_add_right ..)

private theorem raw_right : C measure tapes Prod.snd := C.pick 1 (fun _ => rfl)
  ((Bound.input measure).mono fun _ => Nat.le_add_left ..)

/-- The deterministic simulation takes both strings on one binary tape. -/
def pair (x c : Bits) := unary x.length ++ false :: (x ++ c)

def peel (t : Bits) : ℕ → Bits
  | 0 => t
  | k+1 => let z := peel t k; if z.head? = some true then z.tail else z

private theorem peel_bound (t : Bits) (k : ℕ) : (peel t k).length ≤ t.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [peel]; split
    · rw [List.length_tail]; omega
    · exact ih

private theorem peel_run (n k : ℕ) (z : Bits) (h : n ≤ k) :
    peel (unary n ++ false :: z) k = false :: z := by
  induction k generalizing n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ k ih =>
    have advance (t : Bits) (i : ℕ) : peel (true :: t) (i+1) = peel t i := by
      induction i with
      | zero => rfl
      | succ i hi => rw [peel,hi]; rfl
    cases n with
    | zero => rw [peel,ih 0 (Nat.zero_le _)]; rfl
    | succ n => rw [unary_succ,List.cons_append,advance]; exact ih n (by omega)

def rest (x : Bits) := (peel x x.length).tail
def width (x : Bits) := x.length - (rest x).length - 1
def unpair (x : Bits) : Bits × Bits :=
  (((rest x).reverse.drop ((rest x).length - width x)).reverse,(rest x).drop (width x))

@[simp] theorem unpair_pair (x c : Bits) : unpair (pair x c) = (x,c) := by
  have hr : rest (pair x c) = x ++ c := by
    unfold rest pair
    rw [peel_run _ _ _ (by simp)]; rfl
  have hw : width (pair x c) = x.length := by
    rw [width,hr,pair,List.length_append,unary_length,List.length_cons]; omega
  simp [unpair,hr,hw]

theorem expression_term (e : Expr) :
    C List.length (fun x => [x]) (fun x => unary (e.run (tapeEnv (unpair x).1 (unpair x).2)).1) := by
  have hx : C List.length (fun x : Bits => [x]) id := C.pick 0 (fun _ => rfl) (.input _)
  have acc := C.acc (Γ := fun x => [x]) (id : Bits → Bits) peel
    ((hx.bound.pull (fun y : StepsOf (id : Bits → Bits) => y.1)).mono (fun y => peel_bound _ _))
  have hr : C List.length (fun x => [x]) rest :=
    (hx.fold peel hx (acc.cond (some true) acc.tail acc)).tail
  have hw : U List.length (fun x => [x]) width :=
    (hx.length.op hr.length .sub).op (.const 1) .sub
  have h1 := (hr.reverse.drop (hr.length.op hw .sub)).reverse
  simp only [Expr.correct]
  exact (eval_term (tape_ports h1 (hr.drop hw)) e).bits

theorem certificate_term (e : Expr) {p : ℕ → ℕ} (hp : Poly p) :
    ∃ t : Term, Bound (fun z : Bits × Bits => z.1.length + z.2.length)
      (fun z => (t.run [z.1,z.2]).2) ∧ ∀ x c : Bits,
      (t.run [x,c]).1 ≠ [] ↔ c.length ≤ p x.length ∧ e.eval (tapeEnv x c) = 1 := by
  have size := raw_right.length.op (raw_left.length.poly hp) .le
  have val := (eval_term (tape_ports raw_left raw_right) e).op (.const 1) .eq
  obtain ⟨t,h,ht,_⟩ := (size.op val .and).bits
  refine ⟨t,ht,fun x c => ?_⟩
  rw [show [x,c] = tapes (x,c) from rfl,h]
  simp [Exec.Op.apply,unary]

end Multi.TM
