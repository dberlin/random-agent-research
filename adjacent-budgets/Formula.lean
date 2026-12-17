module
public import Decision

@[expose] public section
namespace Adjacent.Formula
open Machine Compute External
variable {s n : ℕ}

inductive Expr where
  | var (i : ℕ)
  | neg (u : Expr)
  | bin (op : Bool) (u v : Expr)

def encode : Expr → List Bool
  | .var i => variableCode i
  | .neg u => encode u ++ [true,false]
  | .bin op u v => encode u ++ encode v ++ [false,op]

def value (a : List Bool) : Expr → Option Bool
  | .var i => a[i]?
  | .neg u => (value a u).map (!·)
  | .bin op u v => do
      let x ← value a u
      let y ← value a v
      return if op then y || x else y && x

def steps : Expr → ℕ
  | .var _ => 1
  | .neg u => steps u + 1
  | .bin _ u v => steps u + steps v + 1

theorem step_le (u : Expr) : steps u ≤ (encode u).length := by
  induction u <;> simp [encode,steps,variableCode,numeral] <;> omega

theorem unary_read (i k : ℕ) (tail : List Bool) :
    unary (numeral i ++ tail) k = some (k+i,tail) := by
  induction i generalizing k with
  | zero => simp [numeral,unary]
  | succ i ih =>
    have e : numeral (i+1) = true :: numeral i := by simp [numeral,List.replicate_succ]
    rw [e,List.cons_append,unary,ih]; congr 2; omega

theorem prefix_eval (a : List Bool) (u : Expr) (fuel : ℕ) (h : steps u ≤ fuel)
    (tail st : List Bool) :
    evalPostfix a fuel (encode u ++ tail) st =
      match value a u with
      | none => false
      | some x => evalPostfix a (fuel - steps u) tail (x :: st) := by
  induction u generalizing fuel tail st with
  | var i =>
    cases fuel with
    | zero => simp [steps] at h
    | succ t =>
      simp [encode,variableCode,evalPostfix,unary_read,value,steps]
      cases a[i]? <;> rfl
  | neg u ih =>
    simp only [steps] at h ⊢
    rw [encode,List.append_assoc,ih _ (by omega)]
    have e : fuel - steps u = (fuel - (steps u + 1))+1 := by omega
    rw [e,value]
    cases value a u <;> simp [evalPostfix]
  | bin op u v ihu ihv =>
    simp only [steps] at h ⊢
    rw [encode,List.append_assoc,List.append_assoc,ihu _ (by omega),value]
    cases value a u with
    | none => rfl
    | some x =>
      dsimp only
      rw [ihv _ (by omega)]
      have e : fuel - steps u - steps v = (fuel - (steps u + steps v + 1))+1 := by omega
      rw [e]
      cases value a v <;> simp [evalPostfix]

theorem suffix_eval (a xs ys pre tail : List Bool) (t : ℕ) (v : Bool)
    (ha : a = pre ++ ys ++ tail) (hlen : xs.length = ys.length)
    (ht : (constrain xs pre.length).length ≤ t) :
    evalPostfix a t (constrain xs pre.length) [v] = true ↔ v = true ∧ ys = xs := by
  induction xs generalizing ys pre t v with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    simp [this,constrain,evalPostfix]
  | cons b xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons c ys =>
      have hx := Nat.succ.inj hlen
      have hget : a[pre.length]? = some c := by
        rw [ha,List.append_assoc,List.getElem?_append_right (le_refl _)]
        simp
      let rest := constrain xs (pre.length+1)
      have e : a = (pre ++ [c]) ++ ys ++ tail := by simp [ha]
      have recStep (u : ℕ) (w : Bool) (hu : rest.length ≤ u) :
          evalPostfix a u rest [w] = true ↔ w = true ∧ ys = xs := by
        simpa [rest] using ih ys (pre ++ [c]) u w e hx (by simpa [rest] using hu)
      have h₁ : 3+rest.length ≤ t := by
        unfold rest
        simp [constrain,variableCode] at ht; omega
      obtain ⟨k,rfl⟩ : ∃ k, t = k+3 := ⟨t-3,by omega⟩
      cases b <;> simp only [constrain,variableCode,List.append_assoc,List.cons_append,
        List.nil_append,evalPostfix,unary_read,Nat.zero_add,hget,Bool.false_eq_true,
        ite_false,ite_true] <;>
        first | rw [recStep k _ (by omega)] | rw [recStep (k+1) _ (by omega)]
      all_goals cases c <;> cases v <;> simp

/-- Boolean constraints for primary input variables. The time and length
bounds apply to arbitrary data, including the long unary addresses. -/
theorem constrain_le (x : List Bool) (i : ℕ) :
    (constrain x i).length ≤ x.length*(i+x.length+7) := by
  induction x generalizing i with
  | nil => simp [constrain]
  | cons b x ih =>
    have h := ih (i+1)
    cases b <;> simp [constrain,variableCode,numeral] <;> nlinarith

theorem compile_le (x body : List Bool) :
    (compileInput x body).length ≤ 16*(1+x.length)^2 + 2*body.length := by
  simp [compileInput,numeral]
  nlinarith [constrain_le x 0]

theorem specialize (x : List Bool) (u : Expr) (a : List Bool) (ha : a.length = x.length+(encode u).length)
    (ht : (compileInput x (encode u)).length ≤ s) :
    evalPostfix a s (encode u ++ constrain x 0) [] = true ↔
      a.take x.length = x ∧ value a u = some true := by
  have hl := step_le u
  simp only [compileInput,List.length_append] at ht
  rw [prefix_eval a u _ (by omega)]
  cases hv : value a u with
  | none => simp
  | some v =>
    have h := suffix_eval a x (a.take x.length) [] (a.drop x.length) (s-steps u) v
      (by simp) (by simp [ha]) (by simp; omega)
    simpa [and_comm] using h

theorem tag_list (x : List Bool) (hx : x.length < s) :
    List.ofFn (tag s x) = x ++ true :: List.replicate (s-x.length-1) false := by
  apply List.ext_getElem
  · simp; omega
  intro i hi _
  simp only [List.getElem_ofFn,tag]
  by_cases h : i < x.length
  · rw [List.getElem_append_left h]
    simp [h.ne,List.getElem?_eq_getElem h]
  rw [List.getElem_append_right (by omega)]
  by_cases eq : i = x.length
  · simp [eq]
  obtain ⟨k,e⟩ : ∃ k, i-x.length = k+1 := ⟨i-x.length-1,by omega⟩
  simp [eq,List.getElem?_eq_none (by omega : x.length ≤ i),e]

theorem unpad (x : List Bool) (hx : x.length < s) :
    ((((List.ofFn (tag s x)).reverse.dropWhile (!·)).drop 1).reverse) = x := by
  have drop (v : List Bool) (i : ℕ) :
      (List.replicate i false ++ true :: v).dropWhile (!·) = true :: v := by
    induction i <;> simp_all [List.replicate_succ,List.dropWhile]
  rw [tag_list x hx]
  simp [drop]

def Language (u : Expr) (x : List Bool) :=
  ∃ w : List Bool, w.length = (encode u).length ∧ value (x ++ w) u = some true

theorem compiled_iff (x : List Bool) (u : Expr) (hs : (compileInput x (encode u)).length < s) :
    YES (tag s (compileInput x (encode u))) ↔ Language u x := by
  let k := x.length + (encode u).length
  have hk : k ≤ s := by simp [compileInput,numeral] at hs; unfold k; omega
  have read (w : Word s) : Compute.accept s (tag s (compileInput x (encode u))) w ↔
      ((List.ofFn w).drop k).all (!·) = true ∧
      ((List.ofFn w).take k).take x.length = x ∧
        value ((List.ofFn w).take k) u = some true := by
    have hlen : ((List.ofFn w).take k).length = x.length + (encode u).length := by
      simpa only [List.length_take,List.length_ofFn] using Nat.min_eq_left hk
    unfold Compute.accept satCheck
    rw [unpad _ hs]
    simp only [compileInput,List.append_assoc,unary_read,Nat.zero_add,Bool.and_eq_true,k]
    exact and_congr_right' (specialize x u _ hlen hs.le)
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨_,hx,hv⟩ := (read w).mp h
    let a := (List.ofFn w).take k
    refine ⟨a.drop x.length,?_,?_⟩
    · simp [a,Nat.min_eq_left hk,k]
    have hz : x ++ a.drop x.length = a := by
      calc
        _ = a.take x.length ++ a.drop x.length := congrArg (· ++ a.drop x.length) hx.symm
        _ = a := List.take_append_drop ..
    rw [hz]; exact hv
  · rintro ⟨w,hw,hv⟩
    let a := x ++ w
    have ha : a.length = k := by simp [a,k,hw]
    let z := a ++ List.replicate (s-k) false
    have hz : z.length = s := by simp [z,ha]; omega
    let word : Word s := fun i => z.get (i.cast hz.symm)
    have eq : List.ofFn word = z := by
      apply List.ext_getElem
      · simp [hz]
      intro i hi hi'; simp [word]
    refine ⟨word,(read word).mpr ?_⟩
    rw [eq]
    have htake : z.take k = a := by unfold z; rw [← ha,List.take_left]
    have hdrop : z.drop k = List.replicate (s-k) false := by
      unfold z; exact ha ▸ List.drop_left
    rw [htake,hdrop]
    simp [a,hv]

#print axioms compiled_iff
#print axioms compile_le
end Adjacent.Formula
