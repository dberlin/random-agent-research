module
public import Printable
public import Reverse

@[expose] public section
namespace Adjacent.Mixture
open Printable Formula Machine
abbrev Tape := ℕ → Bool

def Sat (t : Tape) : Expr → Prop
  | .var i => t i = true
  | .neg u => ¬ Sat t u
  | .bin op u v => if op then Sat t u ∨ Sat t v else Sat t u ∧ Sat t v

theorem sat_value (t : Tape) (a : List Bool) (ha : ∀ i (h : i < a.length), t i = a[i])
    (u : Expr) (h : (encode u).length ≤ a.length) :
    ∃ b, value a u = some b ∧ (b = true ↔ Sat t u) := by
  induction u with
  | var i =>
    simp [encode,variableCode,numeral] at h
    have hi : i < a.length := by omega
    exact ⟨_,List.getElem?_eq_getElem hi,by rw [Sat,ha i hi]⟩
  | neg u ih =>
    simp [encode] at h
    obtain ⟨b,e,hb⟩ := ih (by omega)
    simp [value,e,Sat,← hb]
  | bin op u v hu hv =>
    simp [encode] at h
    obtain ⟨b,e,hb⟩ := hu (by omega)
    obtain ⟨c,d,hc⟩ := hv (by omega)
    cases op <;> simp [value,e,d,Sat,← hb,← hc,and_comm,or_comm]

theorem language_iff (u : Expr) {n : ℕ} (x : Word n) :
    Language u (List.ofFn x) ↔ ∃ t, (∀ i : Fin n, t i.val = x i) ∧ Sat t u := by
  constructor
  · rintro ⟨w,hw,h⟩
    let a := List.ofFn x ++ w
    let t := fun i : ℕ => a[i]?.getD false
    obtain ⟨b,e,hb⟩ := sat_value t a (by intro i hi; simp [t,hi]) u (by simp [a,hw])
    refine ⟨t,?_,hb.mp (Option.some.inj (e.symm.trans h))⟩
    intro i
    have hi : i.val < (List.ofFn x).length := by simp
    simp [t,a,List.getElem?_append_left hi]
  · rintro ⟨t,ht,h⟩
    let m := (encode u).length
    let w := List.ofFn fun i : Fin m => t (n+i.val)
    let a := List.ofFn x ++ w
    have agree : ∀ i (h : i < a.length), t i = a[i] := by
      intro i hi
      unfold a
      by_cases le : i < n
      · rw [List.getElem_append_left (by simpa using le),List.getElem_ofFn]
        exact ht ⟨i,le⟩
      rw [List.getElem_append_right (by simp; omega)]
      simp [w,Nat.add_sub_of_le (le_of_not_gt le)]
    obtain ⟨b,e,hb⟩ := sat_value t a agree u (by simp [a,w,m])
    exact ⟨w,List.length_ofFn,(hb.mpr h) ▸ e⟩

def truth : Expr := .bin true (.var 0) (.neg (.var 0))
def initial (op : Bool) := if op then Expr.neg truth else truth

def chain (op : Bool) (f : ℕ → Expr) : ℕ → Expr
  | 0 => initial op
  | k+1 => .bin op (chain op f k) (f k)

theorem sat_chain (op : Bool) (f : ℕ → Expr) (n : ℕ) (t : Tape) :
    Sat t (chain op f n) ↔ if op then (∃ i : Fin n, Sat t (f i.val))
      else (∀ i : Fin n, Sat t (f i.val)) := by
  induction n with
  | zero => cases op <;> simp [chain,initial,truth,Sat]
  | succ k ih =>
    cases op <;> simp [chain,Sat,ih,Fin.forall_fin_succ',Fin.exists_fin_succ']

theorem chain_code (op : Bool) (f : ℕ → Expr) (n : ℕ) :
    encode (chain op f n) = encode (initial op) ++
      (List.range n).flatMap (fun i => encode (f i) ++ [false, op]) := by
  induction n with
  | zero => simp [chain]
  | succ k ih => simp [chain,encode,ih,List.range_succ]

abbrev Printed (F : Env → Expr) := Prints (fun r => encode (F r))

theorem print_chain (op : Bool) {n : Num} {F : Env → Expr} (hn : Numeric n) (hf : Printed F) :
    Printed (fun r => chain op (fun i => F (i :: r)) (n r)) := by
  unfold Printed
  simp only [chain_code]
  exact Prints.append (.const _) (.emit hn (.append hf (.const _)))

theorem print_bin (op : Bool) {F G : Env → Expr} (hf : Printed F) (hg : Printed G) :
    Printed (fun r => .bin op (F r) (G r)) :=
  Prints.append (.append hf hg) (.const _)

theorem print_var {i : Num} (hi : Numeric i) : Printed (fun r => .var (i r)) := by
  have h : ∀ k : ℕ, (List.range k).flatMap (fun _ => [true]) = List.replicate k true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ,ih,List.replicate_add]
  simp only [Printed,encode,variableCode,numeral,← h]
  exact Prints.append (.const _) (.append (.emit hi (.const [true])) (.const _))

theorem print_literal (b : Bool) {i : Num} (hi : Numeric i) :
    Printed (fun r => if b then .var (i r) else .neg (.var (i r))) := by
  cases b
  · exact Prints.append (print_var hi) (.const _)
  exact print_var hi

#print axioms language_iff
#print axioms print_chain
end Adjacent.Mixture
