module

public import AtomRows

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec
variable {X : Type} {Γ : X → Env} {v m : X → ℕ}

lemma hash_code (hv : N Γ v) (hm : N Γ m)
    {a : ∀ y, Fin (modulus (v y) (m y))} {x : ∀ y, Fin (v y)}
    (ha : N Γ (fun y => (a y).val)) (hx : N Γ (fun y => (x y).val)) :
    N Γ (fun y => (hash (v y) (m y) (a y) (x y)).val) :=
  residue_code (modulus_code hv hm) ha hx (ceiling hv) (fun _ => positive _ _)

lemma rows_code (hv : N Γ v) (hm : N Γ m) (hc : N Γ (fun y => 2^second (v y) (m y))) :
    N Γ (fun y => rows (v y) (m y)) := by
  have p := modulus_code hv hm
  have q := modulus_code p hm
  exact p.mul (q.mul (lengths q (N.const 0) hm hc))

/-- Even the scan of all second-field subsets is charged; `hc` is the
    expression for that integer, not a supplied table. -/
lemma accepts_code (hv : N Γ v) (hm : N Γ m) (hc : N Γ (fun y => 2^second (v y) (m y)))
    {x : ∀ y, Fin (v y)} {r : ∀ y, Fin (rows (v y) (m y))}
    (hx : N Γ (fun y => (x y).val)) (hr : N Γ (fun y => (r y).val)) :
    P Γ (fun y => accepts (v y) (m y) (x y) (r y)) := by
  have p := modulus_code hv hm
  have q := modulus_code p hm
  have c := lengths q (N.const 0) hm hc
  let i := fun y => (rowIndex (v y) (m y)).symm (r y)
  have first := hash_code (a:=fun y => (i y).1) (x:=x) hv hm (hr.div (q.mul c)) hx
  have last := hash_code (a:=fun y => (i y).2.1)
    (x:=fun y => hash _ _ (i y).1 (x y)) p hm ((hr.mod (q.mul c)).div c) first
  have u := select_code (i:=fun y => (i y).2.2) q (N.const 0) hm hc ((hr.mod (q.mul c)).mod c)
  exact ((digit_code u last).eq (N.const 1)).congr fun _ => Bool.toNat_eq_one

end Multi.UnorderedGap.Atoms
