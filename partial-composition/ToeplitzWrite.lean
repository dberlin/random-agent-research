module

public import ToeplitzSweep
public import ToeplitzList

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
variable {m M n : ℕ}

abbrev Bank (n M : ℕ) := Vector (List (Fin n × Bool)) M
abbrev Clause (n m : ℕ) := Bool × List ((Fin n ⊕ Fin (width m)) × Bool)

/-- A single output record: the color, data literals in input order,
    then one literal on each seed cell in increasing order. -/
def record (F : Bank n M) (s : Input m) (i : Fin M) (b : Bool) : Clause n m :=
  (b,F[i.val].map (fun t => (Sum.inl t.1,t.2)) ++
    List.ofFn fun j => (Sum.inr j,pack m s j))

def flags (h : M ≤ 2^m) (x : Input m × Fin M) := decision h x.1 x.2

def write (F : Bank n M) (h : M ≤ 2^m) : List (Input m × Fin M) → List (Clause n m)
  | [] => []
  | x::xs =>
    let p := flags h x
    let rest := write F h xs
    if p.1.1 then record F x.1 x.2 p.1.2 :: rest else rest

def generate (F : Bank n M) : List (Clause n (levels M)) :=
  (bits_eq M) ▸ write F (show M ≤ 2^bits M by rw [bits_eq]; exact fit M) (sweep (bits M) M)

noncomputable section
open scoped Classical

def input (F : Bank n M) (i : Fin M) := F[i.val].toFinset

def description (C : Clause n m) := (C.1,C.2.toFinset)

lemma record_eq (F : Bank n M) (e : Index M) :
    description (record F e.val.1 e.val.2 (color e)) = (color e,terms (input F) e) := by
  apply Prod.ext
  · rfl
  apply Finset.ext
  intro t
  simp only [description,record,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_ofFn,
    terms,Seed.seedTerm,Finset.mem_union,Finset.mem_image,input,Finset.mem_univ,true_and]

def kept (M : ℕ) := (sweep (levels M) M).filter fun x => pick (names (fit M)) x.1 x.2

lemma write_eq (F : Bank n M) (l : List (Input (levels M) × Fin M)) :
    write F (fit M) l = (l.filter fun x => pick (names (fit M)) x.1 x.2).map
      (fun x => record F x.1 x.2 (tint (support (fit M)) x.1 x.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [write,flags,decision_eq,ih,List.filter_cons]
    cases pick (names (fit M)) x.1 x.2 <;> simp

lemma generated (F : Bank n M) :
    generate F = (kept M).map (fun x => record F x.1 x.2 (tint (support (fit M)) x.1 x.2)) := by
  have h (m : ℕ) (hm : m = levels M) (fit' : M ≤ 2^m) :
      (hm ▸ write F fit' (sweep m M) : List (Clause n (levels M))) =
        (kept M).map (fun x => record F x.1 x.2 (tint (support (fit M)) x.1 x.2)) := by
    subst m
    exact write_eq F _
  exact h _ (bits_eq M) _

end
end PartialComposition.Isolation.Toeplitz
