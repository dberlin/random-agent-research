module

public import ToeplitzPublished

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
variable {n M m w : ℕ}

/-- The second component is an observation, not an input to any branch.
    Each candidate is evaluated once and copied only on acceptance. -/
def visit (F : Bank n M) (w : ℕ) (h : M ≤ 2^m) : List (Input m × Fin M) → List (Clause n m) × ℕ
  | [] => ([],0)
  | x::xs =>
    let a := flags h x
    let rest := visit F w h xs
    let out := if a.1.1 then record F x.1 x.2 a.1.2 :: rest.1 else rest.1
    let time := a.2 + operations m F[x.2.val].length * slot n M w
    (out,time+rest.2)

lemma visit_eq (F : Bank n M) (w : ℕ) (h : M ≤ 2^m) (l : List (Input m × Fin M)) :
    visit F w h l = (write F h l,(l.map (debit F w h)).sum) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [visit,write,List.map_cons,List.sum_cons,ih,debit]

def run (F : Bank n M) (w : ℕ) : List (Clause n (levels M)) × ℕ :=
  let r := visit F w (show M ≤ 2^bits M by rw [bits_eq]; exact fit M) (sweep (bits M) M)
  ((bits_eq M) ▸ r.1, setup M * slot n M w + r.2)

theorem run_eq (F : Bank n M) (w : ℕ) : run F w = (generate F,clock F w) := by
  unfold run
  rw [visit_eq]
  rfl

noncomputable section
open Filter
open scoped Classical

/-- Composition with an external supplier of hard DNF vectors. Given
    the vector and the supplier's actual elapsed bit cost, add only the
    measured cost of the transformation. The hypothesis concerns the
    supplier, never the generated conjunctions or their hardness. -/
theorem charged_family {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (k w p : ℕ)
    (M : ℕ → ℕ) (F : ∀ n, Bank n (M n)) (sourceTime : ℕ → ℕ)
    (source : ∀ᶠ n : ℕ in atTop, sourceTime n ≤ n^p ∧ 0 < M n ∧ M n ≤ n^k ∧
      (∀ i : Fin (M n), (F n)[i.val].length ≤ w) ∧ Seed.Hard (input (F n)) (A*(n:ℝ)^(1-ε))) :
    ∀ᶠ n : ℕ in atTop,
      let m := levels (M n)
      let r := run (F n) w
      width m = 5*m ∧ m ≤ 1+Nat.clog 2 n*k ∧
      sourceTime n+r.2 ≤ n^p+budget n (n^k) w ∧ r.1.length ≤ (4*n^k)^5*n^k ∧
      (∀ C ∈ r.1, C.2.length ≤ w+5*m) ∧
      ∃ g : Promise (Cube (Fin n ⊕ Fin (width m))), (∀ x b, g x = some b ↔ matched r.1 x b) ∧
        A/4*(n:ℝ)^(1-ε) ≤ (bdeg g:ℝ) ∧
        ∃ q, Deg (ordinary _).coord (w+5*m) q ∧ ∀ x b, g x = some b → q x = sgn b := by
  filter_upwards [uniform_list he ha k w,source] with n emit h
  obtain ⟨time,pos,cap,bound,hard⟩ := h
  obtain ⟨size,lim,cost,count,wide,law,low,poly⟩ := emit _ pos cap (F n) bound hard
  rw [run_eq]
  exact ⟨size,lim,Nat.add_le_add time cost,count,wide,task (input (F n)),law,low,poly⟩

end
end PartialComposition.Isolation.Toeplitz
