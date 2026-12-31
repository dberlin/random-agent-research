module

public import ToeplitzBits

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
open Finset
variable {m M : ℕ}

private lemma parity_sign (l : List Bool) :
    sgn (!(parity l).1) = (l.map (fun b => sgn (!b))).prod := by
  induction l with
  | nil => simp [sgn,parity]
  | cons b l ih =>
    rw [List.map_cons,List.prod_cons,← ih,parity]
    cases b <;> cases (parity l).1 <;> norm_num [sgn]

private lemma sign_inj : Function.Injective sgn := by
  intro x y eq
  cases x <;> cases y
  · rfl
  · norm_num [sgn] at eq
  · norm_num [sgn] at eq
  · rfl
def shade (x : Word m) (b : Cube (Fin m)) : Bool × ℕ :=
  let r := parity (List.ofFn fun i => digit (x i) && !b i)
  (!r.1,r.2+4*m+1)

lemma shade_eq (h : M ≤ 2^m) (i : Fin M) (s : Input m) :
    shade (names h i) s.2.2 = (tint (support h) s i,7*m+2) := by
  unfold shade
  apply Prod.ext
  · apply sign_inj
    rw [parity_sign,List.map_ofFn,Fin.prod_ofFn,tint,Seed.color_sign,ProductLaw.walsh]
    change _ = ∏ j ∈ univ.filter (fun j => digit (names h i j) = true), bit j s.2.2
    rw [prod_filter]
    apply prod_congr rfl
    intro j _
    simp only [Function.comp_def,bit]
    cases digit (names h i j) <;> cases s.2.2 j <;> norm_num [sgn]
  · simp only [steps,List.length_ofFn]; omega

/-- Evaluate selection and color once for a candidate occurrence. The
    width-m comparison costs six gates per bit as in IndexedBitTime. -/
def decision (h : M ≤ 2^m) (s : Input m) (i : Fin M) : (Bool × Bool) × ℕ :=
  let r := rank (names h i) s.2.1
  let c := shade (names h i) s.2.2
  ((decide (r.1 < 2^(m-(s.1.val+1))),c.1),r.2+c.2+6*m)

theorem decision_eq (h : M ≤ 2^m) (s : Input m) (i : Fin M) :
    decision h s i = ((pick (names h) s i,tint (support h) s i),m*(6*m+3)+14*m+2) := by
  unfold decision
  rw [rank_eq,shade_eq]
  exact Prod.ext rfl (by dsimp; omega)

end PartialComposition.Isolation.Toeplitz
