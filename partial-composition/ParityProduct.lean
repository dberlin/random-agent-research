module
public import ParityStage

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
noncomputable section
variable {N c e : ℕ} {l : List ℕ}

/-- The schedule is stored last expansion first. At a boundary compare
    the preceding local minimum with the next level's optimal slot masks. -/
def clears (v : Valid N) : List ℕ → Prop
  | [] => True
  | t::l => clears v l ∧ (price v l % 2 = 1 → neutral v t l)

def charge (v : Valid N) (l : List ℕ) := if l = [] then 0 else price v l % 2

def oddCount (v : Valid N) : List ℕ → ℕ
  | [] => 0
  | _::l => oddCount v l + charge v l

structure Estimate (k p A T : ℕ) (ok : Prop) : Prop where
  lower : A ≤ T
  exact_iff : T = A ↔ ok
  upper : (16*k)^p * T ≤ (16*k+33)^p * A

private theorem combine {k p q A B C D : ℕ} {X Y : Prop} (pos : 0 < A)
    (h : Estimate k p (A*C) D X) (j : Estimate k q B C Y) :
    Estimate k (p+q) (A*B) D (X ∧ Y) := by
  have le := Nat.mul_le_mul_left A j.lower
  refine ⟨le.trans h.lower,?_,?_⟩
  · constructor
    · intro eq
      have e := h.lower.antisymm (eq.le.trans le)
      exact ⟨h.exact_iff.mp e.symm,j.exact_iff.mp (Nat.eq_of_mul_eq_mul_left pos (e.trans eq))⟩
    · rintro ⟨x,y⟩; rw [h.exact_iff.mpr x,j.exact_iff.mpr y]
  · calc
      _ = (16*k)^q * ((16*k)^p * D) := by rw [pow_add]; ring
      _ ≤ (16*k)^q * ((16*k+33)^p * (A*C)) := Nat.mul_le_mul_left _ h.upper
      _ = ((16*k+33)^p * A) * ((16*k)^q * C) := by ring
      _ ≤ ((16*k+33)^p * A) * ((16*k+33)^q * B) := Nat.mul_le_mul_left _ j.upper
      _ = _ := by rw [pow_add]; ring

private theorem positive_cost (large : 16 ≤ depth N) (v : Valid N) (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) : 0 < cost v 0 l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons t l ih =>
    have le := local_distance large v (label_room large fit.tail.1 chain.tail)
    unfold dist at le
    rw [cost]; exact Nat.mul_pos (ih fit.tail.1 chain.tail) (by omega)

private theorem one_factor (large : 16 ≤ depth N) (v : Valid N) (room : inputs N l < 2^labels N)
    (small : Small N c e) (empty : l = [] → e = 0) :
    Estimate (groups N) (charge v l) (price v l*c) (amount c e (price v l))
      (price v l % 2 = 1 → e = 0) := by
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · unfold amount
    by_cases h : price v l % 2 = 1
    · simp [h]
    · simp [show price v l % 2 = 0 by omega]
  · unfold charge
    split
    · rename_i nil; simp [amount,empty nil]
    · by_cases h : price v l % 2 = 1
      · rw [h,pow_one,pow_one]
        exact correction (group_bound large).2.1 rfl (local_distance large v room) small.bound
      · simp [amount,show price v l % 2 = 0 by omega]

theorem iterate_price (large : 16 ≤ depth N) (v : Valid N) (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) (lt : e < c) :
    ∃ T, (∀ d, evaluate N l (menu N c e) d ↔ T ≤ d) ∧
      Estimate (groups N) (oddCount v l) (cost v 0 l * amount c e (price v l)) T (clears v l) := by
  induction l generalizing c e with
  | nil =>
    have room := label_room large fit chain
    refine ⟨amount c e (price v []),fun d => ?_,?_⟩
    · rw [evaluate]
      constructor
      · rintro ⟨g,_,pay,le,neg⟩
        exact ((increasing lt).monotone (local_lower v room ((readsBit_nil g).mpr neg))).trans
          (pay.symm.le.trans le)
      · intro le
        obtain ⟨g,h,eq⟩ := local_exact v room
        exact ⟨g,_,rfl,by rw [eq]; exact le,(readsBit_nil g).mp h⟩
    · simp only [cost,one_mul,oddCount,clears]; exact ⟨le_rfl,iff_true_intro rfl,by simp⟩
  | cons t l ih =>
    obtain ⟨small,zero,nil⟩ := stage large v fit chain lt
    obtain ⟨T,ev,est⟩ := ih fit.tail.1 chain.tail small.lt
    refine ⟨T,fun d => ?_,?_⟩
    · rw [evaluate,compressed_eq,slope v (label_room large fit chain) lt]; exact ev d
    · have factor := one_factor large v (label_room large fit.tail.1 chain.tail) small nil
      have h := combine (positive_cost large v fit.tail.1 chain.tail) est factor
      rw [oddCount,cost,Nat.add_zero,Nat.mul_assoc,clears,← zero]
      exact h

/-- Recovery at precisely the product budget iff the local tests pass.
    Only odd internal prices enter the quantitative bound. -/
theorem exact_product (large : 16 ≤ depth N) :
    let v := valid large
    let A := cost v 0 (plan N)
    let p := oddCount v (plan N).tail
    ∃ T, (∀ d, Recovers large d ↔ T ≤ d) ∧ Estimate (groups N) p A T (clears v (plan N).tail) := by
  obtain ⟨pos,_,_,_,chain,total,_⟩ := plan_spec large
  have fit : Fits N (plan N) := total.le
  have h (l : List ℕ) (hl : l = plan N) (hp : 0 < l.length) (hf : Fits N l)
      (hc : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) :
      ∃ T, (∀ d, Recovers large d ↔ T ≤ d) ∧ Estimate (groups N) (oddCount (valid large) l.tail)
        (cost (valid large) 0 l) T (clears (valid large) l.tail) := by
    cases l with
    | nil => simp at hp
    | cons t l =>
      obtain ⟨one,zero⟩ := leaf_prices (label_room large hf hc)
      obtain ⟨T,ev,est⟩ := iterate_price large (valid large) hf.tail.1 hc.tail Nat.zero_lt_one
      refine ⟨T,fun d => ?_,?_⟩
      · rw [← compressed_price,← hl,evaluate,compressed_eq,one,zero]; exact ev d
      · simpa only [List.tail_cons,cost,Nat.add_zero,amount,mul_one,mul_zero] using est
  exact h (plan N) rfl pos fit chain

#check iterate_price
#print axioms iterate_price
#check exact_product
#print axioms exact_product
end
end PartialComposition.Secret.Linear.ParityPrice
