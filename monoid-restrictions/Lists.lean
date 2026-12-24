module

public import ScaleChart
public import WordPacking
public import PeriodPrice

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset Components

variable {I M : Type} [DecidableEq I] [Fintype I] [Monoid M]
  {R J L t e n p : ℕ}

/-- A constant costs no address, even in a word without a single read. -/
abbrev Word (I X M : Type) := List (M ⊕ (I × (X → M)))

def value {X : Type} (x : I → X) (w : Word I X M) :=
  (w.map (Sum.elim id fun r => r.2 (x r.1))).prod

def sites {X : Type} (w : Word I X M) := w.filterMap fun r => r.elim (fun _ => none) (some ∘ Prod.fst)

private def absorb : Word I Bool M → M × List (I × (Bool → M))
  | [] => (1,[])
  | .inl c :: w => (c * (absorb w).1,(absorb w).2)
  | .inr r :: w => (1,(r.1,fun b => r.2 b * (absorb w).1) :: (absorb w).2)

omit [DecidableEq I] [Fintype I] in
private theorem absorb_spec (w : Word I Bool M) :
    (absorb w).2.map Prod.fst = sites w ∧ ∀ x : I → Bool,
    value x w = (absorb w).1 * ((absorb w).2.map fun r => r.2 (x r.1)).prod := by
  induction w with
  | nil => simp [absorb,sites,value]
  | cons a w ih =>
    unfold value sites at ih ⊢
    cases a <;> simp [absorb,ih.1,ih.2,mul_assoc,List.filterMap_cons]

omit [Monoid M] in
private theorem total (w : List I) : ∑ i, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp [List.count_cons,Finset.sum_add_distrib,ih]

variable [Fintype M] [DecidableEq M]

/-- The full tuple of arbitrary fixed lists, with the read budget shared
across lists, on the entire cube of simultaneous flips. -/
theorem lists [Nonempty I] (ws : List (Word I Bool M)) (law : ∀ z : M, z^(n+e) = z^n)
    (ht : 0 < t) (hl : 0 < L) (scales : J = 64 * Fintype.card M * t)
    (hr : 32*t ≤ R) (base : 144*L*Fintype.card M*t^2*Fintype.card M^t ≤ R)
    (large : ws.length * R^J ≤ Fintype.card I)
    (light : ∀ i, (ws.flatMap sites).count i ≤ t) :
    ∃ j < J, ∃ (x : I → Bool) (U : Finset I) (Q : Finset (ℕ × Finset I)),
      (∃ b, ∀ i ∈ U, x i = b) ∧ Fintype.card I ≤ 48*t*R^j*Fintype.card M^t*U.card ∧
      L*Q.card ≤ U.card ∧ Q.card * R^(j+1) ≤ 2*t*Fintype.card I*Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ U) ∧
      ∀ B ⊆ U, ∀ C ⊆ U, (∀ q ∈ Q, reading q B = reading q C) →
        ws.map (value (toggle x B)) = ws.map (value (toggle x C)) := by
  let v := ws.map fun w => (absorb w).2
  have names : v.flatten.map Prod.fst = ws.flatMap sites := by
    unfold v
    clear v large light
    induction ws with
    | nil => rfl
    | cons a ws ih => simp only [List.map_cons,List.flatten_cons,List.map_append,
        (absorb_spec a).1,ih,List.flatMap_cons]
  have len : (v.map List.length).sum ≤ t*Fintype.card I := by
    rw [← List.length_flatten,← List.length_map (f := Prod.fst),names,← total]
    simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => light i)
  obtain ⟨N,dvd,size,owner,A,u,bounded,cost,rep⟩ := packWords v (pow_pos (by omega : 0 < R) J)
  have pad : N ≤ 2*t*Fintype.card I := by
    have vlen : v.length = ws.length := List.length_map _
    rw [vlen] at size
    have := Nat.le_mul_of_pos_left (Fintype.card I) ht
    rw [Nat.mul_assoc]; omega
  obtain ⟨j,hj,x,U,Q,flat,keep,bill,num,ord,dec⟩ := scale_chart u law ht hl scales hr base dvd
    pad bounded (fun i => (cost i).trans (by rw [names]; exact light i))
  refine ⟨j,hj,x,U,Q,flat,keep,bill,num.trans (Nat.mul_le_mul_right _ pad),ord,?_⟩
  intro B hb C hc same
  apply List.map_congr_left
  intro w hw
  obtain ⟨a,d,ha,hd,bd,eq⟩ := rep (absorb w).2 (List.mem_map_of_mem hw)
  rw [(absorb_spec w).2,(absorb_spec w).2,eq,eq,dec B hb C hc same a d ha hd bd]

/-- Periodic separation for all list lengths and repeated unary reads. -/
theorem periodic (ws : List (Word I Bool M)) (nonempty : 0 < ws.length)
    (law : ∀ z : M, z^(n+e) = z^n) (he : 0 < e) (hp : 0 < p) (cop : Nat.Coprime e p)
    (f : ZMod p → Bool) (live : ∃ a b, f a ≠ f b)
    (ht : 0 < t) (hl : L = e*e+e+p) (scales : J = 64 * Fintype.card M * t)
    (hr : 32*t ≤ R) (base : 144*L*Fintype.card M*t^2*Fintype.card M^t ≤ R)
    (light : ∀ i, (ws.flatMap sites).count i ≤ t)
    (exactness : ∀ x y : I → Bool, ws.map (value x) = ws.map (value y) →
      f ↑(bits x).card = f ↑(bits y).card) : Fintype.card I < ws.length * R^J := by
  by_contra! large
  have pos : 0 < R := by omega
  have big := (Nat.le_mul_of_pos_left (R^J) nonempty).trans large
  let _ := Fintype.card_pos_iff.mp ((pow_pos pos J).trans_le big)
  obtain ⟨j,hj,x,U,Q,flat,size,bill,_,ord,dec⟩ := lists ws law ht (by omega : 0 < L)
    scales hr base large light
  have cap := periodic_price U Q x flat he hp cop (fun q hq => (ord q hq).2.1) f live
    (fun B hb C hc same => exactness _ _ (dec B hb C hc same))
  have minsize : L ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 48*t*R^j*Fintype.card M^t by positivity)
    calc
      _ = (48*L*t*Fintype.card M^t)*R^j := by ring
      _ ≤ (144*L*Fintype.card M*t^2*Fintype.card M^t)*R^j := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
        rw [pow_two,← mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right L (by decide : 48 ≤ 144)).trans
          ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_right _ ht)))
      _ ≤ R*R^j := Nat.mul_le_mul_right _ base
      _ = R^(j+1) := (pow_succ' R j).symm
      _ ≤ R^J := Nat.pow_le_pow_right pos hj
      _ ≤ _ := big.trans size
  cases h : Q.card with
  | zero => rw [h,mul_zero,zero_add,mul_one] at cap; omega
  | succ k =>
    rw [h,Nat.mul_succ] at bill
    rw [h,mul_add,← mul_assoc,Nat.mul_succ,mul_one] at cap
    have := Nat.mul_le_mul_right k (show e*e ≤ L by omega)
    omega

#print axioms lists
#print axioms periodic
end MonoidRestrictions.Physical
