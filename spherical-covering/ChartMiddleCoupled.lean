module

public import ChartMiddleRegularPower
public import ChartHighQuotientPoly

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMiddle.Coupled
open ChartGaussian ChartGaussian.Moments ChartQuotient ChartMiddle.Cost Finset
open Regular (Shape)

abbrev Table := ℕ → Bool → Pattern → Ball

def Active (n m : ℕ) (p : Pattern) :=
  m ≤ n ∧ n+p.sum ≤ m+6 ∧ (m+p.sum)%2 = n%2

instance (n m : ℕ) (p : Pattern) : Decidable (Active n m p) := by unfold Active; infer_instance

def Seed (n : ℕ) (b : Table) (F : Base) (z a c : ℝ) :=
  ∀ m, m ≤ n → n ≤ m+6 → m%2 = n%2 → ∀ j, (b m j []).Has z (c*F (1-a) a m j)

/-- The standard list sorts are opaque across module boundaries. -/
def push (x : ℕ) : Pattern → Pattern
  | [] => [x]
  | y::ys => if y ≤ x then x::y::ys else y::push x ys

def norm : Pattern → Pattern
  | [] => []
  | x::xs => push x (norm xs)

lemma push_perm (x : ℕ) (p : Pattern) : (push x p).Perm (x::p) := by
  induction p with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [push]
    split
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

lemma norm_perm (p : Pattern) : (norm p).Perm p := by
  induction p with
  | nil => exact .refl _
  | cons x xs ih => exact (push_perm _ _).trans (ih.cons _)

def drop (p : Pattern) (e : ℕ) := norm (Regular.lower p e)

variable {n m d : ℕ} {j : Bool} {v : Fin m → ℕ} {i : Fin m} {p : Pattern}
  {z x y a c : ℝ} {A B : Ball} {b : Table} {F : Base}

lemma sorted (p : Pattern) : (norm p).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  have hp (x : ℕ) (ys : Pattern) (h : ys.Pairwise (· ≥ ·)) : (push x ys).Pairwise (· ≥ ·) := by
    induction ys with
    | nil => simp [push]
    | cons y ys ih =>
      rw [push]
      obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
      split
      · next hxy =>
        refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨hl,hr⟩⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hxy
        · exact (hl _ ht).trans hxy
      · next hxy =>
        refine List.pairwise_cons.mpr ⟨?_,ih hr⟩
        intro t ht
        rcases List.mem_cons.mp ((push_perm x ys).mem_iff.mp ht) with rfl|ht
        · exact (lt_of_not_ge hxy).le
        · exact hl _ ht
  induction p with
  | nil => exact .nil
  | cons x xs ih => exact hp _ _ ih

lemma drop_shape (hs : Shape v p) (hi : v i ≠ 0) : Shape (Moments.down v i) (drop p (v i)) := by
  have h := hs.down hi
  have he : (drop p (v i)).Perm (Regular.lower p (v i)) := norm_perm _
  exact ⟨fun t ht => h.positive t (he.mem_iff.mp ht),fun f => by
    rw [h.total,(he.map f).sum_eq,he.length_eq]⟩

lemma sum_eq (hs : Shape v p) : (∑ i, v i) = p.sum := by
  have eq := hs.total Nat.cast
  simp only [Nat.cast_zero,mul_zero,add_zero,← Nat.cast_list_sum,← Nat.cast_sum] at eq
  exact_mod_cast eq

/-- The zero sources share a polynomial; do not duplicate it `m` times. -/
def total (m : ℕ) (p : Pattern) (f : ℕ → Ball) :=
  (p.foldr (fun e a => (f e).add a) (Ball.scalar 0)).add
    ((Ball.scalar (m-p.length)).mul (f 0))

lemma fold (f : ℕ → Ball) (p : Pattern) :
    (p.foldr (fun e a => (f e).add a) (Ball.scalar 0)).poly.eval z =
      (p.map (fun e => (f e).poly.eval z)).sum ∧
    (p.foldr (fun e a => (f e).add a) (Ball.scalar 0)).err = (p.map (fun e => (f e).err)).sum := by
  induction p with
  | nil => simp [Ball.scalar,Ball.exactPoly]
  | cons e p ih =>
    rw [List.foldr_cons,Ball.add]
    simp only [Polynomial.eval_add,List.map_cons,List.sum_cons,ih.1,ih.2,and_self]

lemma total_has {f : ℕ → Ball} {g : Fin m → ℝ} (hs : Shape v p) (hm : p.length ≤ m)
    (h : ∀ i, (f (v i)).Has z (g i)) : (total m p f).Has z (∑ i, g i) := by
  have hl := (abs_sum_le_sum_abs (fun i => g i-(f (v i)).poly.eval z) univ).trans
    (sum_le_sum (fun i _ => h i))
  rw [sum_sub_distrib,hs.total (fun e => (f e).poly.eval z),hs.total (fun e => (f e).err)] at hl
  have hw : ChartQuotient.weight (Polynomial.C ((m:ℝ)-p.length)) = (m:ℝ)-p.length := by
    have h' := ChartHighQuotient.weight_cons ((m:ℝ)-p.length) 0
    simpa only [mul_zero,add_zero,ChartHighQuotient.weight_zero,
      abs_of_nonneg (sub_nonneg.mpr (show (p.length:ℝ) ≤ m by exact_mod_cast hm))] using h'
  rw [Ball.Has,total,Ball.add,Ball.mul]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,(fold (z := z) f p).1,(fold (z := z) f p).2]
  simpa only [Ball.scalar,Ball.exactPoly,Polynomial.eval_C,zero_mul,zero_add,add_zero,hw] using hl

def src (b : Table) (m : ℕ) (j : Bool) (p : Pattern) (e : ℕ) :=
  if e = 0 then (b m j p).sub (if j then b m false p else Ball.scalar 0)
  else (Ball.scalar e).mul (b (m+1) j (drop p e))

def pivotBall (A : Ball) (m : ℕ) := (Ball.scalar 1).add ((Ball.scalar m).mul A)

def den (A : Ball) (m : ℕ) := ((Ball.scalar 1).sub A).mul (pivotBall A m)

def num (b : Table) (A : Ball) (m : ℕ) (j : Bool) (p : Pattern) (e : ℕ) :=
  let q := drop p e
  let f := src b m j q
  ((pivotBall A m).mul (f (e-1))).sub (A.mul (total (m+1) q f))

def Close (N D P : Ball) : Prop :=
  0 < D.lower ((-1+1)/2) ((1- -1)/2) ∧
  (N.sub (D.mul (Ball.exactPoly P.poly))).upperAbs ((-1+1)/2) ((1- -1)/2) ≤
    D.lower ((-1+1)/2) ((1- -1)/2)*P.err

lemma Close.sound {N D P : Ball} (h : Close N D P) (hz : |z| ≤ 1)
    (hn : N.Has z x) (hd : D.Has z y) : P.Has z (x/y) := by
  have he : z = (-1+1)/2+(1- -1)/2*z := by ring
  have hp := (hd.bounds hz he).1
  have hy := h.1.trans_le hp
  have hP : (Ball.exactPoly P.poly).Has z (P.poly.eval z) := by simp [Ball.exactPoly,Ball.Has]
  have hu := ((hn.sub (hd.mul hP hz)).bounds hz he).2.trans h.2
  have h₀ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hu) h.1
  rw [Ball.Has,div_sub' hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy,mul_comm P.err]
  exact hu.trans (mul_le_mul_of_nonneg_right hp h₀)

def Checked (n : ℕ) (b : Table) (A : Ball) : Prop :=
  ∀ m p, Active n (m+1) p → p.SortedGE → (∀ x ∈ p, 0 < x) → ∀ j e, e ∈ p →
    Close (num b A m j p e) (den A m) (b (m+1) j p)

lemma length_le (hs : Shape v p) (ha : Active n m p) (hn : 6 ≤ n) : p.length ≤ m := by
  have hh : p.length ≤ p.sum := by
    have hp := hs.positive
    clear hs ha
    induction p with
    | nil => exact le_rfl
    | cons e p ih =>
      have h₁ := hp e List.mem_cons_self
      have h₂ := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.length_cons,List.sum_cons]; omega
  unfold Active at ha; omega

/-- At fixed `z`, the residual tests enclose every legal pivot, irrespective
of the coordinate order used by the analytic recurrence. -/
lemma checked_iterate (hc : Checked n b A) (hn : 6 ≤ n) (hz : |z| ≤ 1)
    (ha : A.Has z a) (h₀ : 0 ≤ a) (h₁ : a < 1) (hb : Seed n b F z a c)
    (hs : Shape v p) (hp : p.SortedGE) (he : Active n m p) (hd : p.sum ≤ d) (j : Bool) :
    (b m j p).Has z (c*iterate F (1-a) a d m j v) := by
  induction d generalizing m p j with
  | zero =>
    have h : p = [] := by by_contra hh; exact (List.sum_pos p hs.positive hh).not_ge hd
    subst p
    exact hb m he.1 (by unfold Active at he; omega) (by simpa using he.2.2) j
  | succ d ih =>
    cases m with
    | zero =>
      have h := length_le hs he hn
      have hx := List.eq_nil_of_length_eq_zero (by omega : p.length = 0)
      subst p
      exact hb 0 he.1 (by unfold Active at he; omega) (by simpa using he.2.2) j
    | succ m =>
      rw [iterate,step]
      by_cases h : ∃ i, v i ≠ 0
      · let i := pivot v h
        let q := Moments.down v i
        have hi : v i ≠ 0 := pivot_ne _ _
        have hq : Shape q (drop p (v i)) := drop_shape hs hi
        have ht : (drop p (v i)).sum + 1 = p.sum := by
          rw [← sum_eq hs,← sum_eq hq]; exact Regular.down_sum hi
        let T := iterate F (1-a) a d
        let f := src b m j (drop p (v i))
        have hsource (l : Fin (m+1)) : (f (q l)).Has z (c*sourceOf T j q l) := by
          unfold f src sourceOf
          split
          · next hl =>
            have hm : Active n m (drop p (v i)) := by unfold Active at *; omega
            have hx (j') := ih (hq.omit hl) (sorted _) hm (by omega) j'
            rw [mul_sub]
            apply (hx j).sub
            split
            · exact hx false
            · rw [mul_zero]; exact Ball.scalar_has _ _
          · next hl =>
            have hq' := drop_shape hq hl
            have hh : (drop (drop p (v i)) (q l)).sum + 1 = (drop p (v i)).sum := by
              rw [← sum_eq hq,← sum_eq hq']; exact Regular.down_sum hl
            have hm : Active n (m+1) (drop (drop p (v i)) (q l)) := by unfold Active at *; omega
            rw [mul_left_comm]
            exact (Ball.scalar_has _ _).mul (ih hq' (sorted _) hm (by omega) j) hz
        have hs₁ := hsource i
        rw [show q i = v i-1 by simp [q,Moments.down]] at hs₁
        have hs₂ := total_has hq (by
          have hh : (drop p (v i)).length ≤ p.length := by
            rw [drop,(norm_perm _).length_eq]
            have hx := (List.perm_cons_erase (hs.mem hi)).length_eq
            unfold Regular.lower; split <;> simp only [List.length_cons] at * <;> omega
          exact hh.trans (length_le hs he hn)) hsource
        have hB := (Ball.scalar_has z 1).add ((Ball.scalar_has z m).mul ha hz)
        have hD := ((Ball.scalar_has z 1).sub ha).mul hB hz
        have hN := (hB.mul hs₁ hz).sub (ha.mul hs₂ hz)
        have hh := (hc m p he hp hs.positive j _ (hs.mem hi)).sound hz hN hD
        rw [dite_eq_left h]
        convert hh using 1
        rw [← mul_sum,show 1-a+(m+1:ℝ)*a = 1+m*a by ring]
        have h₁' : 0 < 1-a := by linarith
        have h₂' : 0 < 1+(m:ℝ)*a := by positivity
        dsimp only [i,T,q]
        field_simp
      · rw [dite_eq_right h]
        obtain rfl := hs.empty h
        exact hb _ he.1 (by unfold Active at he; omega) (by simpa using he.2.2) j

end SphericalCovering.ChartMiddle.Coupled
end
