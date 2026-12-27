module

public import RankCube

@[expose] public section
noncomputable section
namespace PartitionRank.Cube
open Classical Finset MvPolynomial

variable {I X F : Type*} [DecidableEq I] [Field F] [Fintype X]

abbrev Poly (I X F : Type*) [Field F] := MvPolynomial (I × X) F

def ray (z : I → X → F) (t : Finset I) : Poly I X F →+* Polynomial F :=
  eval₂Hom Polynomial.C fun a => if a.1 ∈ t then Polynomial.C (z a.1 a.2) * Polynomial.X else 0

def jet (z : I → X → F) : List I → Poly I X F → F
  | [], p => eval 0 p
  | i :: s, p => ∑ x, z i x * jet z s (pderiv (i,x) p)

omit [DecidableEq I] in
theorem jet_add (z : I → X → F) (s : List I) (p q : Poly I X F) :
    jet z s (p+q) = jet z s p + jet z s q := by
  induction s generalizing p q with
  | nil => exact map_add _ _ _
  | cons i s ih => simp only [jet,map_add,ih,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem jet_zero (z : I → X → F) (s : List I) : jet z s 0 = 0 := by
  induction s with
  | nil => exact map_zero _
  | cons i s ih => simp [jet,ih]

theorem jet_var (z : I → X → F) (s : List I) (hs : s.Nodup) (p : Poly I X F) (i : I) (x : X) :
    jet z s (p * MvPolynomial.X (i,x)) = if i ∈ s then z i x * jet z (s.erase i) p else 0 := by
  induction s generalizing p with
  | nil => simp [jet]
  | cons j s ih =>
    obtain ⟨hj,nd⟩ := List.nodup_cons.mp hs
    rw [jet]
    by_cases e : j = i
    · subst j
      have eq (y : X) : p * pderiv (i,y) (MvPolynomial.X (i,x)) = if x = y then p else 0 := by
        by_cases h : x = y <;> simp [h]
      simp only [pderiv_mul,eq,jet_add,ih nd,hj,↓reduceIte,zero_add]
      simp [apply_ite (jet z s),jet_zero,mul_ite]
    · have ne (y : X) : (i,x) ≠ (j,y) := fun h => e (congrArg Prod.fst h).symm
      have eq (y : X) : pderiv (j,y) (MvPolynomial.X (i,x) : Poly I X F) = 0 :=
        pderiv_X_of_ne (ne y)
      simp only [pderiv_mul,eq,mul_zero,add_zero,ih nd,List.mem_cons,Ne.symm e,false_or,
        List.erase_cons_tail (by simpa using e : ¬ (j == i) = true)]
      by_cases hi : i ∈ s
      · simp only [hi,↓reduceIte,jet,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · simp [hi]

omit [Fintype X] in
theorem ray_var (z : I → X → F) (p : Poly I X F) (i : I) (x : X) :
    (fun t => ray z t (p * MvPolynomial.X (i,x))) = fun t =>
      (Polynomial.C (z i x) * Polynomial.X) * force i (fun u => ray z u p) t := by
  funext t
  by_cases h : i ∈ t
  · simp [ray,force,h]; ring
  · simp [ray,force,h]

omit [Fintype X] in
private theorem step (a : F) (p : Polynomial F) (n : ℕ) :
    (Polynomial.C a * Polynomial.X * p).coeff (n+1) = a * p.coeff n := by
  rw [mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]

/-- Inclusion-exclusion on lines, at precisely the first possible degree.
Coordinates already present in `B` do not affect that coefficient. -/
theorem jets (z : I → X → F) (p : Poly I X F) (s : List I) (hs : s.Nodup) (B : Finset I)
    (dis : ∀ i ∈ s, i ∉ B) (n : ℕ) (hn : n ≤ s.length) :
    (diff s (fun t => ray z t p) B).coeff n = if n = s.length then jet z s p else 0 := by
  induction p using MvPolynomial.induction_on generalizing n s B with
  | C a =>
    have e (t : Finset I) : ray z t (C a) = Polynomial.C a := by simp [ray]
    simp only [e,constant]
    cases s with
    | nil => simp [jet,Polynomial.coeff_C]
    | cons i s => simp [jet,jet_zero]
  | add p q hp hq =>
    simp only [map_add,add,Polynomial.coeff_add,hp _ hs _ dis _ hn,hq _ hs _ dis _ hn,jet_add]
    split <;> simp
  | mul_X p a ih =>
    obtain ⟨i,x⟩ := a
    rw [ray_var,scale,jet_var _ _ hs]
    by_cases hi : i ∈ s
    · rw [present _ hs _ _ hi (dis i hi),ite_eq_left hi]
      have nd := hs.erase i
      have dis' (j) (hj : j ∈ s.erase i) : j ∉ insert i B := by
        obtain ⟨ne,mem⟩ := (List.Nodup.mem_erase_iff hs).mp hj
        simp [ne,dis j mem]
      have len : (s.erase i).length + 1 = s.length := by
        rw [List.length_erase_of_mem hi]; have := List.length_pos_of_mem hi; omega
      cases n with
      | zero =>
        rw [ite_eq_right (by omega : 0 ≠ s.length)]
        simp
      | succ m => rw [step,ih _ nd _ dis' m (by omega),← len]; simp [mul_ite]
    · rw [absent _ _ _ hi,ite_eq_right hi]
      by_cases hb : i ∈ B
      · rw [ite_eq_left hb]
        cases n with
        | zero => simp
        | succ m => rw [step,ih _ hs _ dis _ (by omega),ite_eq_right (by omega : m ≠ s.length)]; simp
      · simp [hb]

end PartitionRank.Cube
end
