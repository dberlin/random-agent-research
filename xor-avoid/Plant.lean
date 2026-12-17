module
public import Counts
@[expose] public section
namespace MissingWord.Xor
open Finset Function Filling Polynomial
open scoped Classical
noncomputable section
variable {m n a M r : ℕ} {η b W s : ℝ}

abbrev Draw (a m : ℕ) := Profile (Word a) m

def put (z : Word a) (c : Draw a m) (w : ℝ) := fun x => if x=z then w else ((c x).val:ℝ)

def clean (η : ℝ) (n : ℕ) (z : Word a) (c : Draw a m) : Prop :=
  ∑ x ∈ univ.erase z,((c x).val:ℝ) ≤ (1-2*η)*n

theorem unaltered (z : Word a) (c : Draw a m) (i : Slot m) :
    clean η n z (update c z i) ↔ clean η n z c := by
  unfold clean; rw [sum_congr (s₂ := univ.erase z) rfl (g := fun x => ((c x).val:ℝ))
    (fun x hx => by rw [update_of_ne (mem_erase.mp hx).1])]

theorem put_sum (z : Word a) (c : Draw a m) (w : ℝ) :
    ∑ x,put z c w x = (∑ x ∈ univ.erase z,((c x).val:ℝ)) + w := by
  rw [← sum_erase_add _ (put z c w) (mem_univ z)]
  congr 1
  · exact sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
  · simp [put]

theorem put_ok (hm : (m:ℝ) ≤ η*n) (z : Word a) (c : Draw a m)
    (h : clean η n z c) (i : Slot m) :
    Good (put z c i.val) n ∧ ∑ x,put z c i.val x ≤ (n:ℝ)*(1-η) := by
  have a : (i.val:ℝ) ≤ m := by exact_mod_cast (show i.val ≤ m by omega)
  have q : ∑ x,put z c i.val x ≤ (n:ℝ)*(1-η) := by rw [put_sum]; unfold clean at h; linarith
  refine ⟨⟨fun x => ?_,by linarith [Nat.cast_nonneg (α := ℝ) m]⟩,q⟩
  unfold put; split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

variable (P : Answers n a s W) (C : Counts m)

def weight (η : ℝ) (n : ℕ) (z : Word a) (c : Draw a m) := if clean η n z c then C.wt c else 0

def H (η : ℝ) (w : ℝ) := ∑ z : Word a,∑ c : Draw a m,
  weight C η n z c * response P (put z c w) z

theorem positive (hm : (m:ℝ) ≤ η*n) (i : Slot m) : 0 ≤ H P C η i.val := by
  refine sum_nonneg fun z _ => sum_nonneg fun c _ => ?_
  rw [weight]; split
  · next h => exact mul_nonneg (C.pos _) ((response_bounds P (put_ok hm z c h i).1).1 z)
  · simp

def base (c : Draw a m) := fun x => ((c x).val:ℝ)

def event (η : ℝ) (i : Slot m) (c : Draw a m) :=
  ∑ z,if c z=i ∧ clean η n z c then response P (base c) z else 0

theorem resample (η : ℝ) (i : Slot m) : C.p i * H P C η i.val =
    ∑ c : Draw a m,C.wt c * event P η i c := by
  unfold H event; simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Draw a m))) (t := (univ : Finset (Word a)))]
  refine sum_congr rfl fun z _ => ?_
  let F := fun c : Draw a m => if clean η n z c then response P (base c) z else 0
  have p (c : Draw a m) : base (update c z i) = put z c i.val := by
    funext x; by_cases h : x=z <;> simp [base,put,h]
  rw [← mul_sum,show (∑ c : Draw a m, weight C η n z c * response P (put z c i.val) z) =
      ∑ c : Draw a m,C.wt c * F (update c z i) from sum_congr rfl fun c _ => by
        simp only [F,unaltered,p,weight,ite_mul,mul_ite,zero_mul,mul_zero],C.replace z i F]
  simp [F,ite_and]

theorem event_bounds (hm : (m:ℝ) ≤ η*n) (es : s ≤ 1)
    (i : Slot m) (c : Draw a m) :
    (if i=0 ∧ Counts.total c ≤ (1-2*η)*n then s else 0) ≤ event P η i c ∧
      event P η i c ≤ if i=0 then 1 else 1-s := by
  let S := univ.filter fun z => c z=i ∧ clean η n z c
  have eq : event P η i c = ∑ z ∈ S,response P (base c) z := by rw [event,← sum_filter]
  have low (hc : Counts.total c ≤ (1-2*η)*n) (z : Word a) : clean η n z c := by
    unfold clean; exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity) hc
  rw [eq]
  by_cases empty : S=∅
  · rw [empty,sum_empty]
    constructor
    · split
      · next h =>
          have g : Good (base c) n := ⟨fun x => ⟨_,rfl⟩,by
            change Counts.total c ≤ _; linarith [h.2,Nat.cast_nonneg (α := ℝ) m]⟩
          apply (response_bounds P g).2.2.trans
          apply sum_nonpos; intro z _; split
          · next a =>
              have v : c z=0 := Fin.ext (by simpa [base] using a)
              have u : z ∈ S := mem_filter.mpr ⟨mem_univ _,v.trans h.1.symm,low h.2 z⟩
              simp [empty] at u
          · exact le_rfl
      · exact le_rfl
    · split <;> linarith
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨d,l⟩ := (mem_filter.mp hz).2
  have q := (put_ok hm z c l i).1
  have u : put z c i.val = base c := by funext x; by_cases h : x=z <;> simp [put,base,h,d]
  rw [u] at q
  obtain ⟨pos,tot,good⟩ := response_bounds P q
  have sub : ∑ z ∈ S,response P (base c) z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pos _).trans tot
  have p : 0 ≤ ∑ z ∈ S,response P (base c) z := sum_nonneg fun _ _ => pos _
  rw [← sum_filter] at good
  constructor
  · split
    · next h =>
      apply good.trans
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pos _)
      intro y hy
      have a : c y=0 := Fin.ext (by simpa [base] using (mem_filter.mp hy).2)
      exact mem_filter.mpr ⟨mem_univ _,a.trans h.1.symm,low h.2 y⟩
    · exact p
  · split
    · exact sub
    · next h =>
      let D := univ.filter fun x => base c x = 0
      have dis : Disjoint S D := by
        rw [disjoint_left]; intro y hy hz
        have a : c y=0 := Fin.ext (by simpa [base] using (mem_filter.mp hz).2)
        exact h ((mem_filter.mp hy).2.1.symm.trans a)
      rw [le_sub_iff_add_le]
      apply (add_le_add le_rfl good).trans
      rw [← sum_union dis]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pos _).trans tot

theorem planted (hm : (m:ℝ) ≤ η*n) (es : s ≤ 1) (ss : 0 ≤ s)
    (retained : 1-η ≤ ∑ c : Draw a m,C.wt c * if Counts.total c ≤ (1-2*η)*n then 1 else 0) :
    s*(1-η) ≤ C.p 0 * H P C η 0 ∧ ∀ i : Slot m,C.p i * H P C η i.val ≤ if i=0 then 1 else 1-s := by
  have res := resample P C η 0
  simp only [Fin.val_zero,Nat.cast_zero] at res
  constructor
  · apply (mul_le_mul_of_nonneg_left retained ss).trans
    rw [res,mul_sum]
    apply sum_le_sum; intro c _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (C.pos _)
    simpa using (event_bounds P hm es 0 c).1
  · intro i; rw [resample]
    apply (sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (event_bounds P hm es i c).2 (C.pos c))).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by split <;> linarith) (C.mass (G := Word a)).le

/-- Every term has degree at most its Fourier support, including after
averaging the other letters' counts. -/
theorem spectrum (e : 0<η) (es : η≤1) (hm : (m:ℝ) ≤ η*n) :
    ∃ (f : Word a → Rows n a → ℝ) (t : Word a → Rows n a → ℝ[X]),
      (∀ z, ∑ i,|f z i| ≤ W) ∧
      (∀ z i,(t z i).natDegree ≤ degree n (tests i)) ∧
      (∀ z i (j : Slot m), |(t z i).eval (j.val:ℝ)| ≤ (1-η)^(degree n (tests i))) ∧
      (∀ w,H P C η w = ∑ z,∑ i,f z i * (t z i).eval w) := by
  choose f norm expansion using distribution P
  have pol (z : Word a) (c : Draw a m) (i : Rows n a) : ∃ p : ℝ[X],
      p.natDegree ≤ degree n (tests i) ∧ ∀ w,p.eval w = moment (tests i) (put z c w) := by
    let l := fun x => if x=z then (X : ℝ[X]) else Polynomial.C ((c x).val:ℝ)
    obtain ⟨p,d,h⟩ := polynomial (tests i) l (by intro x; unfold l; split <;> simp)
    exact ⟨(n.descFactorial (degree n (tests i)):ℝ)⁻¹ • p,(natDegree_smul_le ..).trans d,
      fun w => by simp only [moment,eval_smul,h,smul_eq_mul,div_eq_inv_mul]; congr 2; funext x; simp [l,put]; split <;> simp⟩
  choose p d h using pol
  let t := fun (z : Word a) (i : Rows n a) => ∑ c : Draw a m,weight C η n z c • p z c i
  refine ⟨f,t,norm,fun z i => natDegree_sum_le_of_forall_le _ _ fun c _ => (natDegree_smul_le ..).trans (d z c i),?_,?_⟩
  · intro z i j; simp only [t,eval_finsetSum,eval_smul,smul_eq_mul,h]
    have pos : 0 ≤ (1-η)^(degree n (tests i)) := pow_nonneg (by linarith) _
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ c : Draw a m,C.wt c * (1-η)^(degree n (tests i)))
    · apply sum_le_sum; intro c _; unfold weight; split
      · next q =>
        rw [abs_mul,abs_of_nonneg (C.pos c)]
        have u := put_ok hm z c q j
        exact mul_le_mul_of_nonneg_left (moment_bound _ u.1 (by linarith) (by linarith) u.2) (C.pos _)
      · rw [zero_mul,abs_zero]; exact mul_nonneg (C.pos _) pos
    · rw [← sum_mul]; exact mul_le_of_le_one_left pos (C.mass (G := Word a)).le
  · intro w; unfold H; apply sum_congr rfl; intro z _
    simp only [expansion,t,eval_finsetSum,eval_smul,smul_eq_mul,h,mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms planted
#print axioms spectrum
end
end MissingWord.Xor
