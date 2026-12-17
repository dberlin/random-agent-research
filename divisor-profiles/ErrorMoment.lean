module
public import ErrorMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles.Error
open Finset
open scoped Classical
noncomputable section
variable {A P : Finset ℕ} {d p q n l : ℕ}

def errors (P A : Finset ℕ) (j c : ℕ) := A.filter (fun a => ∃ p ∈ P, p ∣ c+2^j*a)

def total (P A : Finset ℕ) (j c : ℕ) := ∑ d ∈ moduli P, score A j d c

private theorem pair_upper (A : Finset ℕ) (j c : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    hit A j (p*q) c ≤ (A.card:ℝ)*(1/(p:ℝ))*(1/(q:ℝ)) + score A j p c*(1/(q:ℝ)) +
      (1/(p:ℝ))*score A j q c + score A j (p*q) c := by
  have pp := hp.pos; have qp := hq.pos
  have a := (abs_le.mp (score_single A j c hp).le).2
  have b := (abs_le.mp (score_single A j c hq).le).2
  have e := score_eq A j (p*q) c
  rw [pair_amp _ _ _ hp hq ne,Complex.norm_real,Real.norm_eq_abs,Nat.cast_mul] at e
  have u := (abs_le.mp e.ge).2
  field_simp at a b ⊢
  linarith only [a,b,u]

private theorem pair_cost (h : Band P n l) (A : Finset ℕ) (j c : ℕ) :
    (∑ t ∈ P.offDiag, score A j (t.1*t.2) c) ≤ 2*total P A j c := by
  let U := P.offDiag.filter (fun t => t.1 < t.2)
  let V := P.offDiag.filter (fun t => t.2 < t.1)
  let prod : ℕ × ℕ → ℕ := fun t => t.1*t.2
  have inj : Set.InjOn prod U := by
    rintro ⟨a,b⟩ ha ⟨u,v⟩ hu eq
    obtain ⟨a1,ab⟩ := mem_filter.mp ha
    obtain ⟨u1,uv⟩ := mem_filter.mp hu
    obtain ⟨aa,ba,_⟩ := mem_offDiag.mp a1
    obtain ⟨ua,va,_⟩ := mem_offDiag.mp u1
    change a*b = u*v at eq
    change a < b at ab; change u < v at uv
    have pa := h.prime a aa
    have dvd : a ∣ u*v := eq ▸ dvd_mul_right _ _
    rcases pa.dvd_mul.mp dvd with l|l
    · have : a = u := (Nat.prime_dvd_prime_iff_eq pa (h.prime u ua)).mp l
      subst u; rw [Nat.eq_of_mul_eq_mul_left pa.pos eq]
    · have : a = v := (Nat.prime_dvd_prime_iff_eq pa (h.prime v va)).mp l
      subst v; rw [mul_comm u] at eq; have := Nat.eq_of_mul_eq_mul_left pa.pos eq; omega
  have f (a : ℕ × ℕ) : score A j (a.1*a.2) c = score A j (prod a) c := rfl
  have le : (∑ t ∈ U, score A j (t.1*t.2) c) ≤ total P A j c := by
    simp only [f]
    rw [← sum_image (f := fun d => score A j d c) inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => score_pos _ _ _ _)
    intro i hi; obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp ht).1)
  have swap : (∑ t ∈ V, score A j (t.1*t.2) c) = ∑ t ∈ U, score A j (t.1*t.2) c := by
    apply sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
    · simp
    · simp
    · intro t _; simp [mul_comm]
    · simp [U,V,mem_offDiag]; aesop
    · simp [U,V,mem_offDiag]; aesop
  have eq : P.offDiag = U ∪ V := by
    ext t; simp only [U,V,mem_filter,mem_union]
    constructor
    · intro ht; rcases lt_or_gt_of_ne (mem_offDiag.mp ht).2.2 with e|e
      · exact .inl ⟨ht,e⟩
      · exact .inr ⟨ht,e⟩
    · exact Or.rec And.left And.left
  have dis : Disjoint U V := disjoint_left.mpr fun t ht hu =>
    (mem_filter.mp ht).2.not_ge (mem_filter.mp hu).2.le
  rw [eq,sum_union dis,swap,two_mul]
  exact add_le_add le le

private theorem pair_sum (h : Band P n l) (A : Finset ℕ) (j c : ℕ) :
    (∑ t ∈ P.offDiag, hit A j (t.1*t.2) c) ≤ (A.card:ℝ)*mass P^2 +
      (2*mass P+2)*total P A j c := by
  let g := fun t : ℕ × ℕ => (A.card:ℝ)*(1/(t.1:ℝ))*(1/(t.2:ℝ)) +
      score A j t.1 c*(1/(t.2:ℝ)) + (1/(t.1:ℝ))*score A j t.2 c
  have all : (∑ t ∈ P.offDiag, g t) ≤ ∑ t ∈ P ×ˢ P, g t := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht; obtain ⟨a,b,_⟩ := mem_offDiag.mp ht; exact mem_product.mpr ⟨a,b⟩
    · intro t _ _; unfold g score; positivity
  have up : (∑ t ∈ P.offDiag, hit A j (t.1*t.2) c) ≤
      ∑ t ∈ P.offDiag, (g t + score A j (t.1*t.2) c) := by
    apply sum_le_sum; intro t ht
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp ht
    exact pair_upper _ _ _ (h.prime _ a) (h.prime _ b) ne
  rw [sum_add_distrib] at up
  apply (up.trans (add_le_add all (pair_cost h A j c))).trans
  have le : (∑ p ∈ P, score A j p c) ≤ total P A j c :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => score_pos _ _ _ _)
  have eq : (∑ t ∈ P ×ˢ P, g t) = (A.card:ℝ)*mass P^2 + 2*mass P*(∑ p ∈ P, score A j p c) := by
    simp only [g,sum_product,sum_add_distrib,← mul_sum,← sum_mul,mass]; ring
  rw [eq]; linarith only [mul_le_mul_of_nonneg_left le (mass_nonneg P)]

private def yes (p x : ℕ) : ℝ := if p ∣ x then 1 else 0

private theorem bonferroni (h : Band P n l) (A : Finset ℕ) (j c : ℕ) :
    (1+2*mass P)*(∑ p ∈ P, hit A j p c) - (∑ t ∈ P.offDiag, hit A j (t.1*t.2) c) ≤
      (1+mass P)^2*(errors P A j c).card := by
  let N (a : ℕ) := c+2^j*a
  have eq (d : ℕ) : hit A j d c = ∑ a ∈ A, yes d (N a) := by simp [hit,yes,N]
  have pair (t) (ht : t ∈ P.offDiag) (a : ℕ) :
      yes (t.1*t.2) (N a) = yes t.1 (N a)*yes t.2 (N a) := by
    obtain ⟨u,v,ne⟩ := mem_offDiag.mp ht
    have co := (Nat.coprime_primes (h.prime _ u) (h.prime _ v)).mpr ne
    have e : t.1*t.2 ∣ N a ↔ t.1 ∣ N a ∧ t.2 ∣ N a :=
      ⟨fun dv => ⟨dvd_of_mul_right_dvd dv,dvd_of_mul_left_dvd dv⟩,fun dv => co.mul_dvd_of_dvd_of_dvd dv.1 dv.2⟩
    by_cases u : t.1 ∣ N a <;> by_cases v : t.2 ∣ N a <;> simp [yes,e,u,v]
  have e : ((errors P A j c).card:ℝ) = ∑ a ∈ A, if ∃ p ∈ P, p ∣ N a then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp [errors,N]
  simp only [eq,e]
  rw [sum_comm,sum_comm (s := P.offDiag),mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum; intro a _
  let z := ∑ p ∈ P, yes p (N a)
  have sqz : z^2 = z + ∑ t ∈ P.offDiag, yes (t.1*t.2) (N a) := by
    rw [sq,show z*z = ∑ t ∈ P ×ˢ P, yes t.1 (N a)*yes t.2 (N a) by rw [sum_product]; exact sum_mul_sum _ _ _ _,
      ← diag_union_offDiag,sum_union (disjoint_diag_offDiag P)]
    apply congrArg₂ (·+·)
    · rw [diag,sum_map]
      exact sum_congr rfl fun p _ => by by_cases e : p ∣ N a <;> simp [Function.diag,yes,e]
    · exact sum_congr rfl fun t ht => (pair t ht a).symm
  split
  · rw [mul_one]; change (1+2*mass P)*z-_ ≤ _; linarith only [sqz,sq_nonneg (z-(1+mass P))]
  · rename_i no
    have hz : z = 0 := sum_eq_zero fun p hp => ite_eq_right (fun dv => no ⟨p,hp,dv⟩)
    change (1+2*mass P)*z-_ ≤ _; rw [hz] at sqz ⊢; linarith

theorem error_bound (h : Band P n l) (A : Finset ℕ) (j c : ℕ) :
    (mass P + mass P^2)*A.card ≤ (1+mass P)^2*(errors P A j c).card + (3+4*mass P)*total P A j c := by
  have lower : (A.card:ℝ)*mass P - total P A j c ≤ ∑ p ∈ P, hit A j p c := by
    have le : (∑ p ∈ P, score A j p c) ≤ total P A j c :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => score_pos _ _ _ _)
    apply (sub_le_sub_left le _).trans
    rw [mass,mul_sum,← sum_sub_distrib]
    apply sum_le_sum; intro p hp
    rw [← div_eq_mul_one_div]
    linarith only [(abs_le.mp (score_single A j c (h.prime _ hp)).le).1]
  linarith only [bonferroni h A j c,pair_sum h A j c,mul_le_mul_of_nonneg_left lower
    (show 0 ≤ 1+2*mass P by linarith [mass_nonneg P])]

#print axioms error_bound
end
end DivisorProfiles.Error
