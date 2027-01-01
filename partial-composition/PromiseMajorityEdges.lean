module

public import PromiseMajorityIdentity
public import SliceEdges

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open Unbounded.SliceEdge
variable {m n : ℕ}

def test (n : ℕ) (b : Bool) (x : Cube (Fin n)) :=
  if x ∈ layer n b then 1 / Real.sqrt (layer n true).card else 0

lemma test_norm (hm : 1 ≤ m) (b : Bool) : ∑ x, test (2*m-1) b x ^ 2 = 1 := by
  obtain ⟨p,q⟩ := layer_size hm
  have e : ((layer (2*m-1) b).card:ℝ) = (layer (2*m-1) true).card := by
    cases b
    · exact q.symm
    rfl
  simp only [test,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,div_pow,one_pow,Real.sq_sqrt p.le,e]
  field_simp

private def entry {ι : Type} [Fintype ι] (s t : Cube ι) (i : ι) : ℝ :=
  if ∀ j, j ≠ i → s j = t j then 1/2 else 0

private lemma entry_nn {ι : Type} [Fintype ι] (s t : Cube ι) (i : ι) : 0 ≤ entry s t i := by
  unfold entry
  split
  · norm_num
  exact le_rfl

private lemma entry_hit {ι : Type} [Fintype ι] (s t : Cube ι) (i : ι)
    (h : ∀ j, j ≠ i → s j = t j) : entry s t i = 1/2 := by
  rw [entry,ite_eq_left h]

private lemma adjacency_sum {ι : Type} [Fintype ι] (s t : Cube ι) :
    Spectral.adjacency (fun _ => 1/2) s t = ∑ i, entry s t i := rfl

private lemma adjacency_nn {ι : Type} [Fintype ι] (s t : Cube ι) :
    0 ≤ Spectral.adjacency (fun _ => 1/2) s t := by
  rw [adjacency_sum]
  exact sum_nonneg fun i _ => entry_nn s t i

lemma row (hm : 1 ≤ m) (s : Cube (Fin (2*m-1))) (hs : s ∈ layer (2*m-1) false) :
    m/2 ≤ ∑ t ∈ layer (2*m-1) true, Spectral.adjacency (fun _ => 1/2) s t := by
  let T := layer (2*m-1) true
  simp_rw [adjacency_sum]
  rw [sum_comm]
  have e : (m:ℝ)/2 = ∑ _i ∈ majority s false, (1/2:ℝ) := by
    rw [sum_const,count hm hs,nsmul_eq_mul]; ring
  rw [e]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ t ∈ T, entry s t i)
    (subset_univ (majority s false)) (fun i _ _ => sum_nonneg fun t _ => entry_nn s t i))
  apply sum_le_sum
  intro i hi
  have hit : flip s i ∈ T := by
    have si := (mem_filter.mp hi).2
    have sm := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e (j) : sgn (flip s i j) = sgn (s j) + if j = i then 2 else 0 := by
      by_cases h : j = i
      · subst j; norm_num [Unbounded.SliceEdge.flip,si,sgn]
      simp [Unbounded.SliceEdge.flip,h]
    simp only [e,sum_add_distrib,sm]
    norm_num [sgn]
  apply le_trans _ (single_le_sum (f:=fun t => entry s t i) (fun t _ => entry_nn s t i) hit)
  exact (entry_hit s (flip s i) i (by intro j hj; simp [Unbounded.SliceEdge.flip,hj])).ge

lemma middle_form (hm : 1 ≤ m) (F : Cube (Fin (2*m-1)) → ℝ)
    (neg : ∀ x ∈ layer (2*m-1) false, F x ≤ -(1/3))
    (pos : ∀ x ∈ layer (2*m-1) true, 1/3 ≤ F x) :
    m/3 ≤ ∑ s, ∑ t, test (2*m-1) false s * test (2*m-1) true t *
      Spectral.adjacency (fun _ => 1/2) s t * (F t - F s) := by
  let c := ((layer (2*m-1) true).card:ℝ)
  obtain ⟨cp,eq⟩ := layer_size hm
  have cp' : 0 < c := cp
  have norm : (1/Real.sqrt c)*(1/Real.sqrt c) = 1/c := by rw [← sq,div_pow,one_pow,Real.sq_sqrt cp'.le]
  have e : (m:ℝ)/3 = ∑ _s ∈ layer (2*m-1) false, (1/c)*(m/2)*(2/3) := by
    rw [sum_const,nsmul_eq_mul,← eq]
    change _ = c * _
    field_simp
  rw [e]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (layer (2*m-1) false)) ?_)
  · apply sum_le_sum
    intro s hs
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (row hm s hs) (by positivity : (0:ℝ) ≤ 1/c)) (by norm_num : (0:ℝ) ≤ 2/3))
    rw [mul_sum,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (layer (2*m-1) true)) ?_)
    · apply sum_le_sum
      intro t ht
      rw [test,test,ite_eq_left hs,ite_eq_left ht,norm]
      have a := adjacency_nn s t
      exact mul_le_mul_of_nonneg_left (by linarith only [neg s hs,pos t ht]) (by positivity)
    intro t _ ht
    simp [test,ht]
  intro s _ hs
  simp [test,hs]

end PartialComposition.MajoritySeed
