module

public import PromiseSharpPath

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G N : ℕ}

def factorAt (i j : Fin G) (x : ℝ) : ℝ :=
  if j = i then Real.sin x else if j < i then Real.cos x else 1

lemma factorization (θ : Fin G → ℝ) (i : Fin G) :
    route θ i = amp G * ∏ j, factorAt i j (θ j) := by
  rw [route,← mul_prod_erase _ _ (mem_univ i),show factorAt i i (θ i) = Real.sin (θ i) by simp [factorAt]]
  have eq : before i = (univ.erase i).filter (· < i) := by
    ext j
    simp only [before,mem_filter,mem_erase,mem_univ,true_and,and_true]
    exact ⟨fun h => ⟨h.ne,h⟩,And.right⟩
  rw [eq,prod_filter]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp [factorAt,(mem_erase.mp hj).1]

lemma cos_band : Band 1 (fun x => (Real.cos x:ℂ)) := by
  have a : Band 1 (wave (-1)) := Band.basic _ (by norm_num)
  have b : Band 1 (wave 1) := Band.basic _ (by norm_num)
  have e : (fun x => (Real.cos x:ℂ)) = fun x => (1/2:ℂ)*(wave (-1) x + wave 1 x) := by
    funext x
    simp only [Complex.ofReal_cos,Complex.cos,wave,unitPhase,Int.cast_neg,Int.cast_one,
      one_mul,neg_mul,Complex.ofReal_neg]
    ring
  rw [e]
  exact Band.scale _ (Band.add a b)

def column (α : Fin G → ℕ) (r : Fin G) (t : ℝ) := ∏ i, (factorAt i r t:ℂ)^α i

lemma column_band (α : Fin G → ℕ) (r : Fin G) :
    Band (∑ i ∈ univ.filter (r ≤ ·), α i) (column α r) := by
  rw [sum_filter]
  apply Band.prod univ (fun i => if r ≤ i then α i else 0) (fun i t => (factorAt i r t:ℂ)^α i)
  intro i
  rcases lt_trichotomy r i with lt|eq|gt
  · simpa [factorAt,lt,lt.ne,lt.le] using cos_band.pow (α i)
  · subst i
    simpa [factorAt] using (sine_band 1).pow (α r)
  simpa [factorAt,gt.ne',gt.not_ge,gt.not_gt] using Band.one

abbrev Mesh (G N : ℕ) := Fin G → Option (Fin N)

def sigma (s : Mesh G N) := ∏ i, weights N (counts i) (s i)

def theta (s : Mesh G N) (i : Fin G) := pointAngle N (s i)

lemma expand (s : Mesh G N) (α : Fin G → ℕ) :
    sigma s * (∏ i, (route (theta s) i:ℂ)^α i) =
      (∏ i, (amp G:ℂ)^α i) * ∏ r, weights N (counts r) (s r) * column α r (theta s r) := by
  simp only [factorization,Complex.ofReal_mul,Complex.ofReal_prod,mul_pow,← prod_pow,
    sigma,column,prod_mul_distrib]
  rw [prod_comm (f:=fun i j => (factorAt i j (theta s j):ℂ)^α i)]
  ring

theorem vanish (wide : ∀ i : Fin G, 6*counts i ≤ N) (α : Fin G → ℕ) (r : Fin G)
    (low : ∑ i ∈ univ.filter (r ≤ ·), α i ≤ counts r) :
    ∑ s : Mesh G N, sigma s * ∏ i, (route (theta s) i:ℂ)^α i = 0 := by
  simp_rw [expand _ α,theta]
  rw [← mul_sum,← Fintype.prod_sum (κ:=fun _ => Option (Fin N))
    (fun i z => weights N (counts i) z * column α i (pointAngle N z))]
  have p : 0 < counts r := (by have := (scales (Nat.zero_lt_of_lt r.isLt)).lower r; omega)
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ r)
  rw [mesh_eval,Band.reproduce p (wide r) (column_band α r) (by omega),sub_self]

end PartialComposition.Sharp
