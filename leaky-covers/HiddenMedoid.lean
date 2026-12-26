module

public import FacetErosion

@[expose] public section
noncomputable section
namespace LeakyCovers.HiddenMedoid
open Finset FacetErosion
open scoped Classical

variable {X Y Ω G : Type*} [Fintype X] [Fintype Y] [Fintype Ω]

private theorem monoAvg {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem constantAvg [Nonempty X] (v : ℝ) : avg (fun _ : X => v) = v := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem plusAvg (f g : X → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp only [avg,sum_add_distrib,add_div]

private theorem scaleAvg (v : ℝ) (f : X → ℝ) :
    avg (fun i => v*f i) = v*avg f := by simp only [avg,← mul_sum,mul_div_assoc]

private theorem exchange (f : X → Y → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

private theorem miss [Nonempty Ω] (c : Ω → G) (u : G) :
    avg (fun i => ind (c i ≠ u)) + avg (fun i => ind (c i = u)) = 1 := by
  rw [← plusAvg, ← constantAvg (X := Ω) 1]
  exact congrArg avg (funext fun i => by by_cases h : c i = u <;> simp [ind,h])

/-- Count collisions at the target and, only when distinct, at the selected
label. No enumeration or finiteness assumption on the alphabet is needed. -/
private theorem local_price [Nonempty Ω] (c : Ω → G) (u v : G) :
    ind (v ≠ u) + 2 * avg (fun i => avg (fun j => ind (c j ≠ c i))) ≤
      2 * avg (fun i => ind (c i ≠ u)) + 2 * avg (fun i => ind (c i ≠ v)) := by
  let p (i : Ω) := ind (c i = u)
  let q (i : Ω) := ind (c i = v)
  have point (i j : Ω) : ind (c j ≠ c i) + p i * p j + (ind (v ≠ u) * q i) * q j ≤ 1 := by
    unfold p q ind
    split_ifs <;> norm_num <;> grind
  have bound (i : Ω) := (monoAvg (point i)).trans_eq (constantAvg 1)
  simp only [plusAvg,scaleAvg] at bound
  have total := (monoAvg bound).trans_eq (constantAvg 1)
  simp only [plusAvg] at total
  have pair (f : Ω → ℝ) (r : ℝ) : avg (fun i => f i * r) = avg f * r := by
    simp only [mul_comm _ r, scaleAvg]
  rw [pair, pair, scaleAvg] at total
  have a := miss c u
  have b := miss c v
  change _ + avg p = 1 at a
  change _ + avg q = 1 at b
  by_cases h : v = u
  · subst v
    simp only [show ind (u ≠ u) = 0 by simp [ind],zero_mul,add_zero,zero_add] at total ⊢
    nlinarith only [total, a, sq_nonneg (1-avg p)]
  · have z : ind (v ≠ u) = 1 := by simp [ind,h]
    rw [z] at total ⊢
    nlinarith only [total,a,b,sq_nonneg (1-2*avg p),sq_nonneg (1-2*avg q)]

def disagreement (f g : X → G) := avg fun x => ind (f x ≠ g x)

def score (P : Ω → X → G) (i : Ω) := avg fun j => disagreement (P j) (P i)

/-- The choice uses only the candidates, including their multiplicities. -/
theorem exists_medoid [Nonempty Ω] (P : Ω → X → G) : ∃ i, ∀ j, score P i ≤ score P j := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (score P) univ_nonempty
  exact ⟨i,fun j => h j (mem_univ j)⟩

/-- Any tie-breaking rule works. The usual triangle inequality gives 3;
retaining the collision term gives the exact factor 2 for Hamming loss. -/
theorem medoid [Nonempty Ω] (P : Ω → X → G) (f : X → G) (i : Ω)
    (best : ∀ j, score P i ≤ score P j) :
    disagreement (P i) f ≤ 2 * avg (fun j => disagreement (P j) f) := by
  have h := monoAvg fun x => local_price (fun j => P j x) (f x) (P i x)
  simp only [plusAvg,scaleAvg] at h
  have swap (v : X → G) : avg (fun x => avg (fun j => ind (P j x ≠ v x))) =
      avg (fun j => disagreement (P j) v) := exchange _
  rw [swap,swap,exchange (fun x k => avg (fun j => ind (P j x ≠ P k x)))] at h
  simp_rw [swap] at h
  have win : score P i ≤ avg (score P) := (constantAvg _).symm.trans_le (monoAvg best)
  change disagreement (P i) f + 2 * avg (score P) ≤ _ + 2 * score P i at h
  linarith only [win,h]

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]

/-- No votes or threshold tests are consulted to evaluate a candidate. -/
def liftTable (f : Z → (I → Bool) → G) (D : Finset I) (x : Z × (I → Bool)) : G :=
  f x.1 (fun i => if i ∈ D then false else x.2 i)

/-- Each outer column has its own hidden finite list. A column with no
such witness may instead be charged one. The lists precede the cut. -/
def Column (f : (I → Bool) → G) (K : ℕ) (price e : ℝ) : Prop :=
  1 ≤ e ∨ ∃ (T F : Type) (_ : Fintype T) (c : T → G) (w : T → ℝ)
    (a : T → F → Facet I) (s : T → Finset F),
    (∀ t, (s t).card ≤ K) ∧ Votes (fun t => hit (a t) (s t)) c w f ∧
    min 1 (2 * ((∑ t, w t) * price)) ≤ e

variable {q h H K : ℕ} {δ : ℝ} {D : Ω → Finset I}

private theorem default_loss [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (f : (I → Bool) → G) (e : ℝ)
    (col : Column f K (menuPrice (Fintype.card I) K q H h δ) e) :
    avg (fun ω => avg (fun x => ind (f (fun i => if i ∈ D ω then false else x i) ≠ f x))) ≤ e := by
  rcases col with trivial | ⟨T,F,inst,c,w,a,s,small,votes,price⟩
  · apply le_trans _ trivial
    apply (monoAvg fun _ => ?_).trans_eq (constantAvg 1)
    apply (monoAvg fun _ => ?_).trans_eq (constantAvg 1)
    unfold ind; split <;> norm_num
  apply le_trans _ ((unstable_menu menu hd hp hm hk a s small votes).trans price)
  apply monoAvg; intro ω
  rw [prob_eq]
  apply monoAvg; intro x
  unfold ind
  split_ifs with bad diff
  · exact le_rfl
  · exact (diff ⟨_, fun i hi => (ite_eq_right hi).symm, Ne.symm bad⟩).elim
  · norm_num
  · exact le_rfl

/-- A single global minimizer works for arbitrary outer columns. -/
theorem hidden [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (f : Z → (I → Bool) → G) (e : Z → ℝ)
    (col : ∀ z, Column (f z) K (menuPrice (Fintype.card I) K q H h δ) (e z))
    (i : Ω) (best : ∀ j, score (fun ω => liftTable f (D ω)) i ≤ score (fun ω => liftTable f (D ω)) j) :
    disagreement (liftTable f (D i)) (Function.uncurry f) ≤ 2 * avg e := by
  apply (medoid (fun ω => liftTable f (D ω)) (Function.uncurry f) i best).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have prod (g : Z × (I → Bool) → ℝ) : avg g = avg (fun z => avg (fun x => g (z,x))) := by
    simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]
  simp only [disagreement, prod]
  rw [exchange]
  exact monoAvg fun z => default_loss menu hd hp hm hk (f z) (e z) (col z)

#check medoid
#print axioms medoid
#check hidden
#print axioms hidden
end LeakyCovers.HiddenMedoid
