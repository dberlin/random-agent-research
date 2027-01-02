module

public import ChartGraphs

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct.Fallback
open Finset Real Module

/-- Ordered coordinates avoid choosing orientations. The squared norm is
therefore twice the squared norm in the paper's pair coordinates. -/
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Vector (n : ℕ) := Edge n → ℝ
inductive Part | E | L

variable {n : ℕ} {a b : Vector n}

def row (a : Vector n) (i : Fin n) := ∑ j, a (i,j)

def star (a : Vector n) (e : Edge n) :=
  if e.1 = e.2 then 0 else (row a e.1 + row a e.2) / (n-2:ℝ)

structure Centered (a : Vector n) : Prop where
  symm : ∀ i j, a (i,j) = a (j,i)
  diag : ∀ i, a (i,i) = 0
  total : ∑ i, row a i = 0

def index (n : ℕ) : Part → ℝ | .E => 0 | .L => (n:ℝ)-2

structure InPart (a : Vector n) (p : Part) : Prop extends Centered a where
  eigen : ∀ i j, i ≠ j → row a i + row a j = index n p * a (i,j)

lemma Centered.row_star (ha : Centered a) (hn : (2:ℝ) < n) (i : Fin n) :
    row (star a) i = row a i := by
  have he (j : Fin n) : star a (i,j) =
      (row a i + row a j - (if i = j then 2*row a i else 0))/(n-2:ℝ) := by
    by_cases h : i = j
    · subst j; simp [star,two_mul]
    simp [star,h]
  change (∑ j, star a (i,j)) = _
  simp only [he,← sum_div,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    ha.total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma Centered.star_part (ha : Centered a) (hn : (2:ℝ) < n) : InPart (star a) .L := by
  refine ⟨⟨fun i j => ?_,fun i => by simp [star],?_⟩,fun i j hij => ?_⟩
  · simp only [star,eq_comm (a := i),add_comm (row a i)]
  · simp only [ha.row_star hn,ha.total]
  · rw [ha.row_star hn,ha.row_star hn,index,star,ite_eq_right hij,mul_div_cancel₀ _ (sub_pos.mpr hn).ne']

lemma Centered.rest_part (ha : Centered a) (hn : (2:ℝ) < n) : InPart (a-star a) .E := by
  have hs := ha.star_part hn
  have hr (i) : row (a-star a) i = 0 := by
    change (∑ j, (a (i,j)-star a (i,j))) = 0
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr (ha.row_star hn i).symm
  refine ⟨⟨fun i j => ?_,fun i => ?_,by simp [hr]⟩,fun i j _ => by simp [hr,index]⟩
  · rw [Pi.sub_apply,Pi.sub_apply,ha.symm i j,hs.symm i j]
  · rw [Pi.sub_apply,ha.diag,hs.diag,sub_zero]

lemma Centered.dot_star (ha : Centered a) (b : Vector n) :
    ∑ e, a e * star b e = 2 * (∑ i, row a i * row b i)/(n-2:ℝ) := by
  have he (i j : Fin n) : a (i,j) * star b (i,j) =
      (a (i,j)*row b i + a (j,i)*row b j)/(n-2:ℝ) := by
    by_cases hij : i = j
    · simp [hij,ha.diag]
    rw [star,ite_eq_right hij,ha.symm j i]; ring
  rw [Fintype.sum_prod_type]
  simp only [he,← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => a (j,i)*row b j)]
  simp only [← sum_mul,row,two_mul]

structure Size (a : Vector n) (p : Part) (t : ℝ) : Prop extends InPart a p where
  pos : 0 ≤ t
  norm : ∑ e, a e^2 = 2*t^2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b₀ : Basis (Fin n) ℝ E) {u : ℝ}

def edges (u : ℝ) : Vector n := fun e => Z b₀ u e.1 e.2

theorem decompose (hn : 4 ≤ n) (hb : ∀ i, ‖b₀ i‖ = 1) (hu : u = parameter b₀)
    (he : 0 < epsilon b₀ u) :
    Size (edges b₀ u - star (edges b₀ u)) .E (√(1-chi b₀ u^2)) ∧
    Size (star (edges b₀ u)) .L (chi b₀ u) := by
  let a := edges b₀ u
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have ha : Centered a := by
    refine ⟨Z_symm b₀ u,fun i => by simp [a,edges,Z,Y,hb],?_⟩
    simp only [row,a,edges,Z,← sum_div,Y_sum b₀ (by omega) hu,zero_div]
  have hs := ha.star_part hn'
  have hχ : chi b₀ u ^ 2 = (∑ i, row a i ^ 2)/(n-2:ℝ) := by
    rw [chi,sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sub_pos.mpr hn').le)]
    rfl
  have hdot : ∑ e, a e * star a e = 2*chi b₀ u^2 := by
    rw [ha.dot_star,hχ,mul_div_assoc]; simp only [sq]
  have hstar : ∑ e, star a e^2 = 2*chi b₀ u^2 := by
    rw [← hdot,ha.dot_star]
    simp only [sq,hs.toCentered.dot_star,ha.row_star hn']
  have hrest : ∑ e, (a-star a) e ^ 2 = 2*(1-chi b₀ u^2) := by
    have hnorm : ∑ e, a e ^ 2 = 2 := by rw [Fintype.sum_prod_type]; exact Z_sq_sum b₀ he
    simp only [Pi.sub_apply,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,hnorm,hdot,hstar]
    ring
  have hnonneg : 0 ≤ 1-chi b₀ u^2 := by
    have h : 0 ≤ ∑ e, (a-star a) e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h,hrest]
  refine ⟨⟨ha.rest_part hn',sqrt_nonneg _,?_⟩,⟨hs,sqrt_nonneg _,hstar⟩⟩
  rw [sq_sqrt hnonneg]; exact hrest

/-- The three orbitals of the action on unordered pairs: equal pairs,
incident pairs and disjoint pairs. -/
def δ (i j : Fin n) : ℝ := if i = j then 1 else 0

def kernel (c d t : ℝ) (e f : Edge n) : ℝ :=
  c * (δ e.1 f.1 * δ e.2 f.2 + δ e.1 f.2 * δ e.2 f.1) +
    d * (δ e.1 f.1 + δ e.1 f.2 + δ e.2 f.1 + δ e.2 f.2) + t

lemma InPart.apply_kernel {p : Part} (ha : InPart a p) (c d t : ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∑ f, a f * kernel c d t (i,j) f = 2*(c + index n p*d)*a (i,j) := by
  have hc (k : Fin n) : ∑ l, a (l,k) = row a k := sum_congr rfl fun l _ => ha.symm l k
  have hz : (∑ k, ∑ l, a (k,l)) = 0 := ha.total
  rw [Fintype.sum_prod_type]
  simp only [kernel,mul_add,mul_left_comm (a _) c,mul_left_comm (a _) d,
    sum_add_distrib,← mul_sum,← sum_mul]
  simp only [δ,mul_ite,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true,
    hc,hz,add_zero,sum_ite_irrel,sum_const_zero]
  rw [ha.symm j i]
  have h := ha.eigen i j hij
  unfold row at *
  linear_combination 2*d*h

/-- Orthogonal projectors in ordered coordinates. Only their action on
the specified summand is needed, not a matrix idempotence certificate. -/
def proj (p : Part) (e f : Edge n) : ℝ :=
  if e.1 = e.2 ∨ f.1 = f.2 then 0 else
  match p with
  | .L => kernel 0 (1/(2*(n-2:ℝ))) (-2/(n*(n-2:ℝ))) e f
  | .E => kernel (1/2) (-1/(2*(n-2:ℝ))) (1/((n-1:ℝ)*(n-2:ℝ))) e f

lemma InPart.project {p : Part} (ha : InPart a p) (hn : (2:ℝ) < n) (e : Edge n) :
    ∑ f, a f * proj p e f = a e := by
  obtain ⟨i,j⟩ := e
  by_cases hij : i = j
  · simp [hij,proj,ha.diag]
  have cut (k : Edge n → ℝ) :
      ∑ f, a f * (if i = j ∨ f.1 = f.2 then 0 else k f) = ∑ f, a f * k f := by
    refine sum_congr rfl fun ⟨s,t⟩ _ => ?_
    by_cases h : s = t <;> simp [h,hij,ha.diag]
  cases p <;> simp only [proj,cut,ha.apply_kernel _ _ _ i j hij,index] <;> field_simp <;> ring

end SphericalCovering.ChartGaussian.Direct.Fallback
