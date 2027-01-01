module

public import PromiseSharpSlice
public import PromiseSharpBessel

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard
open scoped Classical
variable {G : ℕ} {X I : Type} [Fintype X]

lemma sum_four (S : Finset I) (a : I → ℝ) :
    (∑ i ∈ S, a i)^4 ≤ (S.card:ℝ)^3*(∑ i ∈ S, (a i)^4) := by
  have cs (v : I → ℝ) : (∑ i ∈ S, v i)^2 ≤ (S.card:ℝ)*(∑ i ∈ S, (v i)^2) := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  calc
    _ = ((∑ i ∈ S, a i)^2)^2 := by ring
    _ ≤ ((S.card:ℝ)*(∑ i ∈ S, (a i)^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (cs a) _
    _ ≤ (S.card:ℝ)^2*((S.card:ℝ)*(∑ i ∈ S, ((a i)^2)^2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (cs (fun i => (a i)^2)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

lemma batch_four (S : Finset I) (a : I → X → ℝ) {B : ℝ}
    (cap : ∀ i ∈ S, ∑ x, (a i x)^4 ≤ B) :
    ∑ x, (∑ i ∈ S, a i x)^4 ≤ (S.card:ℝ)^4*B := by
  apply le_trans (sum_le_sum fun x _ => sum_four S (fun i => a i x))
  rw [← mul_sum,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum cap) (by positivity : 0 ≤ (S.card:ℝ)^3))
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← pow_succ]

/-- The support conditions on all suffixes are needed twice, once for
Bessel and once for the gain at the current frozen-prefix threshold. -/
structure Filter (G : ℕ) where
  P : Series (Fin G)
  unit : ∀ t, (∀ i, |t i| ≤ 1) → |P.value t| ≤ 1
  high : ∀ α ∈ P.support, (∑ i, α i) ≤ 8*2^(100*G)
  low : ∀ α ∈ P.support, ∀ r : Fin G, counts r < ∑ i ∈ univ.filter (r ≤ ·), α i
  plateau : ∀ t, (∀ i, |t i| ≤ 1) → (∀ i : Fin G, 1/(2:ℝ)^i.val ≤ t i) → 99/100 ≤ P.value t

variable (E : Concrete G) (P : Filter G)

def cutoff (G : ℕ) := 8*2^(100*G)
def base (G : ℕ) := 4*(cutoff G:ℝ)^2

lemma Filter.each (α) (ha : α ∈ P.P.support) (i) : α i ≤ cutoff G :=
  (single_le_sum (f:=α) (fun j _ => Nat.zero_le (α j)) (mem_univ i)).trans (P.high α ha)

lemma Filter.card : P.P.support.card ≤ (cutoff G+1)^G := by
  let A := ↥P.P.support
  let f : A → (Fin G → Fin (cutoff G+1)) := fun a i => ⟨a.val i,Nat.lt_succ_of_le (P.each _ a.property i)⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext
    (funext fun i => congrArg Fin.val (congrFun e i))
  simpa only [A,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

lemma inherited_orders {r : Fin G} {β : Fin G → ℕ}
    (inS : β ∈ P.P.support.image (restrictExp (univ.filter (r ≤ ·)))) (s : Fin G) (hr : r ≤ s) :
    counts s < ∑ i ∈ univ.filter (s ≤ ·), β i := by
  obtain ⟨α,hα,rfl⟩ := mem_image.mp inS
  apply (P.low α hα s).trans_eq
  apply sum_congr rfl
  intro i hi
  exact (ite_eq_left (mem_filter.mpr ⟨mem_univ _,hr.trans (mem_filter.mp hi).2⟩)).symm

lemma group_fourth (c : X → Letters G) (inj : Function.Injective c) (r : Fin G)
    (common : ∀ x y (i : Fin G), i.val < r.val → c x i = c y i)
    (t : Fin G → Index (100*G) → ℝ) (unit : ∀ i j, |t i j| ≤ 1)
    {ρ : ℝ} (nn : 0 ≤ ρ) (small : ∀ x i, r ≤ i → |score E t (c x) i| ≤ ρ)
    (β : Fin G → ℕ) (inS : β ∈ P.P.support.image (restrictExp (univ.filter (r ≤ ·)))) :
    ∑ x, (slice P.P (univ.filter (r ≤ ·)) β (score E t (c x))*mon β (score E t (c x)))^4 ≤
      2*(base G^4*ρ^2)^(∑ i, β i) := by
  let R := univ.filter (r ≤ ·)
  have ord (i : Fin G) (h : r.val ≤ i.val) := (inherited_orders P inS i h).le
  have van (i) (h : i ∉ R) : β i = 0 := by
    obtain ⟨α,_,rfl⟩ := mem_image.mp inS
    exact ite_eq_right h
  have tiny (x i) (h : β i ≠ 0) := small x i (mem_filter.mp (not_not.mp (mt (van i) h))).2
  have bound := suffix_fourth E c inj r.val common β ord t unit nn tiny
  have bound' (x) : |slice P.P R β (score E t (c x))| ≤ base G^(∑ i, β i) := by
    let : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
    have cap (i) : |score E t (c x) i| ≤ 1 := Unbounded.PromiseCode.range
      (c:=fun z j => E.frame.code z (some i,j)) (c x) (unit i)
    have eq : ∑ i ∈ R, β i = ∑ i, β i := sum_subset (subset_univ _) fun i _ h => van i h
    rw [← eq]
    exact slice_bound _ (by unfold cutoff; positivity) P.each P.unit R β _ cap
  apply le_trans _ ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (base G^(∑ i, β i))^4)).trans_eq
    (show (base G^(∑ i, β i))^4*(2*(ρ^(∑ i, β i))^2) = 2*(base G^4*ρ^2)^(∑ i, β i) by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]; ring))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (bound' x) 4

end PartialComposition.Sharp
