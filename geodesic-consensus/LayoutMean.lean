module

public import PacketBank

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Real
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Change the template by a fixed permutation before averaging on a start fibre. -/
theorem conditional_shift (T x : Word K) (τ : Perm K) (g : Perm K → ℝ) :
    conditional (T ∘ τ) (fun σ => g (σ.trans τ)) x = conditional T g x := by
  let e : Perm (Perm K) := ⟨fun σ => σ.trans τ,fun σ => σ.trans τ.symm,
    fun σ => by ext; simp,fun σ => by ext; simp⟩
  have eq : (atVertex (T ∘ τ) x).map e.toEmbedding = atVertex T x := by
    ext σ
    rw [mem_map]
    constructor
    · rintro ⟨ρ,h,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro h
      refine ⟨e.symm σ,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply _⟩
      change T ∘ ⇑(e (e.symm σ)) = x
      rw [e.apply_symm_apply]
      exact (mem_filter.mp h).2
  rw [conditional_eq,conditional_eq,← eq,sum_map,card_map]
  rfl

lemma conditional_bound (T x : Word K) (weight : ones x = ones T) (g : Perm K → ℝ) (b : ℝ)
    (h : ∀ σ : Perm K, T ∘ σ = x → g σ ≤ b) : conditional T g x ≤ b := by
  obtain ⟨τ,hτ⟩ := permuted_word weight.symm
  have unit : ∑ σ, given T x σ = 1 := by rw [← hτ]; exact given_mass T τ
  calc
    _ ≤ ∑ σ, given T x σ * b := by
      refine sum_le_sum fun σ _ => ?_
      unfold given; split
      · next eq => exact mul_le_mul_of_nonneg_left (h σ eq) (by positivity)
      · simp
    _ = b := by rw [← sum_mul,unit,one_mul]

omit [DecidableEq I] in
lemma mean_power (S : Word I) (f : Word I → ℝ) (nn : ∀ s ∈ layer I (ones S), 0 ≤ f s)
    {p : ℝ} (hp : 1 ≤ p) : (layerMean (ones S) f)^p ≤ layerMean (ones S) (fun s => f s ^ p) := by
  let L := layer I (ones S)
  have pos : 0 < (L.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨S,mem_layer.mpr rfl⟩)
  let w := fun _ : Word I => (L.card : ℝ)⁻¹
  have mass : ∑ s ∈ L, w s = 1 := by simp [w,pos.ne']
  have j := (convexOn_rpow hp).map_sum_le (p := f) (fun s _ => inv_nonneg.mpr pos.le) mass nn
  simp only [smul_eq_mul,← mul_sum] at j
  simpa only [layerMean,div_eq_inv_mul,L] using j

/-- Average on the original active layer after conditioning the entire layout
on the observed start. Different active words can give different templates. -/
def layoutMean (S : Word I) (T : Word I → Word K) (g : Perm K → Word I → ℝ) (x : Word K) :=
  layerMean (ones S) fun s => conditional (T s) (fun σ => g σ s) x

omit [DecidableEq I] in
theorem layout_moment (S : Word I) (T : Word I → Word K) (g : Perm K → Word I → ℝ)
    {r : ℕ} (wt : ∀ s ∈ layer I (ones S), ones (T s) = r) (nn : ∀ σ s, 0 ≤ g σ s)
    {p B : ℝ} (hp : 1 ≤ p) (bp : 0 ≤ B)
    (bound : ∀ σ, (layerMean (ones S) (fun s => g σ s ^ p)) ^ (1/p) ≤ B) :
    (layerMean r (fun x => layoutMean S T g x ^ p)) ^ (1/p) ≤ B := by
  have pp : 0 < p := by linarith
  have each (σ : Perm K) : layerMean (ones S) (fun s => g σ s ^ p) ≤ B^p := by
    have n : 0 ≤ layerMean (ones S) (fun s => g σ s ^ p) :=
      div_nonneg (sum_nonneg fun s _ => rpow_nonneg (nn σ s) _) (Nat.cast_nonneg _)
    have h := rpow_le_rpow (rpow_nonneg n _) (bound σ) pp.le
    rwa [← rpow_mul n,one_div_mul_cancel pp.ne',rpow_one] at h
  let h := fun s x => conditional (T s) (fun σ => g σ s) x
  have hn (s x) : 0 ≤ h s x := by
    refine sum_nonneg fun σ _ => mul_nonneg ?_ (nn σ s)
    unfold given; split <;> positivity
  have j (x : Word K) : layoutMean S T g x ^ p ≤ layerMean (ones S) (fun s => h s x ^ p) :=
    mean_power S (fun s => h s x) (fun s _ => hn s x) hp
  have mass : 0 < (Fintype.card (Perm K) : ℝ) := by positivity
  have main : layerMean r (fun x => layoutMean S T g x ^ p) ≤ B^p := by
    calc
      _ ≤ layerMean r (fun x => layerMean (ones S) (fun s => h s x ^ p)) :=
        div_le_div_of_nonneg_right (sum_le_sum fun x _ => j x) (Nat.cast_nonneg _)
      _ = layerMean (ones S) (fun s => layerMean r (fun x => h s x ^ p)) := by
        unfold layerMean; rw [← sum_div,← sum_div,sum_comm,div_right_comm]
      _ ≤ B^p := by
        apply (mul_le_mul_iff_right₀ mass).mp
        rw [layerMean,← mul_div_assoc,mul_sum]
        calc
          _ ≤ (∑ s ∈ layer I (ones S), ∑ σ, g σ s ^ p) / (layer I (ones S)).card := by
            refine div_le_div_of_nonneg_right (sum_le_sum fun s hs => ?_) (Nat.cast_nonneg _)
            rw [← wt s hs]
            exact conditional_power (T s) (fun σ => g σ s) (fun σ => nn σ s) hp
          _ = ∑ σ, layerMean (ones S) (fun s => g σ s ^ p) := by rw [sum_comm,sum_div]; rfl
          _ ≤ ∑ _σ : Perm K, B^p := sum_le_sum fun σ _ => each σ
          _ = _ := by simp
  have nonneg (x : Word K) : 0 ≤ layoutMean S T g x :=
    div_nonneg (sum_nonneg fun s _ => hn s x) (Nat.cast_nonneg _)
  have total : 0 ≤ layerMean r (fun x => layoutMean S T g x ^ p) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (nonneg x) _) (Nat.cast_nonneg _)
  have out := rpow_le_rpow total main (show 0 ≤ 1/p by positivity)
  rwa [← rpow_mul bp,mul_one_div_cancel pp.ne',rpow_one] at out

end
end GeodesicConsensus.Reference
