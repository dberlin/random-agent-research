module

public import RankTransfer
public import RankBernoulli

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Coins Finset

universe w
variable {I E X Y F σ : Type*} [Field F] [Fintype X] [Nontrivial I]

omit [Fintype X] [Nontrivial I] in
theorem Cost.pull {T : (I → X) → F} {n : ℕ} (h : Cost T n) (f : I → Y → X) :
    Cost (fun z => T (fun i => f i (z i))) n := by
  induction h with
  | zero => exact Cost.zero
  | @term S a b l r ha hb =>
    exact Cost.term (f := fun z => a (fun i => f i (z i))) (g := fun z => b (fun i => f i (z i)))
      l r (fun _ _ e => ha _ _ fun i hi => congrArg _ (e i hi))
      (fun _ _ e => hb _ _ fun i hi => congrArg _ (e i hi))
  | add _ _ ih ig => exact ih.add ig
  | mono _ le ih => exact ih.mono le

def ordinary (T : (I → X) → F) := essential (fun e : Empty => e.elim) (fun e => e.elim) T

theorem Cost.ordinary_le {T : (I → X) → F} {n : ℕ} (h : Cost T n) : ordinary T ≤ n :=
  Completes.bound ⟨T,h,fun _ _ => rfl⟩

def tagged {R : Type*} [Zero R] (T : (I → X) → R) :=
  pad (fun i => {a : I × X | a.1 = i}) (fun z => T (fun i => (z i).2))

def selected (c : I × X → Bool) (i : I) : Set X := {x | c (i,x) = true}

def IndependentFailure (T : (I → X) → MvPolynomial σ F) (H c : ℝ) (mask : I × X → Bool) :=
  ∃ (K : Type w) (_ : Field K) (ψ : MvPolynomial σ F →+* K) (n : ℕ),
    H ≤ ordinary (ψ ∘ T) ∧ Fits (ψ ∘ T) (selected mask) n ∧ (n:ℝ) < c * ordinary (ψ ∘ T)

theorem independent_down (T : (I → X) → MvPolynomial σ F) (H c : ℝ) :
    ∀ x y, (∀ i, x i = true → y i = true) → IndependentFailure.{w} T H c y →
      IndependentFailure.{w} T H c x := by
  rintro x y sub ⟨K,inst,ψ,n,high,fit,low⟩
  exact ⟨K,inst,ψ,n,high,fit.restrict (fun _ _ h => sub _ h),low⟩

omit [Fintype X] [Nontrivial I] in
theorem tag_fit {T : (I → X) → F} {n : ℕ} {B : I → Set X} (h : Fits T B n)
    {P : I → Set (I × X)} (sub : ∀ i x, (i,x) ∈ P i → x ∈ B i) : Fits (tagged T) P n := by
  obtain ⟨U,hu,eq⟩ := h
  let S := fun i : I => {a : I × X | a.1 = i}
  refine ⟨_,(hu.pull (fun _ => Prod.snd)).pad S,fun x hx => ?_⟩
  unfold tagged
  change pad S (fun z => U (fun i => (z i).2)) x = pad S (fun z => T (fun i => (z i).2)) x
  by_cases e : Accepts S x
  · rw [pad,pad,ite_eq_left e,ite_eq_left e]
    apply eq
    intro i
    apply sub
    have p : (i,(x i).2) = x i := Prod.ext (show (x i).1 = i from e i).symm rfl
    rw [p]; exact hx i
  · simp [pad,e]

omit [Fintype X] [Nontrivial I] in
theorem untag {T : (I → X) → F} {n : ℕ} {l r : E → I} (ne : ∀ e, l e ≠ r e)
    (h : Completes l r (tagged T) n) : Cost T n := by
  obtain ⟨V,hv,e⟩ := h
  let g (i : I) (x : X) := (i,x)
  have eq : (fun z : I → X => V (fun i => g i (z i))) = T := by
    funext z
    have val : Valid l r (fun i => g i (z i)) := fun a h => ne a (congrArg Prod.fst h)
    rw [e _ val,tagged,pad]
    exact ite_eq_left (fun _ => rfl)
  have h := hv.pull g
  rwa [eq] at h

omit [Fintype X] [Nontrivial I] in
theorem tag_map {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (T : (I → X) → R) :
    φ ∘ tagged T = tagged (φ ∘ T) := by
  ext x; simp only [Function.comp_apply,tagged,pad,apply_ite φ,map_zero]

def plainLoss (A : ℕ → ℕ) (d : ℕ) := (d-1)*A d + 1

theorem lift_independent [Fintype I] {A : ℕ → ℕ} (cy : Stability.{w} A I X)
    (l r : E → I) (ne : ∀ e, l e ≠ r e) (T : (I → X) → MvPolynomial σ F)
    (mask : I × X → Bool) (draw : E → I × X → Bool)
    (sub : ∀ i x, (i,x) ∈ sample l r draw i → mask (i,x) = true)
    (H c : ℝ) (hc : 0 ≤ c)
    (h : IndependentFailure.{w} T H (c / plainLoss A (Fintype.card I)) mask) :
    ∃ (K : Type w) (_ : Field K) (_ : Infinite K) (ψ : MvPolynomial σ F →+* K) (n : ℕ),
      H / plainLoss A (Fintype.card I) ≤ essential l r (ψ ∘ tagged T) ∧
      Fits (ψ ∘ tagged T) (sample l r draw) n ∧ (n:ℝ) < c * essential l r (ψ ∘ tagged T) := by
  obtain ⟨K,inst,ψ,n,high,fit,short⟩ := h
  let L := plainLoss A (Fintype.card I)
  have pos : 0 < L := Nat.succ_pos _
  have hl : 0 < (L:ℝ) := by exact_mod_cast pos
  have use (R : Type w) [Field R] [Infinite R] (φ : K →+* R)
      (ret : ∀ m, Cost (φ ∘ (ψ ∘ T)) m → ordinary (ψ ∘ T) ≤ L*m) :
      H / L ≤ essential l r (φ.comp ψ ∘ tagged T) ∧ Fits (φ.comp ψ ∘ tagged T) (sample l r draw) n ∧
      (n:ℝ) < c * essential l r (φ.comp ψ ∘ tagged T) := by
    rw [tag_map]
    have cmp := ret _ (untag ne (essential_spec l r (tagged (φ.comp ψ ∘ T))))
    have e : (ordinary (ψ ∘ T):ℝ) / L ≤ essential l r (tagged (φ.comp ψ ∘ T)) := by
      rw [div_le_iff₀ hl,mul_comm]; exact_mod_cast cmp
    refine ⟨(div_le_div_of_nonneg_right high hl.le).trans e,tag_fit (fit.map φ) sub,short.trans_le ?_⟩
    rw [div_mul_eq_mul_div,mul_div_assoc]; exact mul_le_mul_of_nonneg_left e hc
  rcases finite_or_infinite K with fin|inf
  · let := infiniteLine K
    exact ⟨Line K,inferInstance,inferInstance,(toLine K).comp ψ,n,use _ (toLine K)
      (fun m hm => (cy K Fintype.one_lt_card _ _ hm).ordinary_le.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ _)))⟩
  · exact ⟨K,inst,inf,ψ,n,use _ (RingHom.id K)
      (fun m hm => hm.ordinary_le.trans (Nat.le_mul_of_pos_left _ pos))⟩

end PartitionRank
end
