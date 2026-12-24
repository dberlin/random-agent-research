module

public import BufferLaw

@[expose] public section
namespace GeodesicConsensus.Settings.Buffer
open Finset Equiv Reference
open scoped Classical
noncomputable section

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] {r s a j : ℕ}

/-- A template lists the launch site, the buffer and then the exterior.
The physical start, but not the positions of these blocks, is observed. -/
def restricted (f : Word I → Bool) (w : Option B ⊕ E ≃ I) (y : Word E)
    (σ : Perm I) (x : Word (Option B)) := f (Sum.elim x y ∘ w.symm ∘ σ)

def nullPrice (f : Word I → Bool) (w : Option B ⊕ E ≃ I) (y : Word E)
    (l H : ℕ) (σ : Perm I) :=
  law (base l H) (changesAt (restricted f w y σ) (Equiv.refl (Option B)) H) H none

private def turn (w : Option B ⊕ E ≃ I) (i : Option B) : Perm I :=
  w.symm.trans ((Equiv.sumCongr (swap none i) (Equiv.refl E)).trans w)

omit [Fintype I] [DecidableEq I] [Fintype B] [Fintype E] in
private lemma stable (S : Word I) (w : Option B ⊕ E ≃ I) (i : Option B)
    (hi : S (w (.inl i)) = S (w (.inl none))) : S ∘ turn w i = S := by
  funext u; obtain ⟨z,rfl⟩ := w.surjective u
  simp only [Function.comp_apply,turn,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases z with
  | inr z => rfl
  | inl z =>
    change S (w (.inl (swap none i z))) = S (w (.inl z))
    by_cases hn : z = none
    · subst z; rwa [swap_apply_left]
    by_cases he : z = i
    · subst z; rw [swap_apply_right]; exact hi.symm
    rw [swap_apply_of_ne_of_ne hn he]

omit [Fintype I] [DecidableEq I] [Fintype B] [Fintype E] in
private lemma rotate (f : Word I → Bool) (w : Option B ⊕ E ≃ I) (y : Word E)
    (σ : Perm I) (i : Option B) (x : Word (Option B)) :
    restricted f w y (σ.trans (turn w i)) x = restricted f w y σ (x ∘ swap none i) := by
  apply congrArg f
  funext u
  simp only [Function.comp_apply,turn,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases w.symm (σ u) <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype E] in
private lemma relabel (f : Word I → Bool) (w : Option B ⊕ E ≃ I) (y : Word E)
    (σ : Perm I) (i : Option B) (l H : ℕ) :
    nullPrice f w y l H (σ.trans (turn w i)) =
      law (base l H) (changesAt (restricted f w y σ) (swap none i) H) H none := by
  have eq : changesAt (restricted f w y (σ.trans (turn w i))) (Equiv.refl (Option B)) H =
      changesAt (restricted f w y σ) (swap none i) H := by
    ext t
    have lo : lower (Equiv.refl (Option B)) t.2 ∘ swap none i = lower (swap none i) t.2 := by
      funext u; simp [lower]
    have up : flip (lower (Equiv.refl (Option B)) t.2) none ∘ swap none i =
        flip (lower (swap none i) t.2) i := by
      funext u
      have test : swap none i u = none ↔ u = i := by rw [← Equiv.eq_symm_apply]; simp
      simp only [Function.comp_apply,flip,test]
      rw [show lower (Equiv.refl (Option B)) t.2 (swap none i u) = _ from congrFun lo u]
    simp only [changesAt,mem_filter,rotate,Equiv.refl_apply,swap_apply_left,lo,up]
  rw [nullPrice,eq]

private lemma invariant (S x : Word I) (τ : Perm I) (keep : S ∘ τ = S) (g : Perm I → ℝ) :
    conditional S (fun σ => g (σ.trans τ)) x = conditional S g x := by
  let shift : Perm (Perm I) := ⟨fun σ => σ.trans τ, fun σ => σ.trans τ.symm,
    fun σ => by ext; simp, fun σ => by ext; simp⟩
  have same (σ : Perm I) : given S x (σ.trans τ) = given S x σ := by
    have h : S ∘ σ.trans τ = S ∘ σ := congrArg (fun v : Word I => v ∘ σ) keep
    rw [given,given,h]
  unfold conditional
  rw [← Equiv.sum_comp shift (fun σ => given S x σ * g σ)]
  exact sum_congr rfl fun σ _ => congrArg (fun z => z * g (σ.trans τ)) (same σ).symm

/-- The launch estimate holds separately at every physical start. Relabelling
the template randomizes the whole partition; swapping the launch with any
original buffer zero fixes both that start and the frozen exterior. -/
theorem balanced_launch (f : Word I → Bool) (band : Band f r s)
    (S : Word I) (w : Option B ⊕ E ≃ I) (y : Word E)
    (size : Fintype.card B = 2*a) (room : 2*(s+2) ≤ a) (fit : a ≤ r) (offset : j ≤ s)
    (exterior : ones y = r+j-a) (zero : S (w (.inl none)) = false)
    (balanced : ones (fun b : B => S (w (.inl (some b)))) = a)
    (x : Word I) (weight : ones x = ones S) :
    conditional S (nullPrice f w y (a-j-1) (s+2)) x < 64*((s:ℝ)+2)^2 / (a+1) := by
  let Z := univ.filter fun i : Option B => S (w (.inl i)) = false
  have card : Z.card = a+1 := by
    let v := fun i : Option B => S (w (.inl i))
    have ov : ones v = a := by
      rw [ones,Fintype.sum_option]; simp [v,zero]; exact balanced
    have split := card_filter_add_card_filter_not (s := univ) (fun i : Option B => v i = true)
    rw [ones_card,Fintype.card_subtype] at ov
    simp only [Bool.not_eq_true,card_univ,Fintype.card_option,size] at split
    change (univ.filter fun i => v i = false).card = a+1
    omega
  let g := nullPrice f w y (a-j-1) (s+2)
  let avg := fun σ : Perm I => (∑ i ∈ Z, g (σ.trans (turn w i))) / Z.card
  have symm : conditional S avg x = conditional S g x := by
    have eq (i) (hi : i ∈ Z) : conditional S (fun σ => g (σ.trans (turn w i))) x = conditional S g x :=
      invariant S x _ (stable S w i ((mem_filter.mp hi).2.trans zero.symm)) g
    have nz : (Z.card : ℝ) ≠ 0 := by rw [card]; positivity
    simp only [avg,conditional,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
    change (∑ i ∈ Z, conditional S (fun σ => g (σ.trans (turn w i))) x) / Z.card = _
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ nz]
    rfl
  rw [← symm,conditional_eq]
  obtain ⟨τ,hτ⟩ := permuted_word weight.symm
  have ne : (atVertex S x).Nonempty := ⟨τ,mem_filter.mpr ⟨mem_univ _,hτ⟩⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne)),mul_comm _ ((atVertex S x).card : ℝ),
    ← nsmul_eq_mul,← sum_const]
  refine sum_lt_sum_of_nonempty ne fun σ _ => ?_
  have total (z : Word (Option B)) : ones (Sum.elim z y ∘ w.symm ∘ σ) = ones z + ones y := by
    unfold ones
    refine (Equiv.sum_comp (σ.trans w.symm) (fun i => (Sum.elim z y i).toNat)).trans ?_
    rw [Fintype.sum_sum_type]
    rfl
  simp only [avg,g,relabel]
  have h := launch (restricted f w y σ) (by rw [Fintype.card_option,size] : Fintype.card (Option B) = 2*a+1)
    (show 2 ≤ s+2 by omega) room (show j+2 ≤ s+2 by omega)
    (fun z hz => band.1 _ (by rw [total,hz,exterior]; omega))
    (fun z hz => band.2 _ (by rw [total,hz,exterior]; omega)) Z card (swap none) (fun i _ => swap_apply_left _ _)
  simpa using h

end
end GeodesicConsensus.Settings.Buffer
