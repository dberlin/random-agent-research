module

public import RankFiniteGraph
public import RankIndependent

@[expose] public section
noncomputable section
namespace PartitionRank.Uniform
open Classical Coins GraphWitness Real Finset

universe v
variable {I : Type v} {X : Type*}

abbrev Edge (I : Type*) := {p : I × I // p.1 ≠ p.2}

def left (e : Edge I) := e.val.1
def right (e : Edge I) := e.val.2

def act (p : Equiv.Perm I) (e : Edge I) : Edge I :=
  ⟨(p (left e),p (right e)),p.injective.ne e.property⟩

def relabel (p : X → Equiv.Perm I) : Equiv.Perm (Edge I → X → Bool) where
  toFun d e x := d (act (p x).symm e) x
  invFun d e x := d (act (p x) e) x
  left_inv d := by funext e x; simp [act,left,right]
  right_inv d := by funext e x; simp [act,left,right]

theorem unique (d : Edge I → X → Bool) (x : X) (i j : I)
    (hi : x ∈ sample left right d i) (hj : x ∈ sample left right d j) : i = j := by
  by_contra ne
  let e : Edge I := ⟨(i,j),ne⟩
  exact Bool.false_ne_true (((hi e).1 rfl).symm.trans ((hj e).2 rfl))

variable [Nontrivial I]

def winner (d : Edge I → X → Bool) (x : X) :=
  if h : ∃ i, x ∈ sample left right d i then h.choose else Classical.arbitrary I

theorem covers (d : Edge I → X → Bool) (p : X → Equiv.Perm I) (i : I) (x : X)
    (h : x ∈ sample left right (relabel p d) i) : p x (winner d x) = i := by
  have hit : x ∈ sample left right d ((p x).symm i) := by
    intro e
    have w := h (act (p x) e)
    have eq : act (p x).symm (act (p x) e) = e := by simp [act,left,right]
    change (i = p x (left e) → d (act (p x).symm (act (p x) e)) x = false) ∧
      (i = p x (right e) → d (act (p x).symm (act (p x) e)) x = true) at w
    rw [eq] at w
    exact ⟨fun a => w.1 ((p x).symm_apply_eq.mp a),fun a => w.2 ((p x).symm_apply_eq.mp a)⟩
  have ex : ∃ i, x ∈ sample left right d i := ⟨_,hit⟩
  rw [winner,dite_eq_left ex,unique d x _ _ ex.choose_spec hit,Equiv.apply_symm_apply]

variable [Fintype I] [Fintype X]

/-- Translate by a uniform independent shift at each label. For fixed
shifts this only permutes the fair coins; for fixed coins it permutes
all assignments, including at labels won by no slot. -/
theorem uniformize {P : (Edge I → X → Bool) → Prop} {Q : (X → I) → Prop} {δ : ℝ}
    {fo : Fintype (Edge I → X → Bool)} (h : @Rare _ fo P δ)
    (imp : ∀ d u, (∀ i x, x ∈ sample left right d i → u x = i) → Q u → P d) : Rare Q δ := by
  let j := Fintype.equivFin I
  let shift (a : I) := (j.trans (Equiv.addRight (j a))).trans j.symm
  have symm (a b : I) : shift a b = shift b a := by simp [shift,add_comm]
  let D := Edge I → X → Bool
  let move (u : X → I) := relabel (fun x => shift (u x))
  let perm (d : D) : Equiv.Perm (X → I) :=
    ⟨fun u x => shift (winner d x) (u x),fun u x => (shift (winner d x)).symm (u x),
      fun u => funext fun x => Equiv.symm_apply_apply _ _,fun u => funext fun x => Equiv.apply_symm_apply _ _⟩
  have bound (u : X → I) : @Rare D fo (fun d => Q (perm d u)) δ := by
    apply @Coins.Rare.precompose _ _ fo fo _ _ _ h (move u)
    intro d
    apply imp
    intro i x hx
    change shift (winner d x) (u x) = i
    rw [symm]; exact covers d _ i x hx
  have le := sum_le_sum (s := univ) (fun u _ => bound u)
  change (∑ u, ∑ d : D, bit (Q (perm d u))) ≤ ∑ _u : X → I, δ * Fintype.card D at le
  rw [sum_comm] at le
  have uniform (d : D) : ∑ u, bit (Q (perm d u)) = ∑ u, bit (Q u) :=
    Equiv.sum_comp (perm d) (fun u => bit (Q u))
  simp only [uniform,sum_const,card_univ,nsmul_eq_mul] at le
  unfold Rare
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos (α := D) : 0 < (Fintype.card D:ℝ))
  exact le.trans_eq (by ac_rfl)

universe w
variable {σ F : Type*} [Field F] [Fintype σ]

def Failure (T : (I → X) → MvPolynomial σ F) (H c : ℝ) (u : X → I) :=
  ∃ (K : Type w) (_ : Field K) (ψ : MvPolynomial σ F →+* K) (n : ℕ),
    H ≤ essential left right (ψ ∘ T) ∧ Fits (ψ ∘ T) (fun i => {x | u x = i}) n ∧
    (n:ℝ) < c * essential left right (ψ ∘ T)

theorem sampling {A : ℕ → ℕ} (analytic : Release.Analytic.{0} A X)
    (stable : ∀ (J : Type v) [Fintype J], Stability.{0} A J X) (extension : Stability.{w} A I X)
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (degree : ∀ x, (T x).totalDegree ≤ b)
    (H : ℝ) (hH : (transferLoss A (Fintype.card I):ℝ) * cutoff b (Fintype.card I) *
      ((Fintype.card σ:ℝ)+1) ≤ H) :
    Rare (Failure.{v,w} T H (fraction b (Fintype.card I) / transferLoss A (Fintype.card I)))
      (exp (-(fraction b (Fintype.card I) / transferLoss A (Fintype.card I) * H))) := by
  have h := PartitionRank.sampling (I := I) (E := Edge I) analytic stable extension left right (fun e => e.property)
    (fun _ _ eq => Subtype.ext eq) T b degree H hH
  refine @uniformize I X _ _ _ _ _ _ _ h ?_
  rintro d u sub ⟨K,inst,ψ,n,high,⟨V,hv,eq⟩,short⟩
  exact ⟨K,inst,ψ,n,high,⟨V,hv,fun x hx => eq _ (fun i => sub i _ (hx i))⟩,short⟩

end PartitionRank.Uniform
end
