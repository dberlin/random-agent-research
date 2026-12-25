module
public import WeightedCone
public import WeightedEnergy
public import WeightedDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Delay
open Finset Port

variable {I J Ω : Type} {w : J → ℕ} {x : J → Ω → ℝ}

private theorem hidden {i : J} {D k : ℕ} {p : Ω → ℝ} (hk : k ≤ D)
    (h : p = 0 ∨ (w i ≤ k ∧ Budget w x (k-w i) p)) :
    Cone w x D (fun z => (1-x i z ^ 2) * p z ^ 2) := by
  rcases h with rfl | ⟨hi,h⟩
  · simpa using (Cone.zero (w:=w) (x:=x) (D:=D))
  · exact Cone.generator i (hi.trans hk) (h.mono (Nat.sub_le_sub_right hk _))

theorem CellDegree.mass_cone {i : J} {D k : ℕ} {p : Ω → Cell}
    (h : CellDegree w x (w i) k p) (hk : k ≤ D) :
    Cone w x D (fun z => mass (x i z) (p z)) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold mass energy
  simp only [mul_add]
  exact ((Cone.square (ha.mono hk)).add (Cone.square (hb.mono hk))).add
    ((hidden hk hc).add (hidden hk hd))

variable [Fintype I] (A : Mirror I) (π : I → J) (pos : ∀ i, 0 < w i)

/-- The variance and the energy identity give the certificate on the entire
ambient space, not merely on the finite set that determines the reflection. -/
theorem square_certificate (x : J → Ω → ℝ) {T : ℕ} (hT : 0 < T)
    (hA : ∀ u v, dot (A u) (A v) = dot u v) :
    let s := fun z => scalar A (fun i => w (π i)) (fun i => pos (π i)) (fun i => x (π i) z)
    Budget w x (T-1) (fun z => mean T (s z)) ∧
      Cone w x (T-1) (fun z => 1 - mean T (s z)^2) := by
  let r (i : I) := w (π i)
  let t (z : Ω) (i : I) := x (π i) z
  have hr (i) : 0 < r i := pos (π i)
  have ht (i) : Budget w x (r i) (fun z => t z i) := Budget.var (π i)
  let s (z : Ω) := scalar A r hr (t z)
  have hm := mean_degree A r hr t ht T
  refine ⟨hm,?_⟩
  change Cone w x (T-1) (fun z => 1 - mean T (s z)^2)
  simp_rw [mean_variance hT]
  refine Cone.mean T (fun j z => (s z j-mean T (s z))^2 + (1-(s z j)^2)) ?_
  intro j hj
  refine (Cone.square (((scalar_degree A r hr t ht j).mono
    (Nat.sub_le_sub_right hj 1)).sub hm)).add ?_
  have e (z : Ω) : 1 - (s z j)^2 = ∑ i, ∑ k ∈ window (r i) j,
      mass (t z i) (emitted A r hr (t z) i k) :=
    (eq_sub_of_add_eq' (conservation A r hr (t z) hA j)).symm
  simp_rw [e]
  refine Cone.sum univ (fun i z => ∑ k ∈ window (r i) j,
    mass (t z i) (emitted A r hr (t z) i k)) fun i _ => ?_
  refine Cone.sum (window (r i) j) (fun k z => mass (t z i) (emitted A r hr (t z) i k))
    fun k hk => ?_
  have lt := (mem_Ico.mp hk).2
  exact CellDegree.mass_cone (i:=π i) ((frame_degree A r hr t ht k).2 i) (by omega)

#check CellDegree.mass_cone
#print axioms CellDegree.mass_cone
#check square_certificate
#print axioms square_certificate
end PartialComposition.Weighted.Delay
