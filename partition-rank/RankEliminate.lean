module

public import RankReleaseBox

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart GraphWitness Output

variable {k : ℕ} {E J X F : Type*} [Field F] [Fintype X] [Fintype J]
  {l r : E → Axis k} {D : Finset X} {i : Fin k} {S : System k J X F}
  {s : Finset (Fin k)} {t : List (Fin k)} {T : Tensor k X F} {m : ℕ}

def Uniform (l r : E → Axis k) (S : System k J X F) (D : Finset X) (s : Finset (Fin k))
    (t : List (Fin k)) (T : Tensor k X F) (m : ℕ) :=
  ∀ B, Admissible l r B → Free D B → ∀ z, System.Supported (B ∘ some) z →
    S.Solves (RingHom.id F) z → Light B t (part s T z) m

theorem eliminate (o : X) (hi : i ∉ s) (hs : Focus S (insert i s))
    (last : ∀ j, i ∈ S.s j → S.last j = i) (G : Site S l r D i)
    (h : Uniform l r S D (insert i s) t T m) (Δ : Finset F) (n : ℕ)
    (budget : (G.p.n + (n+1)) * s.card < Δ.card * (n+1)) :
    ∃ U, Cost (T-U) ((G.p.n+1) * 2^s.card) ∧
      Uniform l r G.next G.L s (i::t) U (2^s.card * (2^s.card * n) + (2^s.card * Δ.card) * m) := by
  let d := MvPolynomial.eval 0 (G.p.mat (G.matrix s)).det
  let c := d⁻¹
  refine ⟨c • G.raw s T,?_,?_⟩
  · have hc : c * d = 1 := inv_mul_cancel₀ (G.invertible s)
    have cost := read_price hi G.p (G.matrix s) (locality T G.a) c hc
    rw [recover] at cost; exact cost
  intro B hb fr z hz hzsol
  obtain ⟨K,inst,L,card,rep⟩ := G.interpolate o hb fr hi hs T z hz hzsol Δ n budget
  let e := Fintype.equivFin K
  let H : (X → F) →ₗ[F] Fin (Fintype.card K) → F :=
    { toFun := fun v j => applyRow L v (e.symm j)
      map_add' := by intros; ext; simp [row_add]
      map_smul' := by intros; ext; simp [row_smul] }
  let Y := Samples (↥s) Δ
  refine ⟨_,Fintype.card Y * m,H,Nat.add_le_add card (by simp [Y,Samples]),?_⟩
  intro v hv
  have ker : applyRow L v = 0 := by
    ext j; simpa [H] using congrFun hv (e j)
  obtain ⟨w,supp,sol,eq⟩ := rep v ker
  let a (y : Y) := G.blend s z y.1 y.2
  let f (y : Y) := slice i (part s T (a y)) (w y)
  have small (y : Y) : Light B t (f y) m := by
    obtain ⟨adm,fresh⟩ := G.enlarged hb fr
    have support : System.Supported (fun j => G.A (some j) ∪ B (some j)) (Function.update (a y) i (w y)) := by
      intro j b hx
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact supp y b hx
      · rw [Function.update_of_ne e]; exact G.supported hz s y.1 y.2 j b hx
    have light := h _ adm fresh _ support (substitute (G.solves hi hzsol y.1 y.2) last _ (sol y))
    have e : part s T (Function.update (a y) i (w y)) = part s T (a y) := by
      apply part_congr
      intro j hj; exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    rw [insert_part hi,e,Function.update_self] at light
    exact light.restrict (fun _ _ h => Or.inr h)
  have total := Light.sum univ f small
  rw [card_univ,show ∑ y, f y = _ from eq] at total
  have scale : part s (c • G.raw s T) z = c • part s (G.raw s T) z := by
    ext; simp [part,mul_sum,mul_assoc]
  rw [scale,show slice i (c • part s (G.raw s T) z) (clip (B (some i)) v) =
    c • slice i (part s (G.raw s T) z) (clip (B (some i)) v) by ext; simp [slice,mul_sum,mul_assoc]]
  exact total.scale c

end PartitionRank.Release
end
