module

public import PachRefineOrder

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp
variable {d : ℕ} {ι : Type*} [Fintype ι] {Q : ι → Mat d}

def Cover (Q : ι → Mat d) (A : Mat d) : Prop :=
  ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ ((∑ j, p j • Q j)-A).PosSemidef

lemma Cover.weaken {A B : Mat d} (h : Cover Q A) (le : (A-B).PosSemidef) : Cover Q B := by
  obtain ⟨p,nn,mass,hp⟩ := h
  exact ⟨p,nn,mass,by simpa only [sub_add_sub_cancel] using hp.add le⟩

lemma cover_convex (Q : ι → Mat d) : Convex ℝ {A | Cover Q A} := by
  rintro A ⟨p,hp,mp,ap⟩ B ⟨q,hq,mq,bq⟩ a b ha hb eq
  refine ⟨fun j => a*p j+b*q j,fun j => add_nonneg (mul_nonneg ha (hp j)) (mul_nonneg hb (hq j)),?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,mp,mq,mul_one,mul_one,eq]
  have z := (ap.smul ha).add (bq.smul hb)
  simp only [smul_sub,Finset.smul_sum,smul_smul] at z
  simp only [add_smul,sum_add_distrib]
  rwa [sub_add_sub_comm] at z

lemma outer_psd (u : Vec d) : (vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star u

lemma outer_jensen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) (x y : Vec d) :
    (a • vecMulVec x x + b • vecMulVec y y - vecMulVec (a • x+b • y) (a • x+b • y)).PosSemidef := by
  have eq : a • vecMulVec x x + b • vecMulVec y y - vecMulVec (a • x+b • y) (a • x+b • y) =
      (a*b) • vecMulVec (x-y) (x-y) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,Pi.add_apply,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [show b = 1-a by linarith only [sum]]
    ring
  rw [eq]
  exact (outer_psd _).smul (mul_nonneg ha hb)

lemma Cover.atom {A : Mat d} (j : ι) (dom : (Q j-A).PosSemidef) : Cover Q A := by
  classical
  refine ⟨fun k => if j = k then 1 else 0,fun k => by by_cases e : j = k <;> simp [e],by simp,?_⟩
  simpa [ite_smul] using dom

lemma cover_hull {y : ι → Vec d} (dom : ∀ j, (Q j-vecMulVec (y j) (y j)).PosSemidef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ
      (Set.range (fun j => toLp 2 (y j)) ∪ Set.range (fun j => -toLp 2 (y j)))) :
    Cover Q (vecMulVec x.ofLp x.ofLp) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | Cover Q (vecMulVec z.ofLp z.ofLp)}
  have hc : Convex ℝ S := by
    intro u hu v hv a b ha hb sum
    have h : Cover Q (a • vecMulVec u.ofLp u.ofLp + b • vecMulVec v.ofLp v.ofLp) :=
      cover_convex Q hu hv ha hb sum
    exact h.weaken (outer_jensen ha hb sum u.ofLp v.ofLp)
  refine convexHull_min ?_ hc hx
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact Cover.atom j (dom j)
  have eq : vecMulVec (-y j) (-y j) = vecMulVec (y j) (y j) := by
    ext i k; simp [vecMulVec_apply]
  change Cover Q (vecMulVec (-y j) (-y j))
  rw [eq]
  exact Cover.atom j (dom j)

lemma cover_moments {y : ι → Vec d} (dom : ∀ j, (Q j-vecMulVec (y j) (y j)).PosSemidef)
    {H : Mat d} (h : H ∈ convexHull ℝ ((fun z : EuclideanSpace ℝ (Fin d) => vecMulVec z.ofLp z.ofLp) ''
      convexHull ℝ (Set.range (fun j => toLp 2 (y j)) ∪ Set.range (fun j => -toLp 2 (y j))))) :
    Cover Q H := by
  refine convexHull_min ?_ (cover_convex Q) h
  rintro _ ⟨z,hz,rfl⟩
  exact cover_hull dom hz

end PachSelection.Refine
