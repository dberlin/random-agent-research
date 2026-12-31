module

public import PachSignedMix
public import PachRate

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Metric Finset
open scoped Pointwise
variable {d : ℕ}

abbrev Sphere (d : ℕ) := sphere (0 : V d) 1

def directions (A : Set (Sphere d)) := (Subtype.val : Sphere d → V d) '' A

def Separated (A : Fin d → Set (Sphere d)) := Independent (fun i => convexHull ℝ (directions (A i)))

def sector (A : Set (Sphere d)) := Set.Ioo (0:ℝ) 1 • directions A

/-- Normalized surface area, not the mass of the whole antipodal pair. -/
def sphericalMass (A : Set (Sphere d)) :=
  (volume : Measure (V d)).toSphere.real A / (volume : Measure (V d)).toSphere.real Set.univ

lemma sector_ball (A : Set (Sphere d)) : sector A ⊆ closedBall 0 1 := by
  rintro _ ⟨t,ht,_,⟨x,_,rfl⟩,rfl⟩
  have hx : ‖(x : V d)‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hx,mul_one]
  exact ht.2.le

lemma sector_mass (hd : 0 < d) {A : Set (Sphere d)} (ha : MeasurableSet A) :
    volume.real (sector A) = ballKappa d * sphericalMass A := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hu : (volume : Measure (V d)).toSphere.real Set.univ = (d:ℝ)*ballKappa d := by
    rw [Measure.toSphere_real_apply_univ,ballKappa,Measure.addHaar_closedBall_eq_addHaar_ball]
    simp [V,Measure.real]
  have he : (volume : Measure (V d)).toSphere.real A = (d:ℝ)*volume.real (sector A) := by
    rw [Measure.real,Measure.toSphere_apply' _ ha,ENNReal.toReal_mul,ENNReal.toReal_natCast]
    simp [sector,directions,V,Measure.real]
  rw [sphericalMass,hu,he]
  have h := ballKappa_pos hd
  field_simp

lemma sector_hull {A : Set (Sphere d)} {x : V d} (hx : x ∈ convexHull ℝ (sector A)) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (directions A), x = t • y := by
  let H := convexHull ℝ (directions A)
  let C := {z : V d | ∃ t : ℝ, 0 < t ∧ ∃ y ∈ H, z = t • y}
  have hc : Convex ℝ C := by
    rintro _ ⟨s,hs,y,hy,rfl⟩ _ ⟨t,ht,z,hz,rfl⟩ a b ha hb hab
    obtain ⟨u,hu,he⟩ := group_pair (convex_convexHull ℝ _) hy hz (mul_nonneg ha hs.le) (mul_nonneg hb ht.le)
    refine ⟨a*s+b*t,?_,u,hu,?_⟩
    · rcases ha.eq_or_lt with h|h
      · rw [← h,zero_add] at hab
        rw [← h,zero_mul,zero_add,hab,one_mul]; exact ht
      · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hb ht.le)
    · rw [smul_smul,smul_smul,he]
  refine convexHull_min (s := sector A) ?_ hc hx
  rintro _ ⟨t,ht,y,hy,rfl⟩
  exact ⟨t,ht.1,y,subset_convexHull ℝ _ hy,rfl⟩

lemma Separated.sector_independent {A : Fin d → Set (Sphere d)} (h : Separated A) :
    Independent (fun i => convexHull ℝ (sector (A i))) := by
  intro x hx
  choose t ht y hy he using fun i => sector_hull (hx i)
  rw [show x = fun i => t i • y i from funext he]
  exact (h y hy).units_smul fun i => Units.mk0 (t i) (ht i).ne'

end PachSelection.OrthantWitness
