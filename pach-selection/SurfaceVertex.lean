module

public import SurfaceRows
public import PachSphericalSupport

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Simplex
open ApexSection Finset WithLp Metric
open OrthantWitness (Sphere sphericalMass)
open scoped RealInnerProductSpace
variable {d : ℕ} (S : Simplex (d+1)) (i : Fin (d+1))

def Vertex (z : V (d+1)) : Prop := ‖z‖ = 1 ∧ 0 < S.normals i ⬝ᵥ z.ofLp ∧
  ∀ j, j ≠ i → S.normals j ⬝ᵥ z.ofLp = 0

theorem vertex_exists : ∃ z, S.Vertex i z := by
  obtain ⟨w,hw⟩ := surjective_rows S.independent (fun j => if j = i then 1 else 0)
  let x : V (d+1) := toLp 2 w
  have nx : x ≠ 0 := by
    intro h
    have hi : S.normals i ⬝ᵥ x.ofLp = 1 := (hw i).trans (ite_eq_left rfl)
    simp [h] at hi
  have p := norm_pos_iff.mpr nx
  refine ⟨‖x‖⁻¹ • x,norm_smul_inv_norm nx,?_,?_⟩
  · change 0 < S.normals i ⬝ᵥ (‖x‖⁻¹ • w)
    rw [dotProduct_smul,smul_eq_mul,hw,ite_eq_left rfl,mul_one]
    exact inv_pos.mpr p
  · intro j hj
    change S.normals j ⬝ᵥ (‖x‖⁻¹ • w) = 0
    rw [dotProduct_smul,hw,ite_eq_right hj,smul_zero]

/-- Unit tangent directions pointing into every incident hemisphere.
    The ambient normal opposite the vertex is not a constraint. -/
def inward {z : V (d+1)} (e : Frame z) : Set (Sphere d) :=
  {x | ∀ j, j ≠ i → 0 < S.normals j ⬝ᵥ (embed e x.val).ofLp}

private lemma pairing {n : ℕ} (x y : V n) : x.ofLp ⬝ᵥ y.ofLp = ⟪x,y⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

/-- Any orthonormal frame at any such vertex gives the same intrinsic
    angle. This holds for every nondegenerate spherical simplex. -/
theorem angle_surface (hd : 0 < d) {z : V (d+1)} (hz : S.Vertex i z) (e : Frame z) :
    S.angle i = sphericalMass (S.inward i e) := by
  let a (j) : V (d+1) := toLp 2 (S.normals j)
  let b (j) := trans e hz.1 (a j)
  have fixed (j) (hj : j ≠ i) : embed e (b j) = a j := by
    have h : ⟪z,a j⟫ = 0 := by rw [real_inner_comm,← pairing]; exact hz.2.2 j hj
    rw [show b j = trans e hz.1 (a j) from rfl,embed_trans,h,zero_smul,sub_zero]
  have prod (j) (hj : j ≠ i) (x : V d) :
      (b j).ofLp ⬝ᵥ x.ofLp = S.normals j ⬝ᵥ (embed e x).ofLp := by
    change _ = (a j).ofLp ⬝ᵥ (embed e x).ofLp
    rw [pairing,pairing,← fixed j hj]
    exact (e.inner_map_map (b j) x).symm
  let u (j) := (b j).ofLp
  have eq : region (univ.erase i) u = S.inward i e := by
    ext x
    simp only [region,inward,Set.mem_ofPred_eq,mem_erase,mem_univ,and_true]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [show u j = (b j).ofLp from rfl,prod j hj]
  rw [← eq,← row_mass hd]
  refine chance_active _ ?_
  intro j hj k hk
  have f := prod j (mem_erase.mp hj).1 (b k)
  rw [fixed k (mem_erase.mp hk).1] at f
  exact f.symm

end PachSelection.Spherical.Simplex
