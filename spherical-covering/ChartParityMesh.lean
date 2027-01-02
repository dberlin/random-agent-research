module

public import ChartParityMeshData

@[expose] public section
namespace SphericalCovering.ChartParityMesh
open ChartHighTemplate ChartHighTree ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartPartition

set_option maxRecDepth 30000 in
/-- The same finite plan and the same outer envelope serve the whole column.
Only the dimension-dependent recurrence in the verifier changes. -/
theorem both : [103,105].all (fun n => Fast.pass 8 mesh (card n).n outer (card n).mass) = true := by
  decide +kernel

variable {n order : ℕ}

theorem signed (hn : n = 103 ∨ n = 105) : Fast.pass 8 mesh (card n).n outer (card n).mass = true :=
  List.all_eq_true.mp both n (by simpa using hn)

lemma edges (hn : 1 ≤ n) : ((card n).left:ℝ) = edge n 45 ∧ ((card n).right:ℝ) = edge n 46 := by
  have h : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  simp only [Card.left,Card.right,Card.mid,Card.width,card,edge]
  push_cast
  rw [abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)-1)*(1/500))]
  constructor <;> ring

theorem checked (hn : n = 103 ∨ n = 105) (psi : Enclosure) (path : PricePath n order (9/50))
    (bounds : (Card.data (Card.affine_of_valid (valid hn)) path).input.Quotients ((card n).hull psi))
    (rows : ChartShared.Rows n (card n).left (card n).U (card n).δ (costs n).real 0
      (Real.sqrt ((n:ℝ)-2))) : Checked n (edge n 45) (edge n 46) := by
  obtain ⟨hl,hr⟩ := edges (n := n) (by omega)
  rw [← hl,← hr]
  exact Fast.grouped (s := card n) (q := costs n) (m := mesh) (F := outer) (order := order)
    8 psi path (valid hn) (fits hn) (signed hn) bounds rows

end SphericalCovering.ChartParityMesh
