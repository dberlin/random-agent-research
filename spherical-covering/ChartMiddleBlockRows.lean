module

public import ChartMiddleBlock
import all ChartMiddleCoupledBatch46

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open ChartGaussian.Moments Coupled Coupled.Pilot
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

/-- Upper supports for the triangular cubic contractions, valid across
all of the mass panels. -/
def cubic : Cost.Pattern → Cost.Box
  | [3,3] => ⟨25868/1000000,25868/1000000⟩
  | [3,2,1] => ⟨5353/1000000,5353/1000000⟩
  | [3,1,1,1] => ⟨2565/1000000,2565/1000000⟩
  | [2,2,2] => ⟨1289/1000000,1289/1000000⟩
  | [2,2,1,1] => ⟨288/1000000,288/1000000⟩
  | _ => ⟨0,0⟩

def data (j : ℕ) : Cost.Data :=
  { (row j).data j with
    δ := 2/1000
    e := ⟨2013/100000,2013/100000⟩
    ell := ⟨4615/10000,4615/10000⟩
    cubic := cubic }

private theorem angular : (List.range 180).all (fun j => Cost.valid 46 9 180 j N46K9.hats (data j)) = true := by
  decide +kernel

def Panel.usable (p : Panel) := Compute.better p.law (data 0)

theorem Panel.rows {p : Panel} (hp : p.Good) (hd : p.usable = true) {z : ℝ} (hz : |z| ≤ 1)
    (j : ℕ) (hj : j < 180) : ∃ σ R, RadiusCheck box 46 180 j σ R ∧
    ∃ d : Choice 46, Certified (fun F => RegularChecks F (d.input 9 (2/1000)) (p.value z)) ∧
      let b := d.band 9 180 j (2/1000) R N46K9.hats
      b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b) := by
  have hr := List.all_eq_true.mp checkedRows j (List.mem_range.mpr hj)
  let w : Fin 4 ↪ Fin 46 := Fin.castLEEmb (by decide)
  refine ⟨_,_,Row.radius hr,(p.law.law.signed 5).choice 5 w z,hp.regular z hz w,?_⟩
  have hb : Compute.better p.law (data j) = true := hd
  have hc := (Compute.dominates hb).comparison hz (List.all_eq_true.mp angular j (List.mem_range.mpr hj))
    (by decide) hj w
  rw [show ((data j).δ:ℝ) = 2/1000 by norm_num [data]] at hc
  exact hc

end SphericalCovering.ChartMiddle.Block
