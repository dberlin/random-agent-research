module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGrid20
open SignedGaussianKernel

def band : Band := ⟨222,45,187,200,152,1500,1280⟩

theorem valid : band.Valid := by constructor <;> decide

def weights : List ℕ := [
  31982453507, 31978193630, 31973880898, 31969521800, 31965117674, 31960668865,
  31956175720, 31951638577, 31947053788, 31942420652, 31937744411, 31933025403,
  31928263964, 31923460421, 31918610705, 31913714266, 31908776591, 31903798002,
  31898778825, 31893719384, 31888611549, 31883462199, 31878273418, 31873045519,
  31867778820, 31862468403, 31857114181, 31851721971, 31846292084, 31840824823,
  31835316067, 31829763593, 31824174540, 31818549209, 31812887904, 31807184908,
  31801440629, 31795661146]

def base := 45
def last := 82
def floor (i : ℕ) : ℕ := weights[i-base]?.getD 0

private def accepted (i : ℕ) : Bool :=
  decide (floor i*(band.height*S) ≤ 1000000000000*band.total i i)

private theorem t45 : accepted 45 := by decide +kernel
private theorem t46 : accepted 46 := by decide +kernel
private theorem t47 : accepted 47 := by decide +kernel
private theorem t48 : accepted 48 := by decide +kernel
private theorem t49 : accepted 49 := by decide +kernel
private theorem t50 : accepted 50 := by decide +kernel
private theorem t51 : accepted 51 := by decide +kernel
private theorem t52 : accepted 52 := by decide +kernel
private theorem t53 : accepted 53 := by decide +kernel
private theorem t54 : accepted 54 := by decide +kernel
private theorem t55 : accepted 55 := by decide +kernel
private theorem t56 : accepted 56 := by decide +kernel
private theorem t57 : accepted 57 := by decide +kernel
private theorem t58 : accepted 58 := by decide +kernel
private theorem t59 : accepted 59 := by decide +kernel
private theorem t60 : accepted 60 := by decide +kernel
private theorem t61 : accepted 61 := by decide +kernel
private theorem t62 : accepted 62 := by decide +kernel
private theorem t63 : accepted 63 := by decide +kernel
private theorem t64 : accepted 64 := by decide +kernel
private theorem t65 : accepted 65 := by decide +kernel
private theorem t66 : accepted 66 := by decide +kernel
private theorem t67 : accepted 67 := by decide +kernel
private theorem t68 : accepted 68 := by decide +kernel
private theorem t69 : accepted 69 := by decide +kernel
private theorem t70 : accepted 70 := by decide +kernel
private theorem t71 : accepted 71 := by decide +kernel
private theorem t72 : accepted 72 := by decide +kernel
private theorem t73 : accepted 73 := by decide +kernel
private theorem t74 : accepted 74 := by decide +kernel
private theorem t75 : accepted 75 := by decide +kernel
private theorem t76 : accepted 76 := by decide +kernel
private theorem t77 : accepted 77 := by decide +kernel
private theorem t78 : accepted 78 := by decide +kernel
private theorem t79 : accepted 79 := by decide +kernel
private theorem t80 : accepted 80 := by decide +kernel
private theorem t81 : accepted 81 := by decide +kernel
private theorem t82 : accepted 82 := by decide +kernel

theorem checked {i : ℕ} (hl : 45 ≤ i) (hr : i ≤ 82) :
    floor i*(band.height*S) ≤ 1000000000000*band.total i i := by
  have h : accepted i := by
    interval_cases i
    · exact t45
    · exact t46
    · exact t47
    · exact t48
    · exact t49
    · exact t50
    · exact t51
    · exact t52
    · exact t53
    · exact t54
    · exact t55
    · exact t56
    · exact t57
    · exact t58
    · exact t59
    · exact t60
    · exact t61
    · exact t62
    · exact t63
    · exact t64
    · exact t65
    · exact t66
    · exact t67
    · exact t68
    · exact t69
    · exact t70
    · exact t71
    · exact t72
    · exact t73
    · exact t74
    · exact t75
    · exact t76
    · exact t77
    · exact t78
    · exact t79
    · exact t80
    · exact t81
    · exact t82
  exact of_decide_eq_true h

theorem lower {i : ℕ} (hl : 45 ≤ i) (hr : i ≤ 82) :
    (floor i:ℝ)/1000000000000 ≤ Band.sum valid i :=
  Band.certified valid le_rfl le_rfl (checked hl hr)

end SphericalCovering.SignedGaussianGrid20
