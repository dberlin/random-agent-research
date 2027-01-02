module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGrid32
open SignedGaussianKernel

def band : Band := ⟨218,45,190,200,152,1500,1280⟩

theorem valid : band.Valid := by constructor <;> decide

def weights : List ℕ := [
  33262518443, 33258383412, 33254194382, 33249948739, 33245651131, 33241301956,
  33236901602, 33232450460, 33227948920, 33223397367, 33218796184, 33214145579,
  33209439405, 33204684607, 33199881559, 33195030632, 33190132199, 33185186628,
  33180194284, 33175154801, 33170062156, 33164923696, 33159739777, 33154510755,
  33149236989, 33143918828, 33138556624, 33133142053, 33127683997, 33122182808,
  33116638829, 33111052406, 33105423875, 33099748824, 33094027580, 33088265111,
  33082461747, 33076617821, 33070733665, 33064804872]

def base := 8
def last := 47
def floor (i : ℕ) : ℕ := weights[i-base]?.getD 0

private def accepted (i : ℕ) : Bool :=
  decide (floor i*(band.height*S) ≤ 1000000000000*band.total i i)

private theorem t8 : accepted 8 := by decide +kernel
private theorem t9 : accepted 9 := by decide +kernel
private theorem t10 : accepted 10 := by decide +kernel
private theorem t11 : accepted 11 := by decide +kernel
private theorem t12 : accepted 12 := by decide +kernel
private theorem t13 : accepted 13 := by decide +kernel
private theorem t14 : accepted 14 := by decide +kernel
private theorem t15 : accepted 15 := by decide +kernel
private theorem t16 : accepted 16 := by decide +kernel
private theorem t17 : accepted 17 := by decide +kernel
private theorem t18 : accepted 18 := by decide +kernel
private theorem t19 : accepted 19 := by decide +kernel
private theorem t20 : accepted 20 := by decide +kernel
private theorem t21 : accepted 21 := by decide +kernel
private theorem t22 : accepted 22 := by decide +kernel
private theorem t23 : accepted 23 := by decide +kernel
private theorem t24 : accepted 24 := by decide +kernel
private theorem t25 : accepted 25 := by decide +kernel
private theorem t26 : accepted 26 := by decide +kernel
private theorem t27 : accepted 27 := by decide +kernel
private theorem t28 : accepted 28 := by decide +kernel
private theorem t29 : accepted 29 := by decide +kernel
private theorem t30 : accepted 30 := by decide +kernel
private theorem t31 : accepted 31 := by decide +kernel
private theorem t32 : accepted 32 := by decide +kernel
private theorem t33 : accepted 33 := by decide +kernel
private theorem t34 : accepted 34 := by decide +kernel
private theorem t35 : accepted 35 := by decide +kernel
private theorem t36 : accepted 36 := by decide +kernel
private theorem t37 : accepted 37 := by decide +kernel
private theorem t38 : accepted 38 := by decide +kernel
private theorem t39 : accepted 39 := by decide +kernel
private theorem t40 : accepted 40 := by decide +kernel
private theorem t41 : accepted 41 := by decide +kernel
private theorem t42 : accepted 42 := by decide +kernel
private theorem t43 : accepted 43 := by decide +kernel
private theorem t44 : accepted 44 := by decide +kernel
private theorem t45 : accepted 45 := by decide +kernel
private theorem t46 : accepted 46 := by decide +kernel
private theorem t47 : accepted 47 := by decide +kernel

theorem checked {i : ℕ} (hl : 8 ≤ i) (hr : i ≤ 47) :
    floor i*(band.height*S) ≤ 1000000000000*band.total i i := by
  have h : accepted i := by
    interval_cases i
    · exact t8
    · exact t9
    · exact t10
    · exact t11
    · exact t12
    · exact t13
    · exact t14
    · exact t15
    · exact t16
    · exact t17
    · exact t18
    · exact t19
    · exact t20
    · exact t21
    · exact t22
    · exact t23
    · exact t24
    · exact t25
    · exact t26
    · exact t27
    · exact t28
    · exact t29
    · exact t30
    · exact t31
    · exact t32
    · exact t33
    · exact t34
    · exact t35
    · exact t36
    · exact t37
    · exact t38
    · exact t39
    · exact t40
    · exact t41
    · exact t42
    · exact t43
    · exact t44
    · exact t45
    · exact t46
    · exact t47
  exact of_decide_eq_true h

theorem lower {i : ℕ} (hl : 8 ≤ i) (hr : i ≤ 47) :
    (floor i:ℝ)/1000000000000 ≤ Band.sum valid i :=
  Band.certified valid le_rfl le_rfl (checked hl hr)

end SphericalCovering.SignedGaussianGrid32
