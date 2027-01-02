module

public import ExteriorLaurent

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open PackedSigns Ops

/-! Rows are centered at the zero radius frequency. Retain both signs in
each coordinate: the defect charge bounds the whole complex polynomial,
not just its real part. The decoder is untrusted: the signed support,
initial values, equation defects and output bounds are checked separately. -/

structure Sample where
  cols : ℕ
  rows : List (ℕ × ℕ)

namespace Sample

/-- Scatter compact lanes to wider lanes by splitting every block in two
at each step. This only constructs a candidate; `valid` checks the result. -/
def spread (width total : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v
  | k+1,v =>
    let h := 2^k
    let mask := (2^(width*total)-1) / (2^(width*h)-1) * (2^(128*h)-1)
    spread width total k ((v + (v <<< ((width-128)*h))) &&& mask)

def row (w count v : ℕ) : ℤ :=
  if count = 0 then 0 else
  let k := if count = 1 then 0 else (count-1).log2 + 1
  (spread (w+1) (2^k) k v : ℤ) - (ones w count : ℤ)*2^127

def mirror (w shift center : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (count,v) :: vs =>
    let z := row w count v <<< ((w+1)*(center-count/2))
    z + (z <<< (2*shift*vs.length)) + (mirror w shift center vs <<< shift)

def word (stride w : ℕ) (a : Sample) := mirror w ((w+1)*stride) (a.cols/2) a.rows

def height (a : Sample) := 2*(a.rows.length-1)+1

def valid (stride w : ℕ) (a : Sample) :=
  Plane.source w stride a.cols a.height (2^128) (a.word stride w)

def plane (stride w : ℕ) (a : Sample) : Laurent stride w :=
  ⟨⟨a.cols,a.height,a.height*a.cols*2^128,a.word stride w⟩,a.cols/2,a.rows.length-1,2^117⟩

variable {stride w : ℕ} {a : Sample} {x y : ℂ}

theorem realizes (h : a.valid stride w) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ z, Eval x y (a.plane stride w) z := by
  obtain ⟨p,hp,he,hm⟩ := Plane.source_plane h
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  refine ⟨Plane.atXY x y p / (2:ℂ)^117 / x^(a.cols/2) / y^(a.rows.length-1),
    Nat.two_pow_pos 117, p, ⟨hp,hm,he.symm⟩,?_⟩
  simp only [plane, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

end Sample
end SphericalCovering.AngularLoss.Exterior.C16.Laurent
