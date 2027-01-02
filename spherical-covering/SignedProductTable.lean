module

public import SignedProductChunk00
public import SignedProductChunk01
public import SignedProductChunk02
public import SignedProductChunk03
public import SignedProductChunk04
public import SignedProductChunk05
public import SignedProductChunk06
public import SignedProductChunk07
public import SignedProductChunk08
public import SignedProductChunk09
public import SignedProductChunk10
public import SignedProductChunk11
public import SignedProductChunk12
public import SignedProductChunk13
public import SignedProductChunk14
public import SignedProductChunk15

@[expose] public section
namespace SphericalCovering.SignedProductGrid
open SignedProductMoments Set

/-- Share all evaluations of the working mesh across box refinements.
Beyond the precomputed blocks use the same verified formulas directly. -/
def load : (j : ℕ) → Block j
  | 0 => Chunk00.block
  | 1 => Chunk01.block
  | 2 => Chunk02.block
  | 3 => Chunk03.block
  | 4 => Chunk04.block
  | 5 => Chunk05.block
  | 6 => Chunk06.block
  | 7 => Chunk07.block
  | 8 => Chunk08.block
  | 9 => Chunk09.block
  | 10 => Chunk10.block
  | 11 => Chunk11.block
  | 12 => Chunk12.block
  | 13 => Chunk13.block
  | 14 => Chunk14.block
  | 15 => Chunk15.block
  | j+16 => Block.direct (j+16)

def product (lo hi : ℕ) := productVia load lo hi
def raised (lo hi : ℕ) := raisedVia load lo hi

variable {p lo hi : ℕ} {K m : ℝ}

theorem product_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398)
    (hz : z p K m ∈ Icc ((lo:ℝ)/60000) (((hi:ℝ)+1)/60000)) :
    (product lo hi).Mem p K m := productVia_mem load g hp hu hz

theorem raised_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398)
    (hz : z p K m ∈ Icc ((lo:ℝ)/3333) (((hi:ℝ)+1)/3333)) :
    (raised lo hi).Mem p K m := raisedVia_mem load g hp hu hz

end SphericalCovering.SignedProductGrid
