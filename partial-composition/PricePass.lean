module

public import PriceLoops

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
open LocalRead
variable {N : ℕ}

def nextRow (N t : ℕ) (l : List ℕ) (W : Vector ℕ (2^labels N)) (P : Vector Cost (2^labels N)) :=
  let masks := scan (labels N)
  let a := fill N t l P masks
  let b := sweep a.1 (groups N)
  let D := store (m:=labels N) fun u =>
    b.1.2[(Fin.ofNat (groups N+1) (load W u)).val]
  (D,a.2+b.2+masks.length)

lemma nextRow_spec (t : ℕ) (l : List ℕ) (W : Vector ℕ (2^labels N)) (P : Vector Cost (2^labels N)) :
    nextRow N t l W P = (layer N t l W P,
      layerVisits (2^labels N) (groups N) (2^weightBits (bits N) l)) := by
  simp only [nextRow,fill_scan,sweep_spec,scan_length,layer,layerVisits]
  apply Prod.ext
  · rfl
  · dsimp only; ring

/-- The output scan uses the first mask bit. Its final store is charged
    even before proving that at least one finite candidate survives. -/
def passes (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Vector Cost (2^labels N) → Cost × ℕ
  | [],P =>
    let z := reduce (fun u => if read u 0 then load P u else ⊤) (scan (labels N))
    (z.1,z.2+1)
  | t::l,P =>
    let a := nextRow N t l W P
    let b := passes N W l a.1
    (b.1,a.2+b.2)

theorem passes_eq (W : Vector ℕ (2^labels N)) (l : List ℕ) (P : Vector Cost (2^labels N)) :
    passes N W l P = pass N W l P := by
  induction l generalizing P with
  | nil => rw [passes,reduce_spec]; rfl
  | cons t l ih => simp only [passes,nextRow_spec,ih,pass,scan_length]

end PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
