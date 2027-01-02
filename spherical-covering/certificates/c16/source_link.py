"""Join field, moment, reference, and price certificates to C16Proof.Assembly.

python -B certificates/c16/source_link.py
"""
from middle_controls import ROOT, STRIPS, write_module


BASE = 'SphericalCovering.AngularLoss.Exterior.C16'
CHANNELS = ('U', 'Column', 'Auxiliary', 'M', 'V', 'G')


def emit(root, strip):
    name = strip.title()
    namespace = f'{BASE}.Cone.Contraction.Ordinary.{name}'
    imports = ['ExteriorConeCertifiedSource', f'C16Proof.Slabs.{name}']
    imports += [f'C16Proof.Reference.{name}.{key}' for key in CHANNELS]
    data = ', '.join(f'{key}.reference' for key in CHANNELS)
    proofs = ',\n    '.join(f'{key}.realizes hu hv ht h.{key}' for key in CHANNELS)
    write_module(root/'Targets'/f'{name}.lean', imports, namespace=namespace, body=f'''open Reference.Ordinary.{name}

def targets : Targets := ⟨{data}⟩

theorem checked : targets.Checked .{strip} Slab.Ordinary.{name}.tables := by
  intro u v X T z hu hv ht h
  exact ⟨{proofs}⟩
''')
    imports = [f'C16Proof.Prices.{name}', f'C16Proof.Slabs.{name}.Mass',
               f'C16Proof.Restriction.{name}Neg', f'C16Proof.Restriction.{name}Pos',
               'C16Proof.Seed.Weights']
    halves = []
    for sign, side in (('Neg', 'false'), ('Pos', 'true')):
        box = name+sign
        halves.append(f'''theorem encloses{sign} : Middle.Encloses data .{strip} {side}
    SignedControl.Ordinary.{box}.errors SignedControl.Ordinary.{box}.head :=
  Middle.Matches.encloses source Seed.Ordinary.weights Slab.Ordinary.{name}.valid
    Slab.Ordinary.{name}.prices Middle.Restriction.{box}.restricted Middle.Restriction.{box}.budget
''')
    body = f'''open Laurent.Z.Ordinary

theorem calibrated : Calibrated .{strip} Fields.{name}.fields Fields.{name}.one Fields.{name}.radius :=
  ⟨Fields.{name}.correct, Fields.{name}.one_correct, Fields.{name}.radius_correct⟩

theorem source : Middle.Matches data .{strip} Slab.Ordinary.{name}.tables :=
  Prices.matches_source prices calibrated Moments.{name}.correct checked Slab.Ordinary.{name}.massW

''' + '\n'.join(halves)
    write_module(root/'Sources'/f'{name}.lean', imports, namespace=namespace, body=body)


def main():
    root = ROOT/'.lake'/'c16'/'C16Proof'
    for strip in STRIPS:
        emit(root, strip)
    imports = ['C16Proof.Assembly', *(f'C16Proof.Sources.{s.title()}' for s in STRIPS)]
    proofs = ',\n    '.join(f'{s.title()}.encloses{sign}' for s in STRIPS for sign in ('Neg', 'Pos'))
    write_module(root/'Certified.lean', imports, namespace=BASE, body=f'''open Cone.Contraction.Ordinary

theorem enclosures : Laurent.Z.Ordinary.Enclosures :=
  ⟨{proofs}⟩

theorem remaining_verified (n : ℕ) (K : ℝ) : Remaining n K :=
  remaining_of_enclosures enclosures n K
''')
    write_module(root/'Covering.lean', ['SphericalCovering', 'C16Proof.Certified'],
                 namespace='SphericalCovering', body='''open Module Real

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ} {n : ℕ}

/-- The simplex bound and its two equality cases throughout the calibrated
range, and at all radii from ambient dimension 400 onward. -/
theorem UnitCapCover.calibrated (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (h : 400*capParameter n r ≤ 2401 ∨ 400 ≤ n) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (regularPrice n (capParameter n r) = Fintype.card ι ↔ Extremal n v r) :=
  hc.bound_of_calibration hd hn hr h (AngularLoss.Exterior.C16.remaining_verified _ _)

theorem UnitCapCover.of_tests (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 3 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hsmall : n ≤ 40 → 1 < capParameter n r → regularPrice n (capParameter n r) ≤ Fintype.card ι)
    (hangular : ∀ d : AngularLoss.Band, d.Covers n (capParameter n r) → d ≠ .calibration →
      AngularLoss.AngularInputs n (capParameter n r) d)
    (hchart : ChartRange n (capParameter n r) → ChartPartition.Tests n r) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (41 ≤ n → (regularPrice n (capParameter n r) = Fintype.card ι ↔ Extremal n v r)) :=
  hc.of_comparisons hd hn hr hsmall (fun _ => AngularLoss.Exterior.C16.remaining_verified _ _)
    hangular hchart
''')


if __name__ == '__main__':
    main()
