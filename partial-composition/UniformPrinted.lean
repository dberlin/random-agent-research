module
public import UniformDecoder

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion (index value value_spec covers flatBits)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open scoped Classical
variable {N : ℕ}

/-- No quotient by equality of terms: every correctly framed high-first
    stream denotes a distinct occurrence. Leading zeroes are mandatory. -/
abbrev Input (N : ℕ) := {xs : List Bool // xs.length = indexBits N (plan N)}

theorem injective_index (N : ℕ) : Function.Injective (fun x : Input N => index N x.val x.property) := by
  rintro ⟨xs,hx⟩ ⟨ys,hy⟩ eq
  have same : value xs = value ys := congrArg Fin.val eq
  apply Subtype.ext
  change xs = ys
  apply List.reverse_injective
  apply List.ext_getElem
  · rw [List.length_reverse,List.length_reverse,hx,hy]
  · intro i hi hj
    have e := (value_spec xs).2 i
    rw [same,(value_spec ys).2,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at e
    exact e.symm

noncomputable def occurrence (N : ℕ) : Input N ≃ Fin (termCount N (plan N)) :=
  Equiv.ofBijective (fun x => index N x.val x.property) ⟨injective_index N,by
    intro i
    obtain ⟨xs,h,eq⟩ := covers i
    exact ⟨⟨xs,h⟩,eq⟩⟩

/-- A numerical polynomial bound in N. The controller itself does not
    know or test this deadline. -/
theorem polynomial_bound (large : 16 ≤ depth N) :
    2^37*N^8*(Nat.log 2 N+1)^3 ≤ N^12 := by
  have sz := base_size large
  have d : Nat.log 2 N+1 ≤ N := Nat.log_lt_self 2 (by omega)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right (N^8) (show 2^37 ≤ N by omega))
    (Nat.pow_le_pow_left d 3)).trans_eq (by ring)

/-- The list from the degree proof itself, in the original order. The
    machine receives just two bit streams and halts with the color and
    one d-bit address per position, in order. Both bijections are only
    specifications; neither appears in `boot` or `tick`. -/
theorem uniform_printed (large : 16 ≤ depth N) :
    ∃ P : Printed N,
      P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.terms.card = 2^indexBits N (plan N) ∧
      31 * P.width ≤ indexBits N (plan N) ∧ indexBits N (plan N) ≤ 80 * P.width ∧
      N < 2^68 * bdeg P.family.promise ∧
      Deg (ordinary (Fin N)).coord P.width P.signedList ∧
      (∀ x b, P.family.promise x = some b → P.signedList x = sgn b) ∧
      (∀ x b, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      ∃ (terms : Input N ≃ Kept P.family)
        (places : Fin (groups N ^ (plan N).length) ≃ P.L),
        ∀ x : Input N,
          let i := (terms x).val
          let keys := List.ofFn fun j => (P.family.key i (places j)).val
          let out := P.family.color i :: flatBits (Nat.log 2 N+1) keys
          ∃ n ≤ N^12, Path tick Machine.live (boot (binary N) x.val) n (.run (Routing.stop N out)) ∧
            ¬ Machine.live (.run (Routing.stop N out)) := by
  obtain ⟨P,width,_,count,lo,hi,hard,deg,sign,⟨terms,places,correct⟩,_,_,_,circuit,_⟩ :=
    explicit_linear large
  rw [termCount_dyadic] at count
  rw [count] at lo hi
  refine ⟨P,width,count,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lo,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi,hard,deg,sign,circuit,
    (occurrence N).trans terms,places,?_⟩
  intro x
  let i := index N x.val x.property
  let z := emitTerm N large i
  have color : z.1 = P.family.color (terms i).val := (correct i).1
  have keys : z.2.1.toList = List.ofFn (fun j => (P.family.key (terms i).val (places j)).val) := by
    apply List.ext_getElem
    · simp
    · intro j _ hj
      rw [List.length_ofFn] at hj
      rw [List.getElem_ofFn,Vector.getElem_toList]
      exact (correct i).2.2 ⟨j,hj⟩
  obtain ⟨⟨n,bound,run⟩,_⟩ := uniform_run large x.val x.property
  refine ⟨n,bound.trans (polynomial_bound large),?_⟩
  change Path tick Machine.live _ _ (.run (Routing.stop N (P.family.color (terms i).val ::
    flatBits (Nat.log 2 N+1) (List.ofFn (fun j => (P.family.key (terms i).val (places j)).val))))) ∧ _
  constructor
  · rw [← color,← keys]; exact run
  · exact fun h => h

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
