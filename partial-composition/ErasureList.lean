module

public import LinearExplicit
public import ErasureDegrees

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open scoped Classical
variable {N : ℕ} {P : Printed N}

abbrev Width (N : ℕ) := groups N ^ (plan N).length
abbrev Address (N : ℕ) := Fin (termCount N (plan N))

lemma printed_keys (large : 16 ≤ depth N) (a : Access N (plan N) P) :
    ∃ (terms : Address N ≃ Kept P.family) (places : Fin (Width N) ≃ P.L),
      ∀ i, (emitTerm N large i).1 = P.family.color (terms i).val ∧
        ∀ j : Fin (Width N), (emitTerm N large i).2.1[j.val] =
          (P.family.key (terms i).val (places j)).val := by
  obtain ⟨terms,places,correct⟩ := a.indexed (valid large)
  refine ⟨terms,places,fun i => ⟨(correct i).1,fun j => ?_⟩⟩
  exact ((materialize_spec (valid large) (plan N) (unpack N (plan N) i)).2 j).trans
    ((correct i).2 j)

lemma valid_key (large : 16 ≤ depth N) (i : Address N) (j : Fin (Width N)) :
    (emitTerm N large i).2.1[j.val] < N := by
  obtain ⟨P,⟨a⟩,_⟩ := linear_promise_degrees large
  obtain ⟨terms,places,correct⟩ := printed_keys large a
  rw [(correct i).2 j]
  exact Fin.isLt _

/-- Direct semantics of the uniform printer: every index counts, with
    no quotient by the set of addresses or the emitted term value. -/
def emitted (large : 16 ≤ depth N) : Family (Fin N) (Fin (Width N)) (Address N) where
  used _ := true
  color i := (emitTerm N large i).1
  key i j := ⟨(emitTerm N large i).2.1[j.val],valid_key large i j⟩

theorem same_list (large : 16 ≤ depth N) (a : Access N (plan N) P) :
    (emitted large).promise = P.family.promise := by
  obtain ⟨terms,places,correct⟩ := printed_keys large a
  have key (i j) : (emitted large).key i j = P.family.key (terms i).val (places j) :=
    Fin.ext ((correct i).2 j)
  funext x
  have hit (i) : (emitted large).Hits x i ↔ P.family.Hits x (terms i).val := by
    constructor
    · refine fun h => ⟨(terms i).property,?_⟩
      intro l
      obtain ⟨j,rfl⟩ := places.surjective l
      rw [← key]
      exact h.2 j
    exact fun h => ⟨rfl,fun j => by rw [key]; exact h.2 _⟩
  have same (b) : (emitted large).Unique x b ↔ P.family.Unique x b := by
    constructor
    · rintro ⟨i,hi,hb,only⟩
      refine ⟨_,(hit _).mp hi,(correct i).1.symm.trans hb,fun w hw => ?_⟩
      obtain ⟨j,hj⟩ := terms.surjective ⟨w,hw.1⟩
      have eq := only j ((hit j).mpr (by rw [hj]; exact hw))
      exact (congrArg Subtype.val hj).symm.trans (congrArg (fun l => (terms l).val) eq)
    rintro ⟨w,hw,hb,only⟩
    obtain ⟨i,hi⟩ := terms.surjective ⟨w,hw.1⟩
    refine ⟨i,(hit i).mpr (by rw [hi]; exact hw),?_,?_⟩
    · exact (correct i).1.trans (by rw [hi]; exact hb)
    intro j hj
    apply terms.injective
    rw [hi]
    exact Subtype.ext (only _ ((hit j).mp hj))
  let out (A : Bool → Prop) := if h : ∃ b, A b then some h.choose else none
  exact congrArg out (funext fun b => propext (same b))

def erased (large : 16 ≤ depth N) (E : Finset (Cube (Fin N))) : Promise (Cube (Fin N)) :=
  fun x => if x ∈ E then none else (emitted large).promise x

lemma same_after (large : 16 ≤ depth N) (a : Access N (plan N) P) (E : Finset (Cube (Fin N))) :
    erased large E = remaining P E := by
  unfold erased remaining
  rw [same_list large a]

end PartialComposition.Secret.Linear.Erasure
