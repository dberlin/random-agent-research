module

public import AtomProgram
public import AtomTotal

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Schedule Branch Exec TM CoverScan SignedRepair

lemma unary_code {f : ℕ → ℕ} (h : N source (fun x => f x.val)) :
    Uniform (fun s => unary (f s)) := by
  obtain ⟨w,p,c,out⟩ := Schedule.emit (f:=fun _ _ => True) h
    (((N.const 1).eq (N.const 1)).congr fun _ => by simp)
  exact ⟨w,p,c,fun x => by rw [out]; simp [unary,List.ofFn_const]⟩

lemma parameters : Uniform (fun s => unary (modulus s (arity s))) ∧
    Uniform (fun s => unary (second s (arity s))) ∧ Uniform (fun s => unary (count s)) ∧
    Uniform (fun s => unary (dim s)) ∧ Uniform (fun s => unary (atoms s)) ∧
    Uniform (fun s => unary (dictionary s).card) := by
  have m := arity_code size_code size.large
  have p := modulus_code size_code m
  exact ⟨unary_code p,unary_code (modulus_code p m),unary_code size.rows,
    unary_code size.width,unary_code size.num,unary_code (dictionary_code size)⟩

/-- Polynomial generation along arbitrary choices, not enumeration of
    the family. The menu uses the direct-parent records and levels of the
    prefix, never a derived support or saturation oracle. -/
theorem along_choices :
    Uniform (fun s => block (tests s)) ∧ Uniform flags ∧ Uniform tables ∧
    Uniform schedule ∧ Uniform (fun s => unary (cap s)) ∧
    ∃ w : Writer, Correct w ∧ Charged w ∧
      (∃ p, Poly p ∧ ∀ (s : ℕ) (xs : List Request), xs.length ≤ s →
        (∀ x ∈ xs, x.s = s) → (xs.map (spend w)).sum ≤ p s) ∧
      ∀ (s : ℕ) (L : List Entry), 0 < tail s → (dictionary s).card + reserved s ≤ s →
        Accepted w (atoms s) (cap s) L → L.map Entry.level = levels s →
        ∃ f : Fin L.length → Table (Data s), Follows s L f ∧ AllGatesSet (result s L f) s ∧
          ∀ g ∈ result s L f, MonotoneTable g := by
  obtain ⟨w,ok,c,paid,_⟩ := polynomial_choices
  exact ⟨tests_writer,write_flags,write_tables,write_schedule,write_cap,w,ok,c,paid,
    fun _ _ => full_path ok⟩

end Multi.UnorderedGap.Atoms
