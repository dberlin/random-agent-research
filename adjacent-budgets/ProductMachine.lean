module
public import StackCompiler
public import HashWord
public import ProductLift

@[expose] public section
namespace Adjacent.ProductMachine
open Machine StackCode Adjacent.Runtime

theorem inputs : ComputableLength Hash.inputBits :=
  NatFn.effective (NatFn.inputBits (NatFn.length (Fast.get 0)))

theorem outputs : ComputableLength Hash.outputBits :=
  NatFn.effective (NatFn.outputBits (NatFn.length (Fast.get 0)))

/-- Specialize the stack compiler's total input clock to the security
parameter using the actual input width of a finite-word function. -/
private theorem specialize {a b : ℕ → ℕ} (f : ∀ n, Word (a n) → Word (b n))
    (ha : PolyLength a) (hf : Fast (fun r => List.ofFn (f (r[0]?.getD []).length
      (fun i => (r[1]?.getD [])[i.val]?.getD false)))) :
    ∃ p d, ∀ n x, output p n (List.ofFn x) (fun _ => false) (clock d n) =
      some (List.ofFn (f n x)) := by
  obtain ⟨p,e,hp⟩ := hf.program
  obtain ⟨d,hd⟩ := poly_pow e (poly_add (poly_add poly_id ha) (poly_const 2))
  refine ⟨p,d,fun n x => ?_⟩
  have run := hp n (List.ofFn x) (fun _ => false)
  have eq : (fun i : Fin (a n) => (List.ofFn x)[i.val]?.getD false) = x := by
    funext i; simp
  refine stable (t := clock e (n+a n)) ?_ (hd n)
  let read := fun (m : ℕ) (w : Bits) => List.ofFn (f m (fun i => w[i.val]?.getD false))
  change output p n (List.ofFn x) _ (clock e (n+(List.ofFn x).length)) =
    some (read (unary n).length (List.ofFn x)) at run
  rw [List.length_ofFn,unary,List.length_replicate] at run
  unfold read at run
  rwa [eq] at run

theorem program : ∃ p d, ∀ n x, output p n (List.ofFn x) (fun _ => false) (clock d n) =
    some (List.ofFn (ProductLift.eval n x)) :=
  specialize ProductLift.eval ProductLift.poly_input Fast.productMap

#print axioms inputs
#print axioms outputs
#print axioms program
end Adjacent.ProductMachine
