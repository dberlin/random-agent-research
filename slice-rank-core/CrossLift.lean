module
public import CrossFibre
public import CrossOpen

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Finset Module Block Block.TensorBasis Locate MvPolynomial
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p q : ℕ}
  {S U : Submodule K (Grid m n p → K)}

def prefixLevel (k : Fin p) : Fin (k.val+1) ↪ Fin p where
  toFun r := ⟨r.val,lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) k.isLt⟩
  inj' _ _ h := Fin.ext (congrArg (Fin.val (n := p)) h)

/-- The high index is varied only after removing the singleton slabs. The
polynomial open set is on actual column directions, over the same field. -/
theorem lifts [Infinite K] (H : Presentation S U q) (sub : S ≤ U) (best : Best U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    {e : Grid A.size B.size C.size ≃ I} (order : Priority e) (k : Fin C.size)
    (f : Low A.size k.val × Low B.size k.val → K)
    (supp : ∀ x, f x ≠ 0 → level k x ∈ Leads e (U.map (tripleMap A.out B.out C.out)))
    (nz : ∃ x, f x ≠ 0) :
    ∃ q : MvPolynomial (Σ _ : Unit, Fin (k.val+1)) K, q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      ∃ (w : Low A.size k.val × Low B.size k.val → K), (∑ x, f x * w x) ≠ 0 ∧
        ∃ T ∈ U.map (tripleMap A.out B.out C.out), ∀ r x,
          v ⟨(),r⟩ * w x = T (x.1.val,x.2.val,prefixLevel k r) := by
  let V := U.map (tripleMap A.out B.out C.out)
  let E := Module.finBasis K V
  let T := fun d => (E d).val
  have span : Submodule.span K (Set.range T) = V := by
    change Submodule.span K (Set.range (V.subtype ∘ ⇑E)) = V
    rw [Set.range_comp,← Submodule.map_span,E.span_eq,Submodule.map_top,V.range_subtype]
  let c : Rect (fun _ : Unit => k.val+1) := fun _ => Fin.last k.val
  have raw : RawMax U := fun s M => best _ (fun i : ↥s => i.val) .id .id M
  have off := maxOff_quotient H sub raw A B C (fun i : Low A.size k.val => i.val)
    (fun j : Low B.size k.val => j.val) (prefixLevel k) c T span
  obtain ⟨W,hW,hit,zero⟩ := corner order f supp nz
  let a := E.repr ⟨W,hW⟩
  have expand (b : Fin (finrank K V) → K) (t) :
      ∑ d, T d t * b d = (∑ d, b d • E d : V).val t := by
    change _ = V.subtype (∑ d, b d • E d) t
    simp [T,mul_comm]
  have atW (t) : ∑ d, T d t * a d = W t := by
    rw [expand]; simp [a]
  obtain ⟨Q,hQ,op⟩ := open_lifts c _ f off a (by simp_rw [atW]; exact hit) (by
    intro r hr x
    rw [atW]
    apply zero
    change (r ()).val < k.val
    by_contra! ge
    apply hr
    funext u
    cases u
    apply Fin.ext
    exact le_antisymm (Nat.le_of_lt_succ (r ()).isLt) ge)
  refine ⟨Q,hQ,fun v hv => ?_⟩
  obtain ⟨w,b,ne,eq⟩ := op v hv
  refine ⟨w,ne,(∑ d, b d • E d : V).val,Subtype.property _,fun r x => ?_⟩
  rw [← expand]
  simpa using eq (fun _ => r) x

#check lifts
#print axioms lifts
end SliceCore.Corner.Cross
