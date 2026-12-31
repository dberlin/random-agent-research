module

public import HardControl

@[expose] public section
namespace Multi.Hard
open Multi.TM

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {n : X → ℕ}

/-- All terms available before a loop remain available inside its body. -/
def Lift (m : X → ℕ) (Γ : X → Store) {Y : Type} (d : Y → ℕ) (Δ : Y → Store)
    (r : Y → X) : Prop := ∀ {f : X → List Bool}, C m Γ f → C d Δ (fun y => f (r y))

theorem Lift.word {Y : Type} {d : Y → ℕ} {Δ : Y → Store} {r : Y → X}
    (h : Lift m Γ d Δ r) {f : X → ℕ} (a : U m Γ f) : U d Δ (fun y => f (r y)) := h a.bits

theorem C_range
    (hn : U m Γ n) (v : X → ℕ → List Bool) (k : X → ℕ) (hk : Bound m k)
    (len : ∀ x i, i ≤ n x → (v x i).length ≤ k x)
    (init : C m Γ (fun x => v x (n x)))
    (step : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ y, i y < n (r y)) → Lift m Γ d Δ r → U d Δ i →
      C d Δ (fun y => v (r y) (i y + 1)) → C d Δ (fun y => v (r y) (i y))) :
    C m Γ (fun x => v x 0) := by
  let s := fun x => unary (n x)
  let acc := fun x j => v x (n x - j)
  let r := fun y : StepsOf s => y.1
  let i := fun y : StepsOf s => n y.1 - (y.2.val+1)
  have hlt (y : StepsOf s) : y.2.val < n y.1 := by simpa [s] using y.2.isLt
  have lift : Lift m Γ (fun y : StepsOf s => m y.1) (frame Γ s acc) r := fun h => h.up s acc
  have src := C.acc (Γ := Γ) s acc ((hk.pull r).mono fun y => len y.1 _ (Nat.sub_le ..))
  have idx : U (fun y : StepsOf s => m y.1) (frame Γ s acc) i :=
    (hn.up s acc).op ((hn.bits.idx acc).op (U.const 1) .add) .sub
  have body := step r i (by intro y; have := hlt y; unfold r i; omega) lift idx
    (src.congr fun y => congrArg (v y.1) (show n y.1 - y.2.val = i y + 1 by
      have := hlt y; unfold i; omega))
  exact (hn.bits.fold acc init body).congr fun x => by simp [acc]

/-- Tabulation is a reverse fold; every stored natural is physically packed
    in unary with a delimiter. `C.unpack` is the corresponding paid read. -/
theorem tabulate (hn : U m Γ n) (f : X → ℕ → ℕ) (k : ℕ) (hk : ∀ x i, i < n x → f x i ≤ k)
    (atIndex : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ y, i y < n (r y)) → Lift m Γ d Δ r → U d Δ i → U d Δ (fun y => f (r y) (i y))) :
    C m Γ (fun x => pack ((List.range (n x)).map (f x))) := by
  let v := fun x i => pack (((List.range (n x)).drop i).map (f x))
  have length (x : X) (i : ℕ) (_hi : i ≤ n x) : (v x i).length ≤ n x * (k+1) := by
    refine (pack_bound _ k ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      have mem := List.mem_append_right ((List.range (n x)).take i) hj
      rw [List.take_append_drop] at mem
      exact hk x j (List.mem_range.mp mem)
    · simp
  have init : C m Γ (fun x => v x (n x)) := C.nil.congr fun x => by
    unfold v
    rw [List.drop_eq_nil_of_le (by simp : (List.range (n x)).length ≤ n x)]
    rfl
  refine (C_range hn v _ (hn.bound.mul (.const (k+1))) length init ?_).congr fun x => by simp [v]
  intro Y d Δ r i hi lift idx rest
  refine (C.pack_cons (l := fun y => ((List.range (n (r y))).drop (i y+1)).map (f (r y)))
    rest (atIndex r i hi lift idx)).congr ?_
  intro y
  unfold v
  rw [List.drop_eq_getElem_cons (show i y < (List.range (n (r y))).length by simpa using hi y),
    List.getElem_range,List.map_cons]

end Multi.Hard
