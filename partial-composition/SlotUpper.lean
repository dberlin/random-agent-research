module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] [Fintype G] [Fintype A]

/-- Count the words present in a row by multiplying its group weights. -/
def words (y : Row G A) : ℝ :=
  ∏ i : G, ∑ a : A, if y (i,a) then (1 : ℝ) else 0

theorem words_dead {y : Row G A} (h : dead y) : words y = 0 := by
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [hi])

omit [Fintype S] in
theorem words_degree (s : S) :
    Deg (ordinary (S × G × A)).coord (Fintype.card G) (fun x => words (atSlot x s)) := by
  unfold words atSlot
  apply Deg.prod
  intro i _
  apply Deg.sum
  intro a _
  convert (Deg.constant (d:=1) (1/2)).add
    ((Deg.var (x:=(ordinary (S × G × A)).coord) (s,i,a)).smul (1/2)) using 1
  funext x
  change _ = _ + _ * sgn (x (s,i,a))
  cases x (s,i,a) <;> norm_num [sgn]

theorem exact_gate : ∃ p : Cube (S × G × A) → ℝ,
    Deg (ordinary _).coord (Fintype.card G) p ∧ ∀ x b, gate S G A x = some b → p x = sgn b := by
  refine ⟨fun x => 2 * (∑ s : S, words (atSlot x s)) - 1, ?_, ?_⟩
  · apply Deg.sub _ (Deg.constant _)
    apply Deg.smul
    apply Deg.sum
    exact fun s _ => words_degree s
  · intro x b h
    cases b with
    | false =>
      have e := gate_false.mp h
      simp [fun s => words_dead (e s),sgn]
    | true =>
      obtain ⟨s,a,hs,hd⟩ := gate_true.mp h
      dsimp only
      rw [sum_eq_single_of_mem s (mem_univ s) (fun j _ hj => words_dead (hd j hj)),hs]
      have one : words (single a) = 1 := by simp [words,single]
      rw [one]; norm_num [sgn]

/-- Substitute the exact gate polynomial on each block of the flat cube. -/
theorem exact_gate_composition {I : Type} [Fintype I] {d : ℕ} {f : Promise (Cube I)} {p : Cube I → ℝ}
    (hp : Deg (ordinary _).coord d p) (ep : ∀ x b, f x = some b → p x = sgn b) :
    ∃ P : Cube (I × S × G × A) → ℝ, Deg (ordinary _).coord (d * Fintype.card G) P ∧
      ∀ x b, composition f (fun _ : I => gate S G A) (fun i j => x (i,j)) = some b →
        P x = sgn b := by
  obtain ⟨q,hq,eq⟩ := exact_gate (S:=S) (G:=G) (A:=A)
  let block := fun (x : Cube (I × S × G × A)) i j => x (i,j)
  let legal := fun x => ∃ z, complete (fun _ : I => gate S G A) (block x) z
  let u := fun x => if h : legal x then h.choose else fun _ => false
  let r := fun i x => q (block x i)
  have hr (i : I) : Deg (ordinary (I × S × G × A)).coord (Fintype.card G) (r i) := by
    have a := hq.subst (y:=(ordinary (I × S × G × A)).coord) (a:=1) (fun x => block x i)
      (fun j => Deg.var (x:=(ordinary (I × S × G × A)).coord) (i,j))
    rwa [mul_one] at a
  obtain ⟨P,hP,eP⟩ := hp.lift legal u r hr (by
    intro i x h
    simp only [r,u,dite_eq_left h]
    exact eq _ _ (h.choose_spec i))
  refine ⟨P,hP,?_⟩
  intro x b h
  unfold composition at h
  split at h
  · rename_i c
    rw [eP x c]
    apply ep
    simp only [u,dite_eq_left (show legal x from c)]
    exact h
  · contradiction

#check exact_gate
#print axioms exact_gate
#check exact_gate_composition
#print axioms exact_gate_composition
end
end PartialComposition.Secret.Linear.Slot
