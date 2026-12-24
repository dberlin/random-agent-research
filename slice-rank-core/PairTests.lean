module

public import StripQuotient
public import AxisSystem

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module
variable {I V F : Type} [Field F] {A : Finset I} {t : ℕ}

theorem System.term (G : System A V F t) (j : Fin t) (u : Table I V F)
    (h : On (G.D j) u) : G.g j * u ∈ G.space := by
  refine (G.mem _).mpr ⟨fun i => if i = j then u else 0, fun i => ?_, ?_⟩
  · dsimp only
    split
    · subst i; exact h
    · exact fun _ _ _ => rfl
  · simp [mul_ite]

theorem System.on_space (G : System A V F t) {T : Table I V F} (mem : T ∈ G.space) :
    On A T := by
  obtain ⟨u,dep,rfl⟩ := (G.mem _).mp mem
  intro x y h
  simp only [Finset.sum_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
    (G.depends i x y fun a ha => h a (Finset.sdiff_subset ha))
    (dep i x y fun a ha => h a (G.sub i ha))

namespace PairTests

/-- Read the two active coordinates, leaving every other coordinate irrelevant. -/
def readGrid (e : V → V → I → V) : Table I V F →ₗ[F] (V → V → F) where
  toFun T x y := T (e x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cylinder (W : Submodule F (Table I V F)) (p q : I) : Submodule F (V → F) where
  carrier := {u | ∀ v : V → F, (fun z => u (z p) * v (z q)) ∈ W}
  zero_mem' := by intro v; simp only [Pi.zero_apply, zero_mul]; exact W.zero_mem
  add_mem' := by
    intro u u' hu hu' v
    simpa only [Pi.add_apply, add_mul, Pi.add_def] using W.add_mem (hu v) (hu' v)
  smul_mem' := by
    intro c u hu v
    simpa only [Pi.smul_apply, smul_mul_assoc, Pi.smul_def] using W.smul_mem c (hu v)

variable {p q : I} (e : V → V → I → V) (hp : ∀ x y, e x y p = x) (hq : ∀ x y, e x y q = y)

omit [Field F] in
include hp hq in
private theorem restore (T : Table I V F) (h : On {p,q} T) :
    (fun z : I → V => T (e (z p) (z q))) = T := by
  funext z
  apply h
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hp _ _
  · rw [Finset.mem_singleton.mp hi]; exact hq _ _

include hp in
private theorem side (G : System A V F t) (axes : A = {p,q}) (j : Fin t)
    (free : q ∈ G.D j) (base : V) :
    (fun x => G.g j (e x base)) ∈ cylinder G.space p q := by
  intro v
  have g (z : I → V) : G.g j (e (z p) base) = G.g j z := by
    apply G.depends j
    intro i hi
    obtain ⟨hi, notin⟩ := Finset.mem_sdiff.mp hi
    rw [axes] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hp _ _
    · exact False.elim (notin ((Finset.mem_singleton.mp hi).symm ▸ free))
  simp only [g]
  exact G.term j (fun z => v (z q)) fun _ _ h => congrArg v (h q free)

variable [Fintype V]

/-- A test need only be separable on the two named coordinates. -/
def Test (G : System A V F t) (e : V → V → I → V) (f : Dual F (V → V → F)) : Prop :=
  (∀ H ∈ G.space, f (readGrid e H) = 0) ∧
  ∃ a b : Fin (Nat.sqrt (2*(t+1))) → V → F, ∀ M : V → V → F,
    f M = ∑ i, ∑ x, ∑ y, a i x * b i y * M x y

variable [Nonempty V] [Infinite F]

include hp hq in
/-- Separation for the original system, including free multipliers on either or both axes. -/
theorem separates (G : System A V F t) (axes : A = {p,q}) (T : Table I V F)
    (onT : On A T) (bad : T ∉ G.space) :
    ∃ f, Test G e f ∧ f (readGrid e T) ≠ 0 := by
  subst A
  let W := G.space.comap (show (V → V → F) →ₗ[F] Table I V F from
    { toFun := fun M z => M (z p) (z q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
  have outside : readGrid e T ∉ W := by
    change (fun z : I → V => T (e (z p) (z q))) ∉ G.space
    rwa [restore e hp hq T onT]
  have fixed (j : Fin t) : readGrid e (G.g j) ∈ W := by
    change (fun z : I → V => G.g j (e (z p) (z q))) ∈ G.space
    rw [restore e hp hq _ (fun x y h => G.depends j x y fun i hi => h i (Finset.sdiff_subset hi))]
    simpa using G.term j 1 (fun _ _ _ => rfl)
  have outer (u v : V → F) (h : u ∈ cylinder G.space p q ∨ v ∈ cylinder G.space q p) :
      (fun x y => u x * v y) ∈ W := by
    rcases h with h | h
    · exact h v
    · change (fun z : I → V => u (z p) * v (z q)) ∈ G.space
      simpa only [mul_comm] using h u
  obtain ⟨f,hg,kill,nz,rep⟩ := strip_separator t W (fun j => readGrid e (G.g j))
    (cylinder G.space p q) (cylinder G.space q p) (readGrid e T) outside fixed outer
  refine ⟨f,⟨?_,rep⟩,nz⟩
  intro H mem
  obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  let b := Classical.choice ‹Nonempty V›
  by_cases h : p ∈ G.D j
  · by_cases k : q ∈ G.D j
    · have eq (z : I → V) : G.g j z = G.g j (e b b) := by
        apply G.depends j
        intro i hi
        obtain ⟨hi,no⟩ := Finset.mem_sdiff.mp hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> contradiction
      have zero : G.g j (e b b) = 0 := by
        by_contra ne
        apply bad
        have sub : ({p,q} : Finset I) ⊆ G.D j := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact h
          · exact k
        have term := G.term j (fun z => T z / G.g j (e b b))
          (fun x y a => congrArg (· / G.g j (e b b)) (onT x y fun i hi => a i (sub hi)))
        convert term using 1
        funext z
        rw [Pi.mul_apply, eq z, mul_div_cancel₀ _ ne]
      rw [show G.g j = 0 from funext fun z => (eq z).trans zero, zero_mul, map_zero, map_zero]
    · have gg (x y : V) : G.g j (e x y) = G.g j (e b y) := by
        apply G.depends j
        intro i hi
        obtain ⟨hi,no⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · contradiction
        · rw [Finset.mem_singleton.mp hi, hq, hq]
      have uu (x y : V) : u j (e x y) = u j (e x b) := by
        apply hu j
        intro i hi
        rcases Finset.mem_insert.mp (G.sub j hi) with rfl | hi'
        · rw [hp, hp]
        · rw [Finset.mem_singleton.mp hi'] at hi; contradiction
      have hr := side (fun x y => e y x) (fun x y => hq y x) G
        (Finset.pair_comm _ _) j h b
      convert kill (fun x => u j (e x b)) (fun y => G.g j (e b y)) (Or.inr hr) using 2
      funext x y
      exact (congrArg₂ (· * ·) (gg x y) (uu x y)).trans (mul_comm _ _)
  · by_cases k : q ∈ G.D j
    · have gg (x y : V) : G.g j (e x y) = G.g j (e x b) := by
        apply G.depends j
        intro i hi
        obtain ⟨hi,no⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hp, hp]
        · rw [Finset.mem_singleton.mp hi] at no; contradiction
      have uu (x y : V) : u j (e x y) = u j (e b y) := by
        apply hu j
        intro i hi
        rcases Finset.mem_insert.mp (G.sub j hi) with rfl | hi'
        · contradiction
        · rw [Finset.mem_singleton.mp hi', hq, hq]
      convert kill (fun x => G.g j (e x b)) (fun y => u j (e b y))
        (Or.inl (side e hp G rfl j k b)) using 2
      funext x y
      exact congrArg₂ (· * ·) (gg x y) (uu x y)
    · have eq : u j = u j (e b b) • (1 : Table I V F) := by
        funext z
        rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        apply hu j
        intro i hi
        rcases Finset.mem_insert.mp (G.sub j hi) with rfl | hi'
        · contradiction
        · rw [Finset.mem_singleton.mp hi'] at hi; contradiction
      rw [eq, mul_smul_comm, mul_one, map_smul, map_smul, hg j, smul_zero]

#check separates
#print axioms separates
end PairTests
end SliceCore.Block
