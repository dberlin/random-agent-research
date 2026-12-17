import MaskedCell
import Stage

open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n b N : ℕ}

/-- The entries are Boolean signals. An update reads the previous array, so
    skip wires use their actual source, with no extra gates. Registers not
    targeted by a gate retain their value. -/
structure Layer (N : ℕ) where
  gates : Finset (Fin N)
  inputs : Fin N → Finset (Fin N)
  weight : Fin N → Fin N → ℝ
  thresholdAt : Fin N → ℝ

def Layer.wires (A : Layer N) := ∑ g ∈ A.gates, (A.inputs g).card

def Layer.run (A : Layer N) (v : Word N) : Word N := fun g =>
  if g ∈ A.gates then threshold ((∑ i ∈ A.inputs g, A.weight g i * SharedSummaries.sign (v i)) - A.thresholdAt g)
  else v g

/-- Every level can share the signals of any previous level. The initial
    array can contain copies of any of the 2b product bits. -/
structure Circuit (b N : ℕ) where
  input : Fin N → Fin (2*b)
  layers : List (Layer N)
  left : Fin b → Fin N
  right : Fin b → Fin N
  decode : Fin b → Bit → Bit → Option Bit

def Circuit.wires (C : Circuit b N) := (C.layers.map Layer.wires).sum

def Circuit.predict (C : Circuit b N) (x : Input b) : Mask b :=
  let v := C.layers.foldl (fun v A => A.run v) (x ∘ C.input)
  fun i => C.decode i (v (C.left i)) (v (C.right i))

def Circuit.probability (C : Circuit b N) (R : ℝ) := success b (fun x p => Hit R (C.predict x) p)

def Off (S : Finset (Fin n)) (x y : Word n) := ∀ i, i ∉ S → x i = y i

def fill (S : Finset (Fin n)) (x u : Word n) : Word n := fun i => if i ∈ S then u i else x i

theorem fill_off (S : Finset (Fin n)) (x u : Word n) : Off S x (fill S x u) := by
  intro i hi; simp [fill,hi]

theorem off_symm {S : Finset (Fin n)} {x y : Word n} (h : Off S x y) : Off S y x :=
  fun i hi => (h i hi).symm

theorem off_mono {S T : Finset (Fin n)} (h : S ⊆ T) {x y : Word n} (e : Off S x y) : Off T x y :=
  fun i hi => e i fun hm => hi (h hm)

def Coherent (U : Word n → Finset (Fin n)) := ∀ x y, Off (U x) x y → U x = U y

/-- Switching just the unseen coordinates preserves the product law on two
    independent cubes, even for a data-dependent set of unseen positions. -/
theorem average_inside (U : Word n → Finset (Fin n)) (hu : Coherent U) (f : Word n → ℝ) :
    av f = av (fun x => av fun y => f (fill (U x) x y)) := by
  let T := fun a : Word n × Word n => (fill (U a.1) a.1 a.2, fill (U a.1) a.2 a.1)
  have inv : Function.Involutive T := by
    rintro ⟨x,y⟩
    have e := hu _ _ (fill_off (U x) x y)
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ U x <;> simp [T,← e,fill,hi]
  let E : Equiv.Perm (Word n × Word n) := ⟨T,T,inv,inv⟩
  have h := Equiv.sum_comp E (fun a => f a.1)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simp only [av,← sum_div]; field_simp
  rw [mul_comm]; exact h.symm

/-- Static sources, including a potential source for every constant. A
    local dependence assertion only has to hold on the surviving set Y. -/
structure Chart (Y : Word n → Prop) (v : Word n → Word N) where
  S : Finset (Fin n)
  D : Word n → Finset (Fin n)
  source : Fin N → Fin n
  stable : ∀ x y, Off (S \ D x) x y → D x = D y
  unary : ∀ x y, Y x → Y y → Off (S \ D x) x y → ∀ i, x (source i) = y (source i) → v x i = v y i

variable {Y : Word n → Prop} {v : Word n → Word N}

def Chart.targets (p : Chart Y v) (A : Layer N) (g : Fin N) := (A.inputs g).image p.source

theorem Chart.budget (p : Chart Y v) (A : Layer N) :
    ∑ g ∈ A.gates, (p.targets A g).card ≤ A.wires := sum_le_sum fun _ _ => card_image_le

theorem Chart.chart_forms (p : Chart Y v) (A : Layer N) (C : Finset (Fin n)) (hc : C ⊆ p.S)
    (m : ℝ) (hm : 0 < m) :
    ∃ a : Word n → Fin N → Form n,
      (∀ x y, Off (C \ p.D x) x y → a x = a y) ∧
      (∀ x g, Scaled (a x g).w m) ∧
      (∀ x g i, i ∉ p.targets A g ∩ (C \ p.D x) → (a x g).w i = 0) ∧
      (∀ x, Y x → ∀ g ∈ A.gates, (a x g).eval x = A.run (v x) g) := by
  let U := fun x => C \ p.D x
  have co : Coherent U := by
    intro x y e; unfold U; rw [p.stable x y (off_mono (sdiff_subset_sdiff hc le_rfl) e)]
  have build (x : Word n) (g : Fin N) : ∃ a : Form n, Scaled a.w m ∧
      (∀ i, i ∉ p.targets A g ∩ U x → a.w i = 0) ∧
      ∀ y, Y y → Off (U x) x y → g ∈ A.gates → a.eval y = A.run (v y) g := by
    have ext (j : Fin N) : ∃ f : Bit → ℝ, ∀ y, Y y → Off (U x) x y →
        f (y (p.source j)) = A.weight g j * SharedSummaries.sign (v y j) := by
      let H := fun b y => Y y ∧ Off (U x) x y ∧ y (p.source j) = b
      refine ⟨fun b => if h : ∃ y, H b y then A.weight g j * SharedSummaries.sign (v h.choose j) else 0, ?_⟩
      intro y hy e
      have h : ∃ z, H (y (p.source j)) z := ⟨y,hy,e,rfl⟩
      dsimp only
      rw [dite_eq_left h]
      obtain ⟨hz,ez,eq⟩ := h.choose_spec
      have eo : Off (U h.choose) h.choose y := by
        rw [← co x _ ez]; exact fun i hi => (ez i hi).symm.trans (e i hi)
      rw [p.unary _ _ hz hy (off_mono (sdiff_subset_sdiff hc le_rfl) eo) j eq]
    choose f hf using ext
    let d := fun j => if p.source j ∈ U x then (f j 0 - f j 1)/2 else 0
    let c := fun j => if p.source j ∈ U x then (f j 0 + f j 1)/2 else f j (x (p.source j))
    let w := fun i => ∑ j ∈ A.inputs g, if p.source j = i then d j else 0
    let a : Form n := ⟨w,A.thresholdAt g - ∑ j ∈ A.inputs g, c j⟩
    obtain ⟨b,hb,he,hz⟩ := scale_form a m hm
    refine ⟨b,hb,?_,?_⟩
    · intro i hi; apply hz; apply sum_eq_zero; intro j hj
      split
      · rename_i e
        have hn : p.source j ∉ U x := fun h => hi (e ▸ mem_inter.mpr ⟨mem_image_of_mem _ hj,h⟩)
        simp [d,hn]
      rfl
    intro y hy e hg
    have term (j) : A.weight g j * SharedSummaries.sign (v y j) = d j * SharedSummaries.sign (y (p.source j)) + c j := by
      rw [← hf j y hy e]
      by_cases h : p.source j ∈ U x
      · rcases bit_cases (y (p.source j)) with z|z <;> simp [d,c,h,z,SharedSummaries.sign] <;> ring
      simp [d,c,h,e _ h]
    have lin_eq : lin w y = ∑ j ∈ A.inputs g, d j * SharedSummaries.sign (y (p.source j)) := by
      simp only [lin,w,sum_mul]; rw [sum_comm]
      apply sum_congr rfl; intro j _; simp [ite_mul]
    rw [he,Form.eval,Layer.run,ite_eq_left hg]
    simp only [a,lin_eq,term,sum_add_distrib]; congr 1; ring
  choose a hs hz he using build
  let z := fun x => fill (U x) x 0
  have ez (x) : Off (U x) x (z x) := fill_off _ _ _
  refine ⟨fun x => a (z x),?_,fun x => hs _,?_,?_⟩
  · intro x y e
    have eq : z x = z y := by
      unfold z; rw [← co x y e]; funext i; by_cases hi : i ∈ U x
      · simp [fill,hi]
      simp [fill,hi,e i hi]
    exact congrArg a eq
  · intro x g i hi; apply hz; rw [← co x _ (ez x)]; exact hi
  · intro x hx g hg; apply he _ _ x hx _ hg
    rw [← co x _ (ez x)]; exact off_symm (ez x)

#print axioms Chart.chart_forms
#print axioms average_inside
end AlignedCells
