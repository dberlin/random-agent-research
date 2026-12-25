module

public import SlackWidths
public import JointSystem

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack.Patch
open Classical Finset Joint Widths

variable {n t q e H L : ℕ} {V K : Type} [Fintype V] [Field K]
  {idx : Fin n → V → ℕ} {f g : Table (Fin n) V K}
  {G : System (univ : Finset (Fin n)) V K t} {I : Finset (Fin n)}

/-- The orientation maps an actual axis to its zero-based slot. -/
def axes (σ : Equiv.Perm (Fin n)) := firstAxes σ.symm 2

theorem mem_axes {σ : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ axes σ ↔ (σ a).val < 2 := by simp [axes, mem_firstAxes]

private theorem size (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) : #(axes σ) = 2 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : j ≠ i := by simp [i,j]
  rw [axes, firstAxes_succ σ.symm j, firstAxes_succ σ.symm i, firstAxes_zero]
  simp [ne]

/-- Equality only on retained low letters; the witness is evaluated on the full grid. -/
def Represented (G : System (univ : Finset (Fin n)) V K t) (b : V)
    (idx : Fin n → V → ℕ) (L : ℕ) (g : Table (Fin n) V K)
    (I : Finset (Fin n)) (z : Col I V) : Prop :=
  ∃ d : Fin t × Row I V → K, ∀ x : Row I V, (∀ a : ↥I, idx a (x a) ≤ L) →
    g (combine I x z) = ∑ l, locals G I b x l * d l

theorem represented_zero (b : V) (z : Col I V)
    (h : ∀ x : Row I V, (∀ a : ↥I, idx a (x a) ≤ L) → g (combine I x z) = 0) :
    Represented G b idx L g I z := by
  exact ⟨0, fun x hx => by simp [h x hx]⟩

/-- Isolate one high tuple by a delta multiplier on the free axes. -/
theorem fibre (kill : KillsProper G f) (outside : ∃ a, a ∉ I) (b : V)
    (z : High idx I H) (rep : Represented G b idx L g I z.val)
    (supp : ∀ x : Row I V, f (combine I x z.val) ≠ 0 → ∀ a : ↥I, idx a (x a) ≤ L) :
    (∑ x : Row I V, f (combine I x z.val) * g (combine I x z.val)) = 0 := by
  obtain ⟨d,hd⟩ := rep
  have col (l : Fin t × Row I V) :
      (∑ x : Row I V, f (combine I x z.val) * locals G I b x l) = 0 := by
    have h := kill.column_zero (idx:=idx) (H:=H) outside b l.1 l.2
      (fun w => if w = z then 1 else 0)
    rw [sum_eq_single z] at h
    · simpa only [ite_true, mul_one, locals, upperMatrix, Matrix.of_apply, combine] using h
    · intro w _ hw; simp [hw]
    · simp
  calc
    _ = ∑ x : Row I V, ∑ l, f (combine I x z.val) * locals G I b x l * d l := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : f (combine I x z.val) = 0
      · simp [hx]
      rw [hd x (supp x hx), mul_sum]
      simp only [mul_assoc]
    _ = 0 := by rw [sum_comm]; simp only [← sum_mul, col, zero_mul, sum_const_zero]

def Box (idx : Fin n → V → ℕ) (L : ℕ) (w : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (y : Fin n → V) : Prop :=
  ∀ a, idx a (y a) ≤ if (σ a).val < 2 then L else w (σ a).val

def small (idx : Fin n → V → ℕ) (H : ℕ) (y : Fin n → V) :=
  univ.filter fun a => idx a (y a) ≤ H

omit [Fintype V] in
private theorem low_axes (hn : 3 ≤ n) (le : L ≤ H) {w : ℕ → ℕ}
    {y : Fin n → V} {σ : Equiv.Perm (Fin n)} (box : Box idx L w σ y)
    (sub : small idx H y ⊆ I) (card : #I = 2) : axes σ = I := by
  apply eq_of_subset_of_card_le _ (by rw [card,size hn])
  intro a ha
  exact sub (mem_filter.mpr ⟨mem_univ _, (by simpa [mem_axes.mp ha] using box a : idx a (y a) ≤ L).trans le⟩)

/-- Group by the actual small axes, then by the entire complementary tuple.
A contributing point chooses a box once for the fibre, not once for each row. -/
theorem patch_general (hn : 3 ≤ n) (le : L ≤ H) (w : ℕ → ℕ) (b : V)
    (kill : KillsProper G f)
    (support : ∀ y, f y ≠ 0 → ∃ σ, Box idx L w σ y)
    (edge : ∀ σ y, Box idx L w σ y → (∃ a ∉ axes σ, idx a (y a) ≤ H) → g y = 0)
    (interior : ∀ σ (z : High idx (axes σ) H),
      (∀ a : {a // a ∉ axes σ}, idx a (z.val a) ≤ w (σ a).val) →
      Represented G b idx L g (axes σ) z.val) :
    (∑ y, f y * g y) = 0 := by
  let part (A : Finset (Fin n)) (y : Fin n → V) := if small idx H y = A then f y * g y else 0
  suffices h : ∀ A, (∑ y, part A y) = 0 by
    calc
      _ = ∑ y, ∑ A, part A y := by simp [part]
      _ = 0 := by rw [sum_comm]; simp [h]
  intro A
  let E := Equiv.piEquivPiSubtypeProd (fun a => a ∈ A) (fun _ => V)
  rw [← E.symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun z _ => ?_
  change (∑ x : Row A V, part A (combine A x z)) = 0
  by_cases hit : ∃ x : Row A V, part A (combine A x z) ≠ 0
  · obtain ⟨x,hx⟩ := hit
    let y := combine A x z
    have eq : small idx H y = A := by by_contra h; exact hx (ite_eq_right h)
    have nz : f y * g y ≠ 0 := by rwa [show part A y = f y * g y from ite_eq_left eq] at hx
    obtain ⟨σ,box⟩ := support y (left_ne_zero_of_mul nz)
    have high (a) (ha : a ∉ axes σ) : H < idx a (y a) :=
      lt_of_not_ge fun h => right_ne_zero_of_mul nz (edge σ y box ⟨a,ha,h⟩)
    have same : axes σ = A := by
      rw [← eq]
      ext a
      simp only [small, mem_filter, mem_univ, true_and]
      constructor
      · intro ha; exact (by simpa [mem_axes.mp ha] using box a : idx a (y a) ≤ L).trans le
      · exact fun h => by_contra fun ha => (high a ha).not_ge h
    clear eq
    subst A
    have coord (a : {a // a ∉ axes σ}) : y a = z a := by simp [y,combine,stitch,a.property]
    let Z : High idx (axes σ) H := ⟨z, fun a => coord a ▸ high a a.property⟩
    have rep := interior σ Z fun a => by
      change idx a (z a) ≤ _
      rw [← coord a]
      simpa [mt mem_axes.mpr a.property] using box a
    have outside : ∃ a, a ∉ axes σ :=
      ⟨σ.symm ⟨2,by omega⟩, by simp [mem_axes]⟩
    have low (r : Row (axes σ) V) (hr : f (combine (axes σ) r z) ≠ 0) :
        ∀ a : ↥(axes σ), idx a (r a) ≤ L := by
      obtain ⟨τ,ht⟩ := support _ hr
      have sub : small idx H (combine (axes σ) r z) ⊆ axes σ := by
        intro a ha
        by_contra h
        have hh := Z.property ⟨a,h⟩
        exact hh.not_ge (by simpa [combine,stitch,h,Z] using (mem_filter.mp ha).2)
      have he := low_axes hn le ht sub (size hn σ)
      intro a
      have ha : a.val ∈ axes τ := he.symm ▸ a.property
      simpa [mem_axes.mp ha,combine,stitch,a.property] using ht a
    refine Eq.trans (sum_congr rfl ?_) (fibre kill outside b Z rep low)
    intro r _
    by_cases hr : f (combine (axes σ) r z) = 0
    · simp [part,hr,Z]
    apply ite_eq_left
    ext a
    simp only [small,mem_filter,mem_univ,true_and]
    by_cases ha : a ∈ axes σ
    · simpa [combine,stitch,ha] using (low r hr ⟨a,ha⟩).trans le
    · simpa [combine,stitch,ha,Z] using (Z.property ⟨a,ha⟩).not_ge
  · exact sum_eq_zero fun x _ => by_contra fun h => hit ⟨x,h⟩

/-- The two paper widths are `2q`; higher slots use the restored widths.
The index map may be the raw numbering or the numbering on surviving letters. -/
theorem patch (hn : 3 ≤ n) (q e : ℕ) (b : V) (kill : KillsProper G f)
    (support : ∀ y, f y ≠ 0 → ∃ σ, Box idx (2*q) (raw q n) σ y)
    (edge : ∀ σ y, Box idx (2*q) (raw q n) σ y →
      (∃ a ∉ axes σ, idx a (y a) ≤ (ell q e + 1)*q) → g y = 0)
    (interior : ∀ σ (z : High idx (axes σ) ((ell q e + 1)*q)),
      (∀ a : {a // a ∉ axes σ}, idx a (z.val a) ≤ raw q n (σ a).val) →
      Represented G b idx (2*q) g (axes σ) z.val) :
    (∑ y, f y * g y) = 0 :=
  patch_general hn (Nat.mul_le_mul_right q (by unfold ell; omega : 2 ≤ ell q e + 1))
    (raw q n) b kill support edge interior

#check patch
#print axioms patch
#check fibre
#print axioms fibre
#check patch_general
#print axioms patch_general
end SliceCore.Block.Rectangular.Slack.Patch
