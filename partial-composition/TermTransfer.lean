module

public import TermEnergy

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
lemma avg_degree {q : Cube J → Cube I → ℝ} {d : ℕ} (h : ∀ s, Deg (ordinary I).coord d (q s)) :
    Deg (ordinary I).coord d (fun x => avg (fun s => q s x)) := by
  let r := fun j x => ∑ s, law (rate j) s * q s x
  have hj (j) : Deg (ordinary I).coord d (r j) :=
    Deg.sum univ (fun s x => law (rate j) s * q s x) (fun s _ => (h s).smul _)
  exact (Deg.sum (range (levels (Fintype.card J))) r (fun j _ => hj j)).div _

/-- Transfer for any family with polynomial zero-one indicators. The
    degree bound counts the worst selected, uniquely colored promise. -/
theorem transfer {T : Cube I → Finset J} {w : ℕ} (hj : 0 < Fintype.card J)
    (terms : ∀ i, Deg (ordinary I).coord w (mask T i)) :
    ∃ p, Deg (ordinary I).coord (w+2*maximum T) p ∧ ∀ x,
      |p x - (if (T x).Nonempty then 1 else 0)| ≤ 1/2 - 1/(288*levels (Fintype.card J)) := by
  choose q hq nn bound vanishes gain using energy terms
  let b := levels (Fintype.card J)
  let γ : ℝ := 1/(72*b)
  let u := fun x => avg (fun s => q s x)
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast levels_pos hj
  have room : γ ≤ 1 := by unfold γ; rw [div_le_one (by positivity)]; linarith
  have eq : (1:ℝ)/(288*levels (Fintype.card J)) = γ/4 := by unfold γ b; ring
  refine ⟨fun x => (1-γ/2+u x)/2,((Deg.constant _).add (avg_degree hq)).div _,fun x => ?_⟩
  rw [eq,abs_le]
  by_cases t : (T x).Nonempty
  · rw [ite_eq_left t]
    have lo : γ ≤ u x := avg_isolation (T x) t _ (fun s => nn s x) (fun s => gain s x)
    have hi : u x ≤ 1 := avg_le (fun s => bound s x) hj
    constructor <;> linarith
  · rw [ite_eq_right t]
    have he : u x = 0 := by simp [u,avg,fun s => vanishes s x (not_nonempty_iff_eq_empty.mp t)]
    constructor <;> linarith

/-- Distinct indices are never merged. In particular, two identical
    conjunctions can both occur in the input, and a conjunction may
    contain opposite literals or no literals at all. -/
def live (F : J → Finset (I × Bool)) (x : Cube I) : Finset J :=
  univ.filter fun j => ∀ t ∈ F j, x t.1 = t.2

lemma literal_degree {w : ℕ} {F : J → Finset (I × Bool)} (hw : ∀ i, (F i).card ≤ w) (i : J) :
    Deg (ordinary I).coord w (mask (live F) i) := by
  let a := fun (t : I × Bool) (x : Cube I) => if x t.1 = t.2 then (1:ℝ) else 0
  have ha (t) : Deg (ordinary I).coord 1 (a t) := by
    convert ((Deg.constant 1).add ((Deg.var (x:=(ordinary I).coord) t.1).smul (sgn t.2))).div 2 using 1
    funext x
    cases h : x t.1 <;> cases e : t.2 <;> norm_num [a,Bits.coord,ordinary,bit,sgn,h,e]
  convert (Deg.prod (F i) a (fun t _ => ha t)).mono (hw i) using 1
  funext x
  simp only [mask,live,mem_filter,mem_univ,true_and]
  split
  · rename_i h
    exact (prod_eq_one fun t ht => ite_eq_left (h t ht)).symm
  · rename_i h
    push Not at h
    obtain ⟨t,ht,ne⟩ := h
    exact (prod_eq_zero ht (show a t x = 0 from ite_eq_right ne)).symm

/-- The transfer proposition with the manuscript's absolute constant,
    in the ordinary (0,1) error convention on the full Boolean cube. -/
theorem dnf_transfer {w : ℕ} (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J)
    (hw : ∀ i, (F i).card ≤ w) :
    ∃ p, Deg (ordinary I).coord (w+2*maximum (live F)) p ∧ ∀ x,
      |p x - (if ∃ j, ∀ t ∈ F j, x t.1 = t.2 then 1 else 0)| ≤
        1/2 - 1/(288*(Nat.clog 2 (2*Fintype.card J):ℝ)) := by
  obtain ⟨p,d,h⟩ := transfer (T:=live F) (w:=w) hj (literal_degree hw)
  refine ⟨p,d,fun x => ?_⟩
  simpa only [live,filter_nonempty_iff,mem_univ,true_and,levels] using h x

end PartialComposition.Isolation
