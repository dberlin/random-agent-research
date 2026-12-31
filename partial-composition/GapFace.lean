module

public import SliceComposition
public import UpperComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.GapFace
open Finset
open scoped Classical
variable {J : Type} [DecidableEq J] {d : ℕ} {p : Finset J → ℝ}

def coord (j : J) (s : Finset J) : ℝ := if j ∈ s then 1 else -1

def diff (j : J) (p : Finset J → ℝ) (s : Finset J) := p (insert j s) - p (s.erase j)

private lemma parts (j : J) (hp : Deg coord d p) :
    Deg coord d p ∧ ∀ b, d ≤ b+1 → Deg coord b (diff j p) := by
  refine hp.by_var (fun d p => Deg coord d p ∧ ∀ b, d ≤ b+1 → Deg coord b (diff j p)) ?_ ?_ ?_ ?_
  · intro a
    exact ⟨.const a,fun _ _ => .constant (a-a)⟩
  · rintro a f g ⟨hf,df⟩ ⟨hg,dg⟩
    refine ⟨hf.add hg,fun b h => ?_⟩
    convert (df b h).add (dg b h) using 1
    funext s
    unfold diff
    ring
  · rintro a f ⟨hf,df⟩ i
    refine ⟨hf.mul (.var i),fun b h => ?_⟩
    by_cases hi : i = j
    · subst i
      have plus := hf.subst (y:=coord) (a:=1) (fun s => insert j s) (by
        intro k
        by_cases he : k = j
        · subst k; simp only [coord,mem_insert_self,ite_true]; exact .constant _
        · convert (Deg.var (x:=coord) k) using 1
          funext s
          simp [coord,he])
      have minus := hf.subst (y:=coord) (a:=1) (fun s => s.erase j) (by
        intro k
        by_cases he : k = j
        · subst k; simp only [coord,notMem_erase,ite_false]; exact .constant _
        · convert (Deg.var (x:=coord) k) using 1
          funext s
          simp [coord,he])
      rw [mul_one] at plus minus
      convert (plus.add minus).mono (show a ≤ b by omega) using 1
      funext s
      simp [diff,coord]
    · have eq : diff j (fun s => f s * coord i s) = fun s => diff j f s * coord i s := by
        funext s
        by_cases e : i ∈ s <;> simp [diff,coord,hi,e]
        ring
      rw [eq]
      by_cases ha : a = 0
      · subst a
        obtain ⟨c,hc⟩ := Deg.zero_const hf
        simp only [diff,hc,sub_self,zero_mul]
        exact .constant _
      exact ((df (a-1) (by omega)).mul (.var i)).mono (by omega)
  · rintro a b f ⟨hf,df⟩ le
    exact ⟨hf.mono le,fun c hc => df c (le.trans hc)⟩

/-- Each additional block costs at most a factor three in extrapolating
    from the radius-d Hamming ball. No bound anywhere else is used. -/
theorem extrapolate (s : Finset J) {ε : ℝ} (hp : Deg coord d p)
    (small : ∀ t ⊆ s, t.card ≤ d → |p t| ≤ ε) : |p s| ≤ 3^s.card * ε := by
  induction s using Finset.induction_on generalizing d p ε with
  | empty => simpa using small ∅ (Subset.refl _) (Nat.zero_le _)
  | @insert j s hj ih =>
    have le := ih hp fun t ht => small t (ht.trans (subset_insert ..))
    have bound : |diff j p s| ≤ 3^s.card * (ε+ε) := by
      cases d with
      | zero =>
        obtain ⟨c,hc⟩ := Deg.zero_const hp
        have pos := (abs_nonneg _).trans (small ∅ (empty_subset _) (Nat.zero_le _))
        rw [diff,hc,hc,sub_self,abs_zero]
        positivity
      | succ d =>
        refine ih ((parts j hp).2 d le_rfl) ?_
        intro t ht hcard
        have nj : j ∉ t := fun h => hj (ht h)
        rw [diff,erase_eq_of_notMem nj]
        exact (abs_sub ..).trans (add_le_add
          (small _ (insert_subset_insert j ht) (by rw [card_insert_of_notMem nj]; omega))
          (small t (ht.trans (subset_insert ..)) (by omega)))
    rw [diff,erase_eq_of_notMem hj] at bound
    rw [card_insert_of_notMem hj,pow_succ]
    have step := abs_add_le (p (insert j s)-p s) (p s)
    rw [sub_add_cancel] at step
    linarith only [step,le,bound]

end PartialComposition.Unbounded.GapFace
