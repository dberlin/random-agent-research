module

public import PromiseSharpSelector
public import PromiseSharpArity

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ}

abbrev Space (G : ℕ) := Blocks (bundle (G:=G) (q:=100*G))
abbrev basis (G : ℕ) := blocks (bundle (G:=G) (q:=100*G))

def means (x : Space G) (i : Fin G) (j : Index (100*G)) := PromiseGuard.average (x (some i,j))

def checks (x : Space G) (j : Index (100*G)) := ∏ l, bit l (x (none,j))

lemma means_unit (x : Space G) (i j) : |means x i j| ≤ 1 := by
  have : Nonempty (bundle (G:=G) (q:=100*G) (some i,j)) := ⟨⟨0,MajoritySeed.width_pos _⟩⟩
  exact PromiseGuard.average_unit _

lemma checks_unit (x : Space G) (j) : |checks x j| ≤ 1 := by
  simp [checks,abs_prod,bit,abs_sgn]

lemma checks_degree (j : Index (100*G)) :
    Deg (basis G).coord (2^(G-1)) (fun x => checks x j) := by
  have h := Deg.prod (x:=(basis G).coord) (univ : Finset (bundle (G:=G) (q:=100*G) (none,j)))
    (fun l => (basis G).coord ⟨(none,j),l⟩) (fun _ _ => Deg.var _)
  rw [card_univ,Fintype.card_fin] at h
  exact h

lemma mono_degree {U Ω : Type} {u : U → Ω → ℝ} (v : Ω → Fin G → ℝ)
    (each : ∀ i, Deg u 1 (fun x => v x i)) (α : Fin G → ℕ) (S : Finset (Fin G)) :
    Deg u (∑ i ∈ S, α i) (fun x => ∏ i ∈ S, (v x i)^α i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Deg.constant _
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    simpa only [mul_one] using ((each i).pow (α i)).mul ih

variable (E : Concrete G) (P : Filter G)

lemma response_degree (a : Letters G) :
    Deg (basis G).coord (cutoff G) (fun x => response E P (means x) a) := by
  let v := fun x : Space G => score E (means x) a
  have each (i) : Deg (basis G).coord 1 (fun x => v x i) :=
    corr_degree (signs E a i) (fun j x => means x i j)
      (fun j => PromiseGuard.average_degree (some i,j))
  apply Deg.sum P.P.support (fun α x => P.P.coeff α * PromiseGuard.mon α (v x))
  intro α h
  exact ((mono_degree v each α univ).mono (P.high α h)).smul _

def priceCap (G : ℕ) := exponent G * 2^(G-1) + 4*cutoff G

lemma output_degree : Deg (basis G).coord (priceCap G)
    (fun x => output E P (means x) (checks x)) := by
  refine (Deg.sum univ (fun a x => term E P (means x) (checks x) a) ?_).div _
  intro a _
  have gd : Deg (basis G).coord (2^(G-1)) (fun x => guard E (checks x) a) :=
    corr_degree (word (aux E) a) (fun j x => checks x j) checks_degree
  exact ((gd.pow (exponent G)).mul ((response_degree E P a).pow 4)).smul _

lemma aligned_mean (x : Space G) (a : Letters G) (legal : complete gate x (E.frame.code a))
    (i : Fin G) : 1/(2:ℝ)^i.val ≤ score E (means x) a i := by
  have : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  apply margin (c:=fun z j => E.frame.code z (some i,j)) a
  intro j
  let v := (2:ℕ)^i.val
  have vp : 0 < v := by unfold v; positivity
  have lo : (0:ℝ) < MajoritySeed.width v := Nat.cast_pos.mpr (MajoritySeed.width_pos _)
  have le : (MajoritySeed.width v:ℝ) ≤ 2^i.val := by exact_mod_cast MajoritySeed.width_le vp
  apply (one_div_le_one_div_of_le lo le).trans
  exact MajoritySeed.vote_mean (m:=MajoritySeed.half v) (by unfold MajoritySeed.half; omega)
    (x (some i,j)) _ (legal (some i,j))

lemma aligned_checks (x : Space G) (a : Letters G) (legal : complete gate x (E.frame.code a)) :
    checks x = word (aux E) a := by
  funext j
  have e : some (Weighted.parityBit (2^(G-1)) (x (none,j))) = some (E.frame.code a (none,j)) :=
    legal (none,j)
  change _ = sgn (E.frame.code a (none,j))
  exact (Weighted.sgn_parityBit (2^(G-1)) (x (none,j))).symm.trans
    (congrArg sgn (Option.some.inj e))

def seedD := degree (basis G) (composition E.seed gate)

/-- Physical degree on *all* inputs; no expectation or promise-only norm. -/
theorem physical (h : 0 < G) (filter : Filter G) : seedD E ≤ priceCap G := by
  apply minimum (p:=fun x => output E filter (means x) (checks x))
  refine ⟨output_degree E filter,fun x => selector_unit _ _ _ _ h (means_unit x) (checks_unit x),?_⟩
  intro x b hb
  unfold composition at hb
  split at hb
  · rename_i q
    obtain ⟨a,w,l⟩ := legal_outer hb
    have legal : complete gate x (E.frame.code a) := by rw [w]; exact q.choose_spec
    change 1/3 ≤ sgn b * output E filter (means x) (checks x)
    rw [← l,aligned_checks E x a legal]
    exact selector_margin E filter _ h (means_unit x) a (aligned_mean E x a legal)
  contradiction

end PartialComposition.Sharp
