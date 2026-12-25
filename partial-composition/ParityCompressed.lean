module
public import ParityAbsorb
public import ParityAttain
public import ParityCompatible

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ} {P Q : Price N}

/-- One common slope and one correction for every nonzero odd weight. -/
def compressed (N t : ℕ) (l : List ℕ) (P : Price N) : Price N :=
  fun g d => d = bill N t l P (active N g).card

theorem sharp_step (large : 16 ≤ depth N) (room : inputs N (t::l) < 2^labels N)
    (cl : Closed N P) (total : ∀ f, ∃ d, P f d) (v : Valid N) (g : Mask (labels N)) :
    let c := bill N t l P (active N g).card
    step v t l P g c ∧ ∀ d, step v t l P g d → c ≤ d := by
  constructor
  · obtain ⟨F,b,charge⟩ := attain large room total g
    let S := active N g
    let f (i : Group N) := if i ∈ S then (F i).1 else unit (labels N)
    let w (i : Group N) := if i ∈ S then (F i).2 else 0
    have ok : compatible N t l g f := by
      refine ⟨fun i => ?_,fun i => ?_,fun s => ?_⟩
      · by_cases hi : i ∈ S
        · rw [show f i = (F i).1 from ite_eq_left hi]; exact (b.1 i hi).2.1
        · rw [show f i = unit _ from ite_eq_right hi]; exact fun _ => rfl
      · by_cases hi : i ∈ S
        · rw [show f i = (F i).1 from ite_eq_left hi]
          exact (b.1 i hi).2.2.trans (mem_filter.mp hi).2.symm
        · rw [show f i = unit _ from ite_eq_right hi]
          exact (g.sign _ fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)).symm
      · have eq := prod_ite_mem univ S (fun i => slot (N:=N) t l (F i).1 s)
        rw [univ_inter] at eq
        refine Eq.trans ?_ (eq.trans (b.2 s))
        exact prod_congr rfl fun i _ => by unfold f; split <;> rfl
    obtain ⟨s,ss,ans⟩ := (compatible_iff v g f).mp ok
    refine ⟨f,w,s,?_,?_,ss,ans⟩
    · intro i
      unfold f w
      split
      · rename_i hi; exact (b.1 i hi).1
      · exact cl.free
    · unfold w
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]; exact charge
  · rintro _ ⟨f,c,s,h,rfl,ss,ans⟩
    exact absorb cl g f c h ((compatible_iff v g f).mpr ⟨s,ss,ans⟩)

private def cheaper (N : ℕ) (P Q : Price N) := ∀ f d, Q f d → ∃ c ≤ d, P f c

private theorem mono (v : Valid N) (l : List ℕ) (d : ℕ) (h : cheaper N P Q) :
    solve v l Q d → solve v l P d := by
  induction l generalizing P Q with
  | nil =>
    rintro ⟨f,e,pay,le,neg⟩
    obtain ⟨c,b,ok⟩ := h _ _ pay
    exact ⟨f,c,ok,b.trans le,neg⟩
  | cons t l ih =>
    rw [solve,solve]
    apply ih
    rintro g _ ⟨f,c,s,pay,rfl,ss,ans⟩
    choose w bound good using fun j => h _ _ (pay j)
    exact ⟨_,sum_le_sum (fun j _ => bound j),f,w,s,good,rfl,ss,ans⟩

def evaluate (N : ℕ) : List ℕ → Price N → ℕ → Prop
  | [], P, d => ∃ (g : Mask (labels N)) (c : ℕ), P g c ∧ c ≤ d ∧ g.val 1 = -1
  | t :: l, P, d => evaluate N l (compressed N t l P) d

theorem evaluate_iff (large : 16 ≤ depth N) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) (cl : Closed N P)
    (total : ∀ f, ∃ d, P f d) (v : Valid N) (d : ℕ) : evaluate N l P d ↔ solve v l P d := by
  induction l generalizing P with
  | nil => rw [evaluate,solve]
  | cons t l ih =>
    have sharp := sharp_step large (label_room large fit chain) cl total v
    have sc := cl.step_closed v t l
    have next : Closed N (compressed N t l P) := by
      constructor
      · exact ((sharp _).2 _ sc.free).antisymm (Nat.zero_le _) |>.symm
      · rintro f g _ _ rfl rfl
        obtain ⟨e,b,pay⟩ := sc.merge _ _ _ _ (sharp f).1 (sharp g).1
        exact ⟨_,((sharp _).2 _ pay).trans b,rfl⟩
    rw [evaluate,solve,ih fit.tail.1 chain.tail next (fun _ => ⟨_,rfl⟩)]
    constructor
    · apply mono
      rintro g _ rfl
      exact ⟨_,le_rfl,(sharp g).1⟩
    · apply mono
      exact fun g _ h => ⟨_,(sharp g).2 _ h,rfl⟩

theorem compressed_price (large : 16 ≤ depth N) (d : ℕ) :
    evaluate N (plan N) (leaf N) d ↔ Recovers large d := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  exact (evaluate_iff large total.le chain (leaf_closed N) (fun _ => ⟨1,Or.inl rfl⟩)
    (valid large) d).trans (exact_price large d)

#check sharp_step
#print axioms sharp_step
#check compressed_price
#print axioms compressed_price
end
end PartialComposition.Secret.Linear.ParityPrice
