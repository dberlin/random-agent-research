module

public import SlackExampleMarkers

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

variable {J F : Type} [Field F] {t k : ℕ}

abbrev Slot (t k : ℕ) := Plain t ⊕ (Fin k × Fin k) ⊕ Fin t ⊕ Fin k ⊕ Unit

theorem slot_card (t k : ℕ) : Fintype.card (Slot t k) = 5*t+k+k*k+1 := by
  simp only [Slot,Plain,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]; omega

def chooseY (p : Primary t k) : Plain t → Prop
  | .inl a => a = p.1
  | .inr (.inl b) => b ≠ p.2.1
  | _ => False

def cut (p : Primary t k) : Slot t k → Cut Axis
  | .inl a => side (chooseY p a)
  | .inr (.inl _) => cxy
  | .inr (.inr (.inl _)) => cxz
  | .inr (.inr (.inr (.inl _))) => cyz
  | .inr (.inr (.inr (.inr _))) => cxy

/-- Off-diagonal units and each diagonal unit minus the marked point.
This is the auxiliary trace kernel together with the link, in one basis. -/
def link (p : Primary t k) (a b : Fin k) (x : Cell J t k) : F :=
  d (x fst) (aux a) * d (x snd) (aux b) -
    d a b * (d (x fst) (plain (px p.1)) * d (x snd) (plain (py p.2.1)))

def modified (p : Primary t k) (i : Fin t) (x : Cell J t k) : F :=
  if x last = some p.2.2 then 0 else batch i (x fst) (x last)

def gen (p : Primary t k) : Slot t k → Cell J t k → F
  | .inl a => unitAt (chooseY p a) (plain a)
  | .inr (.inl (a,b)) => link p a b
  | .inr (.inr (.inl i)) => modified p i
  | .inr (.inr (.inr (.inl b))) => fun x => d (x snd) (aux b) * d (x last) none
  | .inr (.inr (.inr (.inr _))) => fun x => d (x fst) (aux p.2.2.2) * d (x snd) (core p.2.2.1)

theorem legal (p : Primary t k) (i : Slot t k) :
    (cut p i).pat ∈ family false ∧ out ∉ (cut p i).fixed := by
  rcases i with a | ab | i | b | u
  · simp only [cut,side]; split
    · exact ⟨Or.inr (.inl rfl),by decide⟩
    · exact ⟨Or.inl rfl,by decide⟩
  · exact ⟨Or.inr (.inr (.inl rfl)),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inr (.inl rfl))),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inr (.inr (.inl rfl)))),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inl rfl)),by simp only [cut]; decide⟩

theorem fixed (p : Primary t k) : Fixed (cut p) (gen (J := J) (F := F) p) := by
  rintro (a | ⟨a,b⟩ | i | b | u)
  · exact side_dep _ _
  all_goals
    intro x y same
    simp only [cut] at same
    simp only [gen,modified,link]
    first
    | rw [same fst (by decide),same snd (by decide)]
    | rw [same fst (by decide),same last (by decide)]
    | rw [same snd (by decide),same last (by decide)]

abbrev generated (J F : Type) [Field F] (p : Primary t k) :=
  space (cut p) (gen (J := J) (F := F) p)

private theorem mod_mem (p : Primary t k) (i : Fin t) (a : Letter t k) :
    (fun x => modified p i x * d (x snd) a) ∈ generated J F p := by
  refine term (c := cut p) (g := gen p) (.inr (.inr (.inl i))) (fun x => d (x snd) a) ?_
  intro x y same
  simp only [same snd (rest_mem _ _ (by simp only [cut]; decide))]

private theorem star_mem (p : Primary t k) (a : Letter t k) (b : Fin k) :
    dot a (aux b) none ∈ generated J F p := by
  have h := term (c := cut p) (g := gen (J := J) (F := F) p)
    (.inr (.inr (.inr (.inl b)))) (fun x => d (x fst) a) (by
      intro x y same; simp only [same fst (rest_mem _ _ (by simp only [cut]; decide))])
  unfold dot
  simpa only [gen,mul_comm _ (d _ a),mul_assoc] using h

private theorem core_mem (p : Primary t k) (i : Fin t) : diag (core i) ∈ generated J F p := by
  have h := term (c := cut p) (g := gen (J := J) (F := F) p)
    (.inr (.inr (.inr (.inr ())))) (fun x => d i p.2.2.1 * d (x last) (some p.2.2)) (by
      intro x y same; simp only [same last (rest_mem _ _ (by simp only [cut]; decide))])
  convert (generated J F p).add_mem (mod_mem p i (core i)) h using 1
  funext x
  simp only [gen,Pi.add_apply,diag,core,modified]
  by_cases hx : x last = some p.2.2
  · rw [ite_eq_left hx,hx]
    rcases p with ⟨_,_,j,_⟩
    by_cases ij : i = j
    · subst j; simp [batch,d]; split_ifs <;> rfl
    · simp [batch,d,ij]
  · rw [ite_eq_right hx,show d (x last) (some p.2.2) = (0 : F) from ite_eq_right hx]
    simp

private theorem link_mem (p : Primary t k) (i : Fin t) (a b : Fin k) :
    (fun x => link p b a x * (if x last = some p.2.2 then 0 else d (x last) (some (i,b)))) ∈
      generated J F p := by
  refine term (c := cut p) (g := gen p) (.inr (.inl (b,a)))
    (fun x => if x last = some p.2.2 then 0 else d (x last) (some (i,b))) ?_
  intro x y same
  simp only [same last (rest_mem _ _ (by simp only [cut]; decide))]

/-- Multiplying one batch by the chosen auxiliary column, then cancelling
its star and link terms, recovers every surviving position of the hole. -/
private theorem recover (p : Primary t k) (i : Fin t) (a : Fin k) (ne : (i,a) ≠ p.2.2) :
    dot (plain (px p.1)) (plain (py p.2.1)) (some (i,a)) ∈ generated J F p := by
  have h := (generated J F p).sub_mem ((generated J F p).sub_mem
    (mod_mem p i (aux a)) (star_mem p (core i) a))
    (Submodule.sum_mem (generated J F p) (t := univ) (fun b _ => link_mem p i a b))
  convert h using 1
  funext x
  simp only [dot,modified,Pi.sub_apply]
  rw [Finset.sum_apply]
  generalize x last = z
  rcases z with _ | ⟨j,b⟩
  · simp [batch,d]
  by_cases miss : (j,b) = p.2.2
  · have hn : (j,b) ≠ (i,a) := fun e => ne (e.symm.trans miss)
    simp only [Option.some.injEq,ite_eq_left miss,mul_zero,sum_const_zero,zero_mul,sub_zero]
    rw [show d (some (j,b)) (some (i,a)) = (0 : F) from
      ite_eq_right (fun h => hn (Option.some.inj h))]
    simp [d]
  · simp only [Option.some.injEq,ite_eq_right miss,batch]
    by_cases ji : j = i
    · subst j
      have atB (l : Fin k) : d (some (i,b)) (some (i,l)) = (if b = l then (1 : F) else 0) := by
        simp [d]
      simp only [atB,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,link]
      by_cases ba : b = a <;> simp [d,ba] <;> split_ifs <;> simp
    · simp [d,ji,Ne.symm ji]

theorem other_rows (M : Markers t k) (p : Primary t k) (l : Label t k) (ne : l ≠ .inr (.inr p)) :
    row M l ∈ generated J F p := by
  have put (a : Plain t) (u v : Letter t k) (w : Tail t k) :=
    side_dot (c := cut p) (g := gen (J := J) (F := F) p) (.inl a)
      (p := chooseY p a) (a := plain a) rfl rfl u v w
  rcases l with (a | i | b) | w | ⟨a,b,i,u⟩
  · exact put a _ _ none (fun _ => rfl) (fun _ => rfl)
  · exact core_mem p i
  · exact star_mem p _ b
  · exact put (mx (M.atZ w).1) _ _ w (fun _ => rfl) (fun h => False.elim h)
  · by_cases ha : a = p.1
    · by_cases hb : b = p.2.1
      · subst a b
        exact recover p i u (fun h => ne (by rw [h]))
      · exact put (py b) _ _ _ (fun h => (h hb).elim) (fun _ => rfl)
    · exact put (px a) _ _ _ (fun _ => rfl) (fun h => (ha h).elim)

#check other_rows
#print axioms other_rows
end SliceCore.Block.SlackExample
