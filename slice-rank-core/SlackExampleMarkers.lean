module

public import SlackExampleRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

variable {J F I : Type} [Field F] [Fintype I] {t k q e : ℕ}

def side (p : Prop) := if p then cy else cx

def unitAt (p : Prop) (a : Letter t k) (x : Cell J t k) : F :=
  if p then d (x snd) a else d (x fst) a

theorem side_dep (p : Prop) (a : Letter t k) :
    Dep (X := Grid J t k) (F := F) (side p).fixed (unitAt p a) := by
  intro x y same
  by_cases h : p
  · exact (ite_eq_left h).trans ((congrArg (fun u => d u a) (same snd (by
      simp [side,h,cy,single]))).trans (ite_eq_left h).symm)
  · exact (ite_eq_right h).trans ((congrArg (fun u => d u a) (same fst (by
      simp [side,h,cx,single]))).trans (ite_eq_right h).symm)

theorem side_dot {c : I → Cut Axis} {g : I → Cell J t k → F} (i : I) {p : Prop}
    {a : Letter t k} (hc : c i = side p) (hg : g i = unitAt p a)
    (u v : Letter t k) (z : Tail t k) (left : ¬p → u = a) (right : p → v = a) :
    dot u v z ∈ space c g := by
  unfold dot
  by_cases h : p
  · have eq := right h
    subst v
    have mem := term (c := c) (g := g) i (fun x => d (x fst) u * d (x last) z) (by
      intro x y same
      rw [hc,side,ite_eq_left h] at same
      simp only [same fst (rest_mem _ _ (by decide)),same last (rest_mem _ _ (by decide))])
    rw [hg] at mem
    simpa only [unitAt,ite_eq_left h,mul_assoc,mul_left_comm (d _ a)] using mem
  · have eq := left h
    subst u
    have mem := term (c := c) (g := g) i (fun x => d (x snd) v * d (x last) z) (by
      intro x y same
      rw [hc,side,ite_eq_right h] at same
      simp only [same snd (rest_mem _ _ (by decide)),same last (rest_mem _ _ (by decide))])
    rw [hg] at mem
    simpa only [unitAt,ite_eq_right h,mul_assoc] using mem

private def orient (r : Fin t × Fin t) : Letter t k → Prop
  | .inl (.inr (.inr (.inl a))) => a = r.1
  | .inl (.inr (.inr (.inr a))) => a ≠ r.2
  | .inr (.inl _) => True
  | _ => False

private def zCut (r : Fin t × Fin t) (a : Letter t k) := side (orient r a)
private def zGen (r : Fin t × Fin t) (a : Letter t k) : Cell J t k → F := unitAt (orient r a) a

private theorem z_rows (M : Markers t k) (z : Tail t k) (l : Label t k) (ne : l ≠ .inr (.inl z)) :
    row M l ∈ space (zCut (M.atZ z)) (zGen (J := J) (F := F) (M.atZ z)) := by
  let r := M.atZ z
  let c := zCut (k := k) r
  let g := zGen (J := J) (F := F) (k := k) r
  have put (a u v : Letter t k) (w : Tail t k) :=
    side_dot (c := c) (g := g) a (p := orient r a) (a := a) rfl rfl u v w
  rcases l with (a | i | b) | w | ⟨a,b,w⟩
  · exact put (plain a) _ _ none (fun _ => rfl) (fun _ => rfl)
  · have h := term (c := c) (g := g) (core i) (fun x => batch i (x fst) (x last)) (by
      intro x y same
      have eq : c (core i) = cy := by simp [c,zCut,side,orient,core]
      rw [eq] at same
      simp only [same fst (rest_mem _ _ (by decide)),same last (rest_mem _ _ (by decide))])
    have eg : g (core i) = fun x => d (x snd) (core i) := by
      funext x; simp [g,zGen,unitAt,orient,core]
    rw [eg] at h
    change (fun x => batch i (x fst) (x last) * d (x snd) (core i)) ∈ space c g
    simpa only [mul_comm (d _ _)] using h
  · exact put (aux b) _ _ none (fun _ => rfl) (fun _ => rfl)
  · by_cases h : (M.atZ w).1 = r.1
    · have other : (M.atZ w).2 ≠ r.2 := fun e => ne (by rw [M.atZ.injective (Prod.ext h e)])
      exact put (plain (my (M.atZ w).2)) _ _ w (fun hn => (hn other).elim) (fun _ => rfl)
    · exact put (plain (mx (M.atZ w).1)) _ _ w (fun _ => rfl) (fun he => (h he).elim)
  · exact put (plain (px a)) _ _ (some w) (fun _ => rfl) (fun h => False.elim h)

variable [Fintype J]

/-- Only the individual ground-field tensors and the five specified cuts
are tested, with the ordinary trace requirement on all supplied factors. -/
def Good (M : Markers t k) (F : Type) [Field F] (q e : ℕ) (S : ∀ i, Finset (Grid J t k i)) :=
  ∀ j, min q (rank (allowed false) (Rect.keep S (data F M j))) =
      min q (rank (allowed false) (data F M j)) ∧
    ∀ l < q, l ≤ rank (allowed false) (data F M j) + e → ∀ p : Fin l → Pattern Axis,
      (∀ i, p i ∈ family false) → Extends S (data F M j) p

theorem retain_z (M : Markers t k) (j : J) (hq : 5*t+k < q) (S : ∀ i, Finset (Grid J t k i))
    (keep : Good M F q e S) (z : Tail t k) : z ∈ S last := by
  by_contra miss
  have full := retain_xy F M j hq S (keep j).1
  let r := M.atZ z
  let c := zCut (k := k) r
  let g := zGen (J := J) (F := F) (k := k) r
  have ext : Extends S (data F M j) (patterns c) := by
    apply (keep j).2 _ (by rwa [letter_card]) (by rw [data_rank,letter_card]; omega)
    intro i
    unfold patterns c zCut side
    split
    · exact Or.inr (.inl rfl)
    · exact Or.inl rfl
  let R (o : Index J t k) : Cell J t k → F :=
    if o.1 = j then (if o.2 = .inr (.inl z) then 0 else row M o.2) else 0
  have rep : (fun x => R (x out) x) ∈ space c g := by
    apply assemble
    · intro i; unfold c zCut side; split <;> decide
    · intro o; unfold R; split
      · split
        · exact Submodule.zero_mem _
        · exact z_rows M z _ (by assumption)
      · exact Submodule.zero_mem _
  have all : data F M j ∈ space c g := by
    refine force ext (fun a => side_dep _ a) ?_ rep ?_
    · intro i x a ha
      apply full a _ (x a)
      unfold c zCut side at ha
      split at ha
      · exact Or.inr (mem_singleton.mp ha)
      · exact Or.inl (mem_singleton.mp ha)
    · intro x hx
      have ne : x last ≠ z := fun e => miss (e ▸ hx last)
      unfold data R
      split
      · split
        · rename_i h; rw [h]; simp [row,dot,d,ne]
        · rfl
      · rfl
  let p : Cell J t k := point (j,.inr (.inl z)) (plain (mx r.1)) (plain (my r.2)) z
  have zero (a : Letter t k) : g a p = 0 := by
    change (if orient r a then d (plain (my r.2)) a else d (plain (mx r.1)) a) = (0 : F)
    split
    · exact ite_eq_right (by rintro rfl; simp [orient] at *)
    · exact ite_eq_right (by rintro rfl; simp [orient] at *)
  obtain ⟨u,_,eq⟩ := all
  have one : data F M j p = 1 := by simp [p,data,point,out,row,dot,fst,snd,last,d,r]
  have h := eq p
  simp only [one,eval,zero,zero_mul,sum_const_zero] at h
  exact one_ne_zero h

#check retain_z
#print axioms retain_z
end SliceCore.Block.SlackExample
