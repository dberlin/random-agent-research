module

public import SlackExample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackOriginal
open Classical Finset FullPair Joint.TwoList Rectangular
open SlackExample (Plain Letter Batch Tail px py mx my plain aux cx cy co cxy cxz cyz
  family allowed d space term assemble force rest_mem rest_iff side letter_card)
local notation "core" => SlackExample.core

/-- `none` is the star; `some none` is the zero letter.  The two occurrences
of `none` in the output labels distinguish the baseline from the primary zero. -/
abbrev Z (t k : ℕ) := Option (Tail t k)
abbrev Primary (t k : ℕ) := Fin t × Fin t × Tail t k
abbrev Label (t k : ℕ) := Option (Letter t k ⊕ Primary t k)
abbrev Index (J : Type) (t k : ℕ) := J × Label t k
abbrev Grid (J : Type) (t k : ℕ) := axes (Index J t k) (Letter t k) (Letter t k) (Z t k)
abbrev Cell (J : Type) (t k : ℕ) := ∀ i, Grid J t k i
abbrev Markers (t k : ℕ) := Z t k ↪ Fin t × Fin t

instance gridFinite {J : Type} [Fintype J] {t k : ℕ} : ∀ i, Fintype (Grid J t k i)
  | (false,false) => inferInstanceAs (Fintype (Index J t k))
  | (false,true) => inferInstanceAs (Fintype (Letter t k))
  | (true,false) => inferInstanceAs (Fintype (Letter t k))
  | (true,true) => inferInstanceAs (Fintype (Z t k))

variable {J F E : Type} [Field F] [Field E] {t k q e : ℕ}

theorem markers_exist (h : k+2 ≤ t) : Nonempty (Markers t k) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Z,Tail,Batch,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  nlinarith

def mark (j : J) (p : Primary t k) : Index J t k := (j,some (.inr p))

def dot (a b : Letter t k) (z : Z t k) (x : Cell J t k) : F :=
  d (x fst) a * d (x snd) b * d (x last) z

def baseline (M : Markers t k) (x : Cell J t k) : F :=
  d (x fst) (plain (mx (M (x last)).1)) * d (x snd) (plain (my (M (x last)).2))

/-- Batch with an arbitrary assignment of its nonstar positions. -/
def batch (f : Batch t k → Tail t k) (i : Fin t) (x : Cell J t k) : F :=
  d (x fst) (core i) * d (x last) none +
    ∑ b : Fin k, d (x fst) (aux b) * d (x last) (some (f (i,b)))

def extra : Label t k → Cell J t k → F
  | none => 0
  | some (.inl (.inr (.inl i))) => fun x => batch some i x * d (x snd) (core i)
  | some (.inl a) => dot a a none
  | some (.inr (a,b,z)) => dot (plain (px a)) (plain (py b)) (some z)

def row (M : Markers t k) (l : Label t k) : Cell J t k → F := baseline M + extra l

def data (F : Type) [Field F] (M : Markers t k) (j : J) (x : Cell J t k) : F :=
  if (x out : Index J t k).1 = j then row M (x out : Index J t k).2 x else 0

theorem map_data (M : Markers t k) (g : F →+* E) (j : J) (x : Cell J t k) :
    g (data F M j x) = data E M j x := by
  have hd {A : Type} (a b : A) : g (d a b) = d a b := by
    by_cases h : a = b <;> simp [d,h]
  unfold data
  split
  · generalize (x out : Index J t k).2 = l
    rcases l with _ | ((a | i | b) | ⟨a,b,z⟩) <;>
      simp only [row,baseline,Pi.add_apply,extra,Pi.zero_apply,dot,batch,map_add,map_sum,
        map_mul,map_zero,hd]
  · exact map_zero _

private abbrev emb : Fin 3 → Axis := ![out,fst,snd]

private theorem reduced {p : Pattern Axis} {b : Bool} (h : p ∈ family b) :
    ∃ (c : Cut Axis) (r : Cut (Fin 3)), p = c.pat ∧ ∀ i, emb i ∈ c.fixed ↔ i ∈ r.fixed := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨_,rfl⟩
  · exact ⟨cx,single 1 0 (by decide),rfl,by decide⟩
  · exact ⟨cy,single 2 0 (by decide),rfl,by decide⟩
  · exact ⟨cxy,⟨{1,2},⟨1,by decide⟩,0,by decide⟩,rfl,by decide⟩
  · exact ⟨cxz,single 1 0 (by decide),rfl,by decide⟩
  · exact ⟨cyz,single 2 0 (by decide),rfl,by decide⟩
  · exact ⟨co,single 0 1 (by decide),rfl,by decide⟩

private def star (j : J) (b : Bool) (x : Fin 3 → Letter t k) : Cell J t k :=
  point (j,if b then some (.inl (x 0)) else none) (x 1) (x 2) none

private theorem agree (j : J) (b : Bool) {B : Finset Axis} {x y : Fin 3 → Letter t k}
    (h : ∀ i, emb i ∈ B → x i = y i) : ∀ a ∈ B, star j b x a = star j b y a := by
  rintro ⟨_ | _,_ | _⟩ ha
  · exact congrArg (fun u => ((j,if b then some (.inl u) else none) : Index J t k)) (h 0 ha)
  · exact h 1 ha
  · exact h 2 ha
  · rfl

/-- Only the block containing O takes the difference of the two output rows. -/
private def diff (j : J) (B : Finset Axis) (f : Cell J t k → F) (x : Fin 3 → Letter t k) :=
  if out ∈ B then f (star j true x) - f (star j false x) else f (star j true x)

private theorem diff_mul (j : J) (c : Cut Axis) (f g : Cell J t k → F)
    (hf : Dep c.fixed f) (hg : Dep c.rest g) (x : Fin 3 → Letter t k) :
    f (star j true x) * g (star j true x) - f (star j false x) * g (star j false x) =
      diff j c.fixed f x * diff j c.rest g x := by
  have he {B : Finset Axis} {u : Cell J t k → F} (hu : Dep B u) (h : out ∉ B) :
      u (star j false x) = u (star j true x) := by
    apply hu
    rintro ⟨_ | _,_ | _⟩ ha <;> first | rfl | exact (h ha).elim
  by_cases h : out ∈ c.fixed
  · rw [he hg (fun a => (rest_iff _ _).mp a h)]
    simp [diff,h,rest_iff,sub_mul]
  · rw [he hf h]
    simp [diff,h,rest_iff,mul_sub]

private theorem star_lower {b : Bool} (M : Markers t k) (j : J) (l : ℕ)
    (h : Admits (family b) (data F M j) l) : Fintype.card (Letter t k) ≤ l := by
  obtain ⟨p,hp,f,dep,eq⟩ := h
  choose c r he hr using fun i => reduced (hp i)
  let T := fun x => data F M j (star j true x) - data F M j (star j false x)
  have rep : Rectangular.Realizes (X := fun _ : Fin 3 => Letter t k) T (fun i => (r i).pat) := by
    refine ⟨fun i B => if B = (r i).fixed then diff j (c i).fixed (f i (c i).fixed)
      else diff j (c i).rest (f i (c i).rest),?_,?_⟩
    · intro i B hb x y same
      have localize (D : Finset Axis) (hd : D ∈ (p i).parts) (hs : ∀ a, emb a ∈ D → a ∈ B) :
          diff j D (f i D) x = diff j D (f i D) y := by
        have e (b) := dep i _ hd _ _ (agree j b fun a ha => same a (hs a ha))
        simp only [diff,e]
      simp only [Cut.pat,mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl
      · simp only [ite_true]
        exact localize _ (by rw [he]; simp [Cut.pat]) fun a => (hr i a).mp
      · simp only [ite_eq_right (r i).diff.symm]
        exact localize _ (by rw [he]; simp [Cut.pat]) fun a ha => by
          rw [rest_iff,← hr,← rest_iff]; exact ha
    · intro x
      unfold T
      rw [eq,eq,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hf := dep i (c i).fixed (by rw [he]; simp [Cut.pat])
      have hg := dep i (c i).rest (by rw [he]; simp [Cut.pat])
      rw [he]
      simpa [Cut.pat,Cut.diff,Ne.symm (Cut.diff _)] using diff_mul j (c i) _ _ hf hg x
  have value (x : Fin 3 → Letter t k) : T x = d (x 1) (x 0) * d (x 2) (x 0) := by
    change (if j = j then row M (some (.inl (x 0))) (star j true x) else (0 : F)) -
      (if j = j then row M none (star j false x) else 0) = _
    simp only [ite_true]
    have e : baseline M (star j true x) = (baseline M (star j false x) : F) := rfl
    have z : extra none (star j false x) = (0 : F) := rfl
    simp only [row,Pi.add_apply,z,add_zero,e,add_sub_cancel_left]
    generalize x 0 = a
    have one : d (none : Z t k) none = (1 : F) := by simp [d]
    have off (w : Tail t k) : d (none : Z t k) (some w) = (0 : F) := by simp [d]
    rcases a with a | i | b <;>
      simp only [extra,dot,star,point,batch,fst,snd,last,one,off,mul_one,mul_zero,
        sum_const_zero,add_zero]
  refine Joint.diagonal_partition_lower (X := fun _ : Fin 3 => Letter t k)
    (fun _ => id) ?_ ?_ (fun i => by rw [Cut.two]; decide) rep
  · intro v; simp [value,d]
  · intro x i j ne
    rw [value]
    by_cases h : x 1 = x 0
    · by_cases h' : x 2 = x 0
      · exact (ne (by fin_cases i <;> fin_cases j <;> simp [h,h'])).elim
      · simp [d,h']
    · simp [d,h]

section Rank
variable [Fintype J]

private theorem upper {b : Bool} {T : Cell J t k → F} (a : Axis) (h : a = fst ∨ a = snd)
    (U : Finset (Grid J t k a)) (hit : ∀ x, T x ≠ 0 → x a ∈ U) : rank (allowed b) T ≤ U.card := by
  let S := U.image (Sigma.mk a : Grid J t k a → Σ i, Grid J t k i)
  apply le_trans _ (show S.card ≤ U.card from card_image_le)
  apply Rectangular.rank_le
  apply MonomialCover.admits_supported S
  · intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    have er (a : Axis) (ha : a ≠ out) : (single a out ha).rest =
        @Finset.erase Axis (fun _ _ => Classical.propDecidable _) univ a := by
      ext i; rw [rest_iff]; simp [single]
    rcases h with rfl | rfl
    · refine ⟨cx.pat,Or.inl rfl,?_⟩
      ext B; simp only [Cut.pat,cx,mem_insert,mem_singleton,er]; rfl
    · refine ⟨cy.pat,Or.inr (.inl rfl),?_⟩
      ext B; simp only [Cut.pat,cy,mem_insert,mem_singleton,er]; rfl
  exact fun x hx => ⟨a,mem_image_of_mem _ (hit x hx)⟩

theorem data_rank (F : Type) [Field F] (M : Markers t k) (j : J) (b : Bool) :
    rank (allowed b) (data F M j) = 5*t+k := by
  rw [← letter_card]
  exact le_antisymm ((upper fst (.inl rfl) univ (fun _ _ => mem_univ _)).trans card_univ.le)
    (star_lower M j _ (ranked _ _))

def Good (M : Markers t k) (F : Type) [Field F] (q e : ℕ) (S : ∀ i, Finset (Grid J t k i)) :=
  ∀ j, min q (rank (allowed false) (Rect.keep S (data F M j))) =
      min q (rank (allowed false) (data F M j)) ∧
    ∀ l < q, l ≤ rank (allowed false) (data F M j) + e → ∀ p : Fin l → Pattern Axis,
      (∀ i, p i ∈ family false) → Extends S (data F M j) p

theorem retain_xy (M : Markers t k) (j : J) (hq : 5*t+k < q) (S : ∀ i, Finset (Grid J t k i))
    (keep : Good M F q e S) : ∀ a, a = fst ∨ a = snd → ∀ v, v ∈ S a := by
  intro a h v
  have size : Fintype.card (Grid J t k a) = 5*t+k := by
    rcases h with rfl | rfl <;> exact letter_card t k
  have bound := upper (b := false) (T := Rect.keep S (data F M j)) a h (S a) (by
    intro x hx
    by_contra ne
    exact hx (ite_eq_right fun hs => ne (hs a)))
  have pres := (keep j).1
  rw [data_rank, min_eq_right hq.le] at pres
  have all : S a = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,size]; exact pres.ge.trans ((min_le_right _ _).trans bound))
  rw [all]; exact mem_univ _
end Rank

def unitAt (p : Prop) (a : Letter t k) (x : Cell J t k) : F :=
  if p then d (x snd) a else d (x fst) a

private theorem side_dep (p : Prop) (a : Letter t k) :
    Dep (X := Grid J t k) (F := F) (side p).fixed (unitAt p a) := by
  intro x y same
  by_cases h : p
  · exact (ite_eq_left h).trans ((congrArg (fun u => d u a) (same snd (by
      simp [side,h,cy,single]))).trans (ite_eq_left h).symm)
  · exact (ite_eq_right h).trans ((congrArg (fun u => d u a) (same fst (by
      simp [side,h,cx,single]))).trans (ite_eq_right h).symm)

private theorem side_dot {I : Type} [Fintype I] {c : I → Cut Axis} {g : I → Cell J t k → F}
    (i : I) {p : Prop} {a : Letter t k} (hc : c i = side p) (hg : g i = unitAt p a)
    (u v : Letter t k) (z : Z t k) (left : ¬p → u = a) (right : p → v = a) :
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

private def marker (M : Markers t k) (w : Z t k) : Cell J t k → F :=
  dot (plain (mx (M w).1)) (plain (my (M w).2)) w

private theorem baseline_sum (M : Markers t k) :
    baseline (F := F) (J := J) M = ∑ w, marker M w := by
  funext x
  rw [Finset.sum_apply,sum_eq_single (x last)]
  · simp [marker,dot,baseline,d]
  · intro w _ hw
    simp [marker,dot,d,Ne.symm hw]
  · simp

private def orient (r : Fin t × Fin t) : Letter t k → Prop
  | .inl (.inr (.inr (.inl a))) => a = r.1
  | .inl (.inr (.inr (.inr a))) => a ≠ r.2
  | _ => False

private def zCut (r : Fin t × Fin t) (a : Letter t k) := side (orient r a)
private def zGen (r : Fin t × Fin t) (a : Letter t k) : Cell J t k → F := unitAt (orient r a) a

private theorem extra_mem (r : Fin t × Fin t) (l : Label t k) :
    extra l ∈ space (zCut r) (zGen (J := J) (F := F) r) := by
  let c := zCut (k := k) r
  let g := zGen (J := J) (F := F) (k := k) r
  have put (a u v : Letter t k) (w : Z t k) :=
    side_dot (c := c) (g := g) a (p := orient r a) (a := a) rfl rfl u v w
  rcases l with _ | ((a | i | b) | ⟨a,b,w⟩)
  · exact (space c g).zero_mem
  · exact put (plain a) _ _ none (fun _ => rfl) (fun _ => rfl)
  · have h := (space c g).add_mem (put (core i) (core i) (core i) none (fun _ => rfl) (fun _ => rfl))
      (Submodule.sum_mem (space c g) (t := univ) (fun b : Fin k => fun _ =>
        put (aux b) (aux b) (core i) (some (some (i,b))) (fun _ => rfl) (fun h => False.elim h)))
    convert h using 1
    funext x
    simp only [extra,batch,Pi.add_apply,Finset.sum_apply,dot,add_mul,sum_mul]
    congr 1
    · exact mul_right_comm _ _ _
    · exact sum_congr rfl fun b _ => mul_right_comm _ _ _
  · exact put (aux b) _ _ none (fun _ => rfl) (fun _ => rfl)
  · exact put (plain (px a)) _ _ (some w) (fun _ => rfl) (fun h => False.elim h)

/-- At a missing Z letter delete just its marker from the common baseline.
The bad point is tested on the full baseline output, whether retained or not. -/
theorem retain_z [Fintype J] (M : Markers t k) (j : J) (hq : 5*t+k < q)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) (z : Z t k) : z ∈ S last := by
  by_contra miss
  have full := retain_xy M j hq S keep
  let r := M z
  let c := zCut (k := k) r
  let g := zGen (J := J) (F := F) (k := k) r
  have ext : Extends S (data F M j) (patterns c) := by
    apply (keep j).2 _ (by rwa [letter_card]) (by rw [data_rank,letter_card]; omega)
    intro i
    unfold patterns c zCut side
    split
    · exact Or.inr (.inl rfl)
    · exact Or.inl rfl
  have base : baseline M - marker M z ∈ space c g := by
    rw [baseline_sum,← add_sum_erase _ _ (mem_univ z),add_sub_cancel_left]
    apply Submodule.sum_mem
    intro w hw
    have put (a u v : Letter t k) :=
      side_dot (c := c) (g := g) a (p := orient r a) (a := a) rfl rfl u v w
    by_cases h : (M w).1 = r.1
    · have other : (M w).2 ≠ r.2 := fun e => (mem_erase.mp hw).1 (M.injective (Prod.ext h e))
      exact put (plain (my (M w).2)) _ _ (fun hn => (hn other).elim) (fun _ => rfl)
    · exact put (plain (mx (M w).1)) _ _ (fun _ => rfl) (fun he => (h he).elim)
  let R (o : Index J t k) : Cell J t k → F :=
    if o.1 = j then baseline M - marker M z + extra o.2 else 0
  have rep : (fun x => R (x out) x) ∈ space c g := by
    apply assemble
    · intro i; unfold c zCut side; split <;> decide
    · intro o; unfold R; split
      · exact (space c g).add_mem base (extra_mem r _)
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
      simp [data,R,row,ite_apply,marker,dot,d,ne]
  let p : Cell J t k := point (j,none) (plain (mx r.1)) (plain (my r.2)) z
  have zero (a : Letter t k) : g a p = 0 := by
    change (if orient r a then d (plain (my r.2)) a else d (plain (mx r.1)) a) = (0 : F)
    split
    · exact ite_eq_right (by rintro rfl; simp [orient] at *)
    · exact ite_eq_right (by rintro rfl; simp [orient] at *)
  obtain ⟨u,_,eq⟩ := all
  have one : data F M j p = 1 := by simp [p,data,point,out,row,baseline,extra,fst,snd,d,r]
  have h := eq p
  simp only [one,eval,zero,zero_mul,sum_const_zero] at h
  exact one_ne_zero h

/-- Route the omitted pair to zero; omitting zero itself changes no batch. -/
def route (z : Tail t k) (u : Batch t k) : Tail t k :=
  if some u = z then none else some u

private theorem avoid (z : Tail t k) (u : Batch t k) : z ≠ route z u := by
  unfold route
  split
  · rename_i h; rw [← h]; simp
  · exact Ne.symm (by assumption)

private theorem cover (z w : Tail t k) (h : w ≠ z) : ∃ u, route z u = w := by
  rcases w with _ | u
  · rcases z with _ | u
    · exact (h rfl).elim
    · exact ⟨u,by simp [route]⟩
  · exact ⟨u,ite_eq_right h⟩

def charge (z : Tail t k) : ℕ := if z = none then 0 else 1

abbrev Slot (p : Primary t k) :=
  Plain t ⊕ (Fin k × Fin k) ⊕ Fin t ⊕ Fin k ⊕ Fin (charge p.2.2)

theorem slot_card (p : Primary t k) :
    Fintype.card (Slot p) = 5*t+k+k*k+charge p.2.2 := by
  simp only [Slot,Plain,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; omega

def chooseY (p : Primary t k) : Plain t → Prop
  | .inl a => a = p.1
  | .inr (.inl b) => b ≠ p.2.1
  | _ => False

def cut (p : Primary t k) : Slot p → Cut Axis
  | .inl a => side (chooseY p a)
  | .inr (.inl _) => cxy
  | .inr (.inr (.inl _)) => cxz
  | .inr (.inr (.inr (.inl _))) => cyz
  | .inr (.inr (.inr (.inr _))) => cxy

/-- An equivalent basis for the auxiliary trace kernel plus the link. -/
def link (p : Primary t k) (a b : Fin k) (x : Cell J t k) : F :=
  d (x fst) (aux a) * d (x snd) (aux b) -
    d a b * (d (x fst) (plain (px p.1)) * d (x snd) (plain (py p.2.1)))

def patch : Tail t k → Cell J t k → F
  | none => 0
  | some (i,b) => fun x => d (x fst) (aux b) * d (x snd) (core i)

def gen (p : Primary t k) : Slot p → Cell J t k → F
  | .inl a => unitAt (chooseY p a) (plain a)
  | .inr (.inl (a,b)) => link p a b
  | .inr (.inr (.inl i)) => batch (route p.2.2) i
  | .inr (.inr (.inr (.inl b))) => fun x => d (x snd) (aux b) * d (x last) none
  | .inr (.inr (.inr (.inr _))) => patch p.2.2

private theorem legal (p : Primary t k) (i : Slot p) :
    (cut p i).pat ∈ family false ∧ out ∉ (cut p i).fixed := by
  rcases i with a | ab | i | b | u
  · simp only [cut,side]; split
    · exact ⟨Or.inr (.inl rfl),by decide⟩
    · exact ⟨Or.inl rfl,by decide⟩
  · exact ⟨Or.inr (.inr (.inl rfl)),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inr (.inl rfl))),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inr (.inr (.inl rfl)))),by simp only [cut]; decide⟩
  · exact ⟨Or.inr (.inr (.inl rfl)),by simp only [cut]; decide⟩

private theorem fixed (p : Primary t k) : Fixed (cut p) (gen (J := J) (F := F) p) := by
  rintro (a | ⟨a,b⟩ | i | b | u)
  · exact side_dep _ _
  · intro x y same
    simp only [cut] at same
    simp only [gen,link,same fst (by decide),same snd (by decide)]
  · intro x y same
    simp only [cut] at same
    simp only [gen,batch,same fst (by decide),same last (by decide)]
  · intro x y same
    simp only [cut] at same
    simp only [gen,same snd (by decide),same last (by decide)]
  · intro x y same
    simp only [cut] at same
    simp only [gen]
    rcases p.2.2 with _ | ⟨i,b⟩
    · rfl
    · simp only [patch,same fst (by decide),same snd (by decide)]

abbrev generated (J F : Type) [Field F] (p : Primary t k) :=
  space (cut p) (gen (J := J) (F := F) p)

private theorem mod_mem (p : Primary t k) (i : Fin t) (a : Letter t k) :
    (fun x => batch (route p.2.2) i x * d (x snd) a) ∈ generated J F p := by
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

/-- The repair multiplier is the difference of the original and moved
indicators, and requires a slot only at the changed entry. -/
private theorem repair_mem (p : Primary t k) (i : Fin t) (b : Fin k) :
    (fun x => d (x fst) (aux b) * d (x snd) (core i) *
      (d (x last) (some (some (i,b))) - d (x last) (some (route p.2.2 (i,b))))) ∈
      generated J F p := by
  by_cases h : some (i,b) = p.2.2
  · have pos : 0 < charge p.2.2 := by simp [← h,charge]
    have mem := term (c := cut p) (g := gen (J := J) (F := F) p)
      (.inr (.inr (.inr (.inr ⟨0,pos⟩)))) (fun x =>
        d (x last) (some (some (i,b))) - d (x last) (some (route p.2.2 (i,b)))) (by
      intro x y same; simp only [same last (rest_mem _ _ (by simp only [cut]; decide))])
    have eq : patch (J := J) (F := F) p.2.2 =
        fun x => d (x fst) (aux b) * d (x snd) (core i) := by rw [← h]; rfl
    simpa only [gen,eq] using mem
  · simp only [route,ite_eq_right h,sub_self,mul_zero]
    exact (generated J F p).zero_mem

private theorem core_mem (p : Primary t k) (i : Fin t) :
    (fun x => batch some i x * d (x snd) (core i)) ∈ generated J F p := by
  convert (generated J F p).add_mem (mod_mem p i (core i))
    (Submodule.sum_mem (generated J F p) (t := univ) (fun b _ => repair_mem p i b)) using 1
  funext x
  simp only [batch,Pi.add_apply,Finset.sum_apply,add_mul,sum_mul,add_assoc]
  rw [← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun b _ => by ring)

private theorem link_mem (p : Primary t k) (i : Fin t) (a b : Fin k) :
    (fun x => link p b a x * d (x last) (some (route p.2.2 (i,b)))) ∈ generated J F p := by
  refine term (c := cut p) (g := gen p) (.inr (.inl (b,a)))
    (fun x => d (x last) (some (route p.2.2 (i,b)))) ?_
  intro x y same
  simp only [same last (rest_mem _ _ (by simp only [cut]; decide))]

private theorem recover (p : Primary t k) (i : Fin t) (a : Fin k) :
    dot (plain (px p.1)) (plain (py p.2.1)) (some (route p.2.2 (i,a))) ∈ generated J F p := by
  have h := (generated J F p).sub_mem ((generated J F p).sub_mem
    (mod_mem p i (aux a)) (star_mem p (core i) a))
    (Submodule.sum_mem (generated J F p) (t := univ) (fun b _ => link_mem p i a b))
  convert h using 1
  funext x
  have e (b : Fin k) : link p b a x * d (x last) (some (route p.2.2 (i,b))) =
      d (x fst) (aux b) * d (x last) (some (route p.2.2 (i,b))) * d (x snd) (aux a) -
        (if b = a then dot (plain (px p.1)) (plain (py p.2.1)) (some (route p.2.2 (i,b))) x
          else (0 : F)) := by
    unfold link dot
    rw [sub_mul,mul_right_comm (d _ (aux b))]
    by_cases ha : b = a <;> simp only [d,ha,ite_true,ite_false,zero_mul,one_mul]
  simp only [Pi.sub_apply,Finset.sum_apply,e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    batch,add_mul,sum_mul,dot]
  rw [mul_right_comm (d _ (core i))]
  ring

theorem other_rows (M : Markers t k) (p : Primary t k) (l : Label t k) (ne : l ≠ some (.inr p)) :
    row M l ∈ generated J F p := by
  have put (a : Plain t) (u v : Letter t k) (w : Z t k) :=
    side_dot (c := cut p) (g := gen (J := J) (F := F) p) (.inl a)
      (p := chooseY p a) (a := plain a) rfl rfl u v w
  apply (generated J F p).add_mem
  · rw [baseline_sum]
    exact Submodule.sum_mem _ fun w _ =>
      put (mx (M w).1) _ _ w (fun _ => rfl) (fun h => False.elim h)
  rcases l with _ | ((a | i | b) | ⟨a,b,w⟩)
  · exact (generated J F p).zero_mem
  · exact put a _ _ none (fun _ => rfl) (fun _ => rfl)
  · exact core_mem p i
  · exact star_mem p _ b
  · by_cases ha : a = p.1
    · by_cases hb : b = p.2.1
      · subst a b
        obtain ⟨⟨i,u⟩,rfl⟩ := cover p.2.2 w (fun h => ne (by rw [h]))
        exact recover p i u
      · exact put (py b) _ _ _ (fun h => (h hb).elim) (fun _ => rfl)
    · exact put (px a) _ _ _ (fun _ => rfl) (fun h => (ha h).elim)

private def target (j : J) (p : Primary t k) : Cell J t k :=
  point (mark j p) (plain (px p.1)) (plain (py p.2.1)) (some p.2.2)

private def test (j : J) (p : Primary t k) (a : Fin k) : Cell J t k :=
  point (mark j p) (aux a) (aux a) (some p.2.2)

private theorem plain_zero (j : J) (p : Primary t k) (a : Plain t) :
    gen p (.inl a) (target j p) = (0 : F) := by
  rcases a with u | v | u | v <;>
    simp [gen,unitAt,chooseY,target,d,point,snd,fst,plain,px,py] <;>
    exact Ne.symm

private theorem annihilate (j : J) (p : Primary t k) (i : Slot p) (u : Cell J t k → F)
    (hu : Dep (cut p i).rest u) :
    gen p i (target j p) * u (target j p) +
      ∑ a, gen p i (test j p a) * u (test j p a) = 0 := by
  rcases i with v | ⟨a,b⟩ | i | b | v
  · rw [plain_zero]
    simp [gen,unitAt,test,d,point,fst,snd,plain,aux]
  · have eq (r : Fin k) : u (test j p r) = u (target j p) := by
      apply hu
      rintro ⟨_ | _,_ | _⟩ h
      · rfl
      · exact ((rest_iff _ _).mp h (by simp only [cut]; decide)).elim
      · exact ((rest_iff _ _).mp h (by simp only [cut]; decide)).elim
      · rfl
    rw [sum_eq_single a]
    · rw [eq]
      by_cases ab : a = b <;>
        simp [gen,link,test,target,d,point,fst,snd,plain,aux,ab]
    · intro r _ ne
      simp [gen,link,test,d,point,fst,snd,plain,aux,ne]
    · simp
  · simp [gen,batch,test,target,point,last,d,avoid]
  · simp [gen,test,target,point,last,d]
  · simp only [gen]
    rcases p with ⟨x,y,_ | ⟨i,a⟩⟩
    · simp [patch]
    · simp [patch,test,target,point,fst,snd,d,plain,aux,SlackExample.core]

/-- Evaluation at the hole plus auxiliary trace kills every choice of
multipliers but detects the baseline-shifted missing primary output. -/
theorem obstruction (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) :
    data F M j ∉ generated J F p := by
  rintro ⟨u,hu,eq⟩
  have zero : data F M j (target j p) + ∑ a, data F M j (test j p a) = 0 := by
    simp only [eq,eval]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => annihilate j p i _ (hu i)
  rcases p with ⟨a,b,z⟩
  simp [data,target,test,mark,point,fst,snd,last,row,baseline,extra,dot,d,plain,aux,px,mx] at zero

private def erased (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) (x : Cell J t k) :=
  if (x out : Index J t k) = mark j p then 0 else data F M j x

private theorem erase_mem (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) :
    erased F M j p ∈ generated J F p := by
  let r (o : Index J t k) : Cell J t k → F :=
    if o = mark j p then 0 else if o.1 = j then row M o.2 else 0
  have eq : erased F M j p = (fun x => r (x out) x) := by
    funext x
    simp only [r,erased,data,ite_apply,Pi.zero_apply]
  rw [eq]
  apply assemble (fun i => (legal p i).2)
  rintro ⟨a,l⟩
  unfold r
  split
  · exact Submodule.zero_mem _
  · rename_i ne
    split
    · rename_i h
      exact other_rows M p l (fun e => ne (Prod.ext h e))
    · exact Submodule.zero_mem _

variable [Fintype J]

theorem retain_mark (M : Markers t k) (j : J) (p : Primary t k)
    (hq : 5*t+k+k*k+charge p.2.2 < q) (he : k*k+charge p.2.2 ≤ e)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) : mark j p ∈ S out := by
  by_contra miss
  have ext : Extends S (data F M j) (patterns (cut p)) :=
    (keep j).2 _ (by rwa [slot_card]) (by rw [slot_card,data_rank]; omega) _
      (fun i => (legal p _).1)
  apply obstruction F M j p
  refine force ext (fixed p) ?_ (erase_mem F M j p) ?_
  · intro i x a ha
    have ne : a ≠ out := fun h => (legal p i).2 (h ▸ ha)
    have tr : a = last ∨ a = fst ∨ a = snd := by
      rcases a with ⟨_ | _,_ | _⟩ <;> first | decide | exact (ne rfl).elim
    rcases tr with rfl | xy
    · exact retain_z M j (by omega) S keep _
    · exact retain_xy M j (by omega) S keep a xy _
  · intro x hx
    exact (ite_eq_right (show x out ≠ mark j p from fun h => miss (h ▸ hx out))).symm

/-- Output singletons must lie in W whenever they cannot be absorbed by
changing only the free multipliers of the other terms. -/
def Contains (M : Markers t k) (q e : ℕ) (W : Submodule F (Index J t k → F)) : Prop :=
  ∀ (j : J) (I : Type) [Fintype I] (c : I → Cut Axis) (g u : I → Cell J t k → F)
    (a : Index J t k → F) (h : Cell J t k → F),
    Fintype.card I + 1 < q → Fintype.card I + 1 ≤ rank (allowed true) (data F M j) + e →
    co.pat ∈ family true → (∀ i, (c i).pat ∈ family true ∧ out ∉ (c i).fixed) →
    Fixed c g → Free c u → Dep co.rest h →
    (∀ x, data F M j x = eval g u x + a (x out) * h x) →
    (¬ ∃ v, Free c v ∧ ∀ x, data F M j x = eval g v x) → a ∈ W

theorem indicator (M : Markers t k) (j : J) (p : Primary t k)
    (hq : 5*t+k+k*k+charge p.2.2+1 < q) (he : k*k+charge p.2.2+1 ≤ e)
    (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    (fun o => d o (mark j p)) ∈ W := by
  obtain ⟨u,hu,eq⟩ := erase_mem F M j p
  let H : Cell J t k → F := row M (some (.inr p))
  refine h j _ (cut p) (gen p) u _ H (by rw [slot_card]; omega)
    (by rw [slot_card,data_rank]; omega) (Or.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))
    ?_ (fixed p) hu ?_ ?_ (obstruction F M j p)
  · intro i
    obtain ⟨ok,away⟩ := legal p i
    exact ⟨by simp only [SlackExample.family,Set.mem_ofPred_eq] at ok ⊢; tauto,away⟩
  · intro x y same
    rcases p with ⟨a,b,z⟩
    simp only [H,row,baseline,Pi.add_apply,extra,dot,same fst (rest_mem _ _ (by decide)),
      same snd (rest_mem _ _ (by decide)),same last (rest_mem _ _ (by decide))]
  · intro x
    rw [← eq]
    by_cases hx : (x out : Index J t k) = mark j p
    · simp only [erased,ite_eq_left hx,zero_add,show d (x out) (mark j p) = (1 : F)
        from ite_eq_left hx,one_mul]
      unfold data
      rw [hx]
      simp [mark,H]
    · simp only [erased,ite_eq_right hx,show d (x out) (mark j p) = (0 : F)
        from ite_eq_right hx,zero_mul,add_zero]

abbrev Positions (J : Type) (U : Finset (Tail t k)) := J × Fin t × Fin t × ↥U

def label {U : Finset (Tail t k)} (z : Positions J U) :=
  mark z.1 (z.2.1,z.2.2.1,z.2.2.2.val)

omit [Fintype J] in
private theorem inject {U : Finset (Tail t k)} :
    Function.Injective (label (J := J) (U := U)) := by
  rintro ⟨j,a,b,r⟩ ⟨i,c,d,s⟩ eq
  simpa [label,mark,Subtype.val_inj] using eq

private theorem count (U : Finset (Tail t k)) :
    Fintype.card (Positions J U) = Fintype.card J * t^2 * U.card := by
  simp only [Positions,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]; ring

/-- The exact family of primary output letters for the selected nonstars. -/
def positions (J : Type) [Fintype J] (U : Finset (Tail t k)) : Finset (Index J t k) :=
  univ.image (label (J := J) (U := U))

theorem positions_card (J : Type) [Fintype J] (U : Finset (Tail t k)) :
    (positions J U).card = Fintype.card J * t^2 * U.card := by
  rw [positions,card_image_of_injective _ inject,card_univ,count]

theorem positions_forced (M : Markers t k) (U : Finset (Tail t k))
    (budget : ∀ z ∈ U, 5*t+k+k*k+charge z < q ∧ k*k+charge z ≤ e)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) : positions J U ⊆ S out := by
  intro o ho
  obtain ⟨⟨j,a,b,z⟩,_,rfl⟩ := mem_image.mp ho
  exact retain_mark M j (a,b,z.val) (budget z z.property).1 (budget z z.property).2 S keep

private theorem dim_bound (M : Markers t k) (U : Finset (Tail t k))
    (budget : ∀ z ∈ U, 5*t+k+k*k+charge z+1 < q ∧ k*k+charge z+1 ≤ e)
    (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    Fintype.card J * t^2 * U.card ≤ Module.finrank F W := by
  have mem (z : Positions J U) : (fun o => d o (label z)) ∈ W := by
    obtain ⟨j,a,b,z⟩ := z
    exact indicator M j (a,b,z.val) (budget z z.property).1 (budget z z.property).2 W h
  let v := fun z : Positions J U => (⟨fun o => d o (label z),mem z⟩ : W)
  have li : LinearIndependent F v := by
    apply linearIndependent_iff'.mpr
    intro S c eq z hz
    have ev := congrArg (fun w : W => (w : Index J t k → F) (label z)) eq
    have one : (∑ x ∈ S, if z = x then c x else 0) = c z := by
      rw [sum_eq_single z]
      · simp
      · intro x _ ne; exact ite_eq_right (Ne.symm ne)
      · exact fun h => (h hz).elim
    simpa [v,d,Finset.sum_apply,inject.eq_iff,one,hz] using ev
  rw [← count]
  exact li.fintype_card_le_finrank

/-- The extra `s t²` positions need no repair slot. -/
theorem zero_positions (M : Markers t k) (hq : 5*t+k+k*k < q) (he : k*k ≤ e)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) :
    positions J ({none} : Finset (Tail t k)) ⊆ S out ∧
      (positions J ({none} : Finset (Tail t k))).card = Fintype.card J * t^2 := by
  refine ⟨positions_forced M _ ?_ S keep,by simp [positions_card]⟩
  intro z hz
  obtain rfl := mem_singleton.mp hz
  simp [charge,hq,he]

theorem zero_dimension (M : Markers t k) (hq : 5*t+k+k*k+1 < q) (he : k*k+1 ≤ e)
    (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    Fintype.card J * t^2 ≤ Module.finrank F W := by
  simpa using dim_bound M {none} (by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    simp [charge,hq,he]) W h

theorem output_count (M : Markers t k) (hq : 5*t+k+k*k+1 < q) (he : k*k+1 ≤ e)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) :
    Fintype.card J * t^2 * (1+t*k) ≤ (S out).card := by
  have bound := card_le_card (positions_forced M univ (by
    intro z _
    unfold charge; split <;> omega) S keep)
  rw [positions_card,card_univ] at bound
  simpa only [Tail,Batch,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Nat.add_comm (t*k) 1] using bound

theorem dimension (M : Markers t k) (hq : 5*t+k+k*k+2 < q) (he : k*k+2 ≤ e)
    (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    Fintype.card J * t^2 * (1+t*k) ≤ Module.finrank F W := by
  have bound := dim_bound M univ (by
    intro z _
    unfold charge; split <;> omega) W h
  rw [card_univ] at bound
  simpa only [Tail,Batch,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Nat.add_comm (t*k) 1] using bound

/-- The interpolation witness with one common baseline, over every field.
No positivity assumption on k is necessary for these finite bounds. -/
theorem original (J : Type) [Fintype J] (room : k+2 ≤ t) :
    ∃ M : Markers t k, ∀ (F : Type) [Field F],
      (∀ j : J, ∀ b, rank (allowed b) (data F M j) = 5*t+k) ∧
      (∀ q e, 5*t+k+k*k+1 < q → k*k+1 ≤ e →
        ∀ S : ∀ i, Finset (Grid J t k i), Good M F q e S →
          Fintype.card J * t^2 * (1+t*k) ≤ (S out).card) ∧
      (∀ q e, 5*t+k+k*k+2 < q → k*k+2 ≤ e →
        ∀ W : Submodule F (Index J t k → F), Contains M q e W →
          Fintype.card J * t^2 * (1+t*k) ≤ Module.finrank F W) := by
  obtain ⟨M⟩ := markers_exist room
  exact ⟨M,fun F _ => ⟨data_rank F M,fun _ _ hq he => output_count M hq he,
    fun _ _ hq he => dimension M hq he⟩⟩

#check obstruction
#print axioms obstruction
#check retain_mark
#print axioms retain_mark
#check indicator
#print axioms indicator
#check positions_card
#print axioms positions_card
#check positions_forced
#print axioms positions_forced
#check zero_positions
#print axioms zero_positions
#check zero_dimension
#print axioms zero_dimension
#check output_count
#print axioms output_count
#check dimension
#print axioms dimension
#check original
#print axioms original
#check slot_card
#print axioms slot_card
#check other_rows
#print axioms other_rows
#check markers_exist
#print axioms markers_exist
#check map_data
#print axioms map_data
#check data_rank
#print axioms data_rank
#check retain_xy
#print axioms retain_xy
#check retain_z
#print axioms retain_z
end SliceCore.Block.SlackOriginal
