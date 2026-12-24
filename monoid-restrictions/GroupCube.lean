module

public import Lists
public import PrimeTest

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset

variable {I G M : Type} [DecidableEq I] [Group G] {l : List I}

/-- Set a prescribed endpoint by changing one free letter. -/
private theorem endpoint (nd : l.Nodup) (i : I) (hi : i ∈ l) (y : I → G) (g : G) :
    ∃ b : I → G, (l.map b).prod = g ∧ ∀ j, j ≠ i → b j = y j := by
  induction l generalizing g with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases h : a = i
    · subst a
      let b := Function.update y i (g * (l.map y).prod⁻¹)
      have tail : l.map b = l.map y := List.map_congr_left fun j hj =>
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      exact ⟨b,by rw [List.map_cons,List.prod_cons,tail]; simp [b],
        fun j hj => Function.update_of_ne hj _ _⟩
    obtain ⟨b,eq,fixed⟩ := ih rest ((List.mem_cons.mp hi).resolve_left (Ne.symm h)) ((y a)⁻¹*g)
    exact ⟨b,by rw [List.map_cons,List.prod_cons,fixed _ h,eq]; simp,fixed⟩

/-- Normalize each increment by the actual baseline suffix. -/
private theorem suffix (nd : l.Nodup) (b : I → G) (z : G) :
    ∃ v : I → G, ∀ B : Finset I,
      (l.map fun i => if i ∈ B then v i else b i).prod =
        (l.map b).prod * z^(l.toFinset ∩ B).card := by
  induction l with
  | nil => exact ⟨b,by simp⟩
  | cons a l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨v,eq⟩ := ih rest
    let t := (l.map b).prod
    let u := Function.update v a (b a * t * z * t⁻¹)
    refine ⟨u,?_⟩
    intro B
    have tail : (l.map fun i => if i ∈ B then u i else b i) =
        (l.map fun i => if i ∈ B then v i else b i) := by
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ a := by rintro rfl; contradiction
      simp [u,ne]
    rw [List.map_cons,List.prod_cons,tail,eq,List.map_cons,List.prod_cons,List.toFinset_cons]
    by_cases h : a ∈ B
    · have ins : insert a l.toFinset ∩ B = insert a (l.toFinset ∩ B) := by
        ext i; by_cases hi : i = a <;> simp [hi,h]
      rw [ins,card_insert_of_notMem (by simp [fresh]),pow_succ']
      simp [h,u,t,mul_assoc]
    · have skip : insert a l.toFinset ∩ B = l.toFinset ∩ B := by
        ext i; by_cases hi : i = a <;> simp [hi,h]
      rw [skip,ite_eq_right h,mul_assoc]

/-- Inactive letters become constants and keep no charge. -/
def restrictWord (S : Finset I) (b v : I → G) (w : Word I G M) : Word S Bool M :=
  w.map fun r => match r with
    | .inl c => .inl c
    | .inr (i,f) => if h : i ∈ S then .inr (⟨i,h⟩,fun d => f (if d then v i else b i))
      else .inl (f (b i))

def input (S : Finset I) (b v : I → G) (x : S → Bool) (i : I) :=
  if i ∈ (bits x).map (Function.Embedding.subtype _) then v i else b i

omit [Group G] in
private theorem restriction [Monoid M] (S : Finset I) (b v : I → G) (x : S → Bool)
    (w : Word I G M) : value x (restrictWord S b v w) = value (input S b v x) w := by
  unfold value restrictWord
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro (c|⟨i,f⟩) _
  · rfl
  by_cases h : i ∈ S <;> simp [input,h,bits]

omit [Group G] in
private theorem frequency (S : Finset I) (b v : I → G) (ws : List (Word I G M)) (i : S) :
    ((ws.map (restrictWord S b v)).flatMap sites).count i = (ws.flatMap sites).count i.val := by
  have one (w : Word I G M) : (sites (restrictWord S b v w)).count i = (sites w).count i.val := by
    induction w with
    | nil => rfl
    | cons r w ih =>
      unfold sites restrictWord at ih ⊢
      rcases r with c|⟨j,f⟩
      · exact ih
      by_cases h : j ∈ S
      · simpa [h,List.filterMap_cons,List.count_cons] using ih
      · have ne : j ≠ i.val := by intro e; exact h (e.symm ▸ i.property)
        simpa [h,List.filterMap_cons,ne] using ih
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons,List.flatMap_cons,List.count_append,one,ih]

variable [Monoid M] [Fintype M] [DecidableEq M] {n e p R J t : ℕ}

/-- Arbitrary heavy letters can already be fixed. The order of multiplication
is independent of the addresses read by the lists. -/
theorem product_bound (ws : List (Word I G M)) (nonempty : 0 < ws.length)
    (law : ∀ z : M, z^(n+e) = z^n) (he : 0 < e) (hp : 0 < p) (cop : Nat.Coprime e p)
    (f : G → Bool) (test : ∃ g z, orderOf z = p ∧ f g ≠ f (g*z))
    (ht : 0 < t) (scales : J = 64 * Fintype.card M * t)
    (hr : 32*t ≤ R) (base : 144*(e*e+e+p)*Fintype.card M*t^2*Fintype.card M^t ≤ R)
    (S : Finset I) (y : I → G) (nd : l.Nodup) (covered : ∀ i ∈ S, i ∈ l)
    (light : ∀ i ∈ S, (ws.flatMap sites).count i ≤ t)
    (dec : ∀ x x' : I → G, (∀ i ∉ S, x i = y i) → (∀ i ∉ S, x' i = y i) →
      ws.map (value x) = ws.map (value x') → f (l.map x).prod = f (l.map x').prod) :
    S.card < ws.length * R^J := by
  obtain ⟨g,z,ord,diff⟩ := test
  obtain empty|⟨i,hi⟩ := S.eq_empty_or_nonempty
  · rw [empty,card_empty]; exact Nat.mul_pos nonempty (pow_pos (by omega) _)
  obtain ⟨b,start,keep⟩ := endpoint nd i (covered i hi) y g
  obtain ⟨v,eq⟩ := suffix nd b z
  let out : ZMod p → Bool := fun r => f (g * z^r.val)
  have atNat (k : ℕ) : out k = f (g*z^k) := by
    unfold out; rw [ZMod.val_natCast,← ord,pow_mod_orderOf]
  have live : ∃ a b, out a ≠ out b := by
    refine ⟨↑(0:ℕ),↑(1:ℕ),?_⟩
    rw [atNat,atNat,pow_zero,mul_one,pow_one]; exact diff
  let W := ws.map (restrictWord S b v)
  have frozen (x : S → Bool) (j) (hj : j ∉ S) : input S b v x j = y j := by
    have no : j ∉ (bits x).map (Function.Embedding.subtype _) :=
      fun m => hj ((bits x).property_of_mem_map_subtype m)
    exact (ite_eq_right no).trans (keep j (by rintro rfl; contradiction))
  have product (x : S → Bool) : f (l.map (input S b v x)).prod = out (bits x).card := by
    let B := (bits x).map (Function.Embedding.subtype _)
    have sub : B ⊆ l.toFinset := fun j hj => List.mem_toFinset.mpr
      (covered j ((bits x).property_of_mem_map_subtype hj))
    unfold input
    rw [eq B,inter_eq_right.mpr sub,start,atNat,show B.card = (bits x).card from card_map _]
  have eval (x : S → Bool) : W.map (value x) = ws.map (value (input S b v x)) := by
    unfold W; rw [List.map_map]; exact List.map_congr_left fun w _ => restriction S b v x w
  rw [← Fintype.card_coe S,← show W.length = ws.length from List.length_map _]
  refine periodic W (by simpa [W] using nonempty) law he hp cop out live ht rfl scales hr base ?_ ?_
  · intro j
    simpa only [W,List.count_eq_countP,Bool.beq_eq_decide_eq] using
      (frequency S b v ws j).le.trans (light j j.property)
  intro x x' same
  rw [eval,eval] at same
  rw [← product,← product]
  exact dec _ _ (frozen x) (frozen x') same

#print axioms product_bound
end MonoidRestrictions.Physical
