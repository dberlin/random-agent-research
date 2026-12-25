module

public import MonomialCoverGuard

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Example
open Classical Finset Guard

variable {r t p : ℕ} {J F E : Type} [Field F] [Field E]

abbrev Point (J : Type) (r t p : ℕ) := ∀ i, Alphabet J r t p i

def output (x : Point J r t p) : J × Label r t p := x none

def mark (p : ℕ) (j : J) (e : Tuple r t) : J × Label r t p := (j,.inl e)

def data (F : Type) [Field F] (hr : 3 ≤ r) (t p : ℕ) (j : J) : Point J r t p → F :=
  table (A := Alphabet J r t p) none (row hr) (fun z => if (z : J × Label r t p).1 = j then 1 else 0)

def erased (F : Type) [Field F] (hr : 3 ≤ r) (p : ℕ) (j : J) (e : Tuple r t)
    (x : Point J r t p) : F := if output x = mark p j e then 0 else data F hr t p j x

variable [Fintype J] [NeZero r]

private theorem weighted_rank (hr : 3 ≤ r) (ht : 1 ≤ t) (w : J × Label r t p → F)
    (active : ∃ j, ∀ l, w (j,l) ≠ 0) :
    rank available (table (A := Alphabet J r t p) none (row hr) w) =
      r * (2*t-1) + 1 + p := by
  have least := ordinary_rank (A := Alphabet J r t p) (o := none) (row := row hr)
    (fun _ => rfl) w
  let e : Tuple r t := fun _ => ⟨0,ht⟩
  obtain ⟨S, hit, eq⟩ := least.1
  exact le_antisymm ((least.2 ⟨_,full_cover hr e w,rfl⟩).trans
    (card_image_le.trans (plan_bound e ht))) ((price hr ht active hit).trans eq.le)

/-- Disjoint output copies have the same exact rank for every nonzero
combination, even after scalar extension. -/
theorem combination_rank (hr : 3 ≤ r) (ht : 1 ≤ t) (p : ℕ) (g : F →+* E)
    (c : J → E) (hc : c ≠ 0) :
    rank available (fun x => ∑ j, c j * g (data F hr t p j x)) =
      r * (2*t-1) + 1 + p := by
  let w : J × Label r t p → E := fun z => c z.1
  have eq : (fun x => ∑ j, c j * g (data F hr t p j x)) =
      table (A := Alphabet J r t p) none (row hr) w := by
    funext x
    by_cases h : x = row hr (output x)
    · simp only [data, table, ite_eq_left (show x = row hr (x none) from h)]
      simp [w]
    · simp [data,table,show x ≠ row hr (x none) from h]
  rw [eq]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  exact weighted_rank hr ht _ ⟨j,fun _ => hj⟩

theorem data_rank (F : Type) [Field F] (hr : 3 ≤ r) (ht : 1 ≤ t) (p : ℕ) (j : J) :
    rank available (data F hr t p j) = r * (2*t-1) + 1 + p :=
  weighted_rank hr ht _ ⟨j,fun _ => by simp⟩

private theorem erased_upper (F : Type) [Field F] (hr : 3 ≤ r) (ht : 1 ≤ t)
    (p : ℕ) (j : J) (e : Tuple r t) :
    rank available (erased F hr p j e) + 1 ≤ r * (2*t-1) + 1 + p := by
  apply le_trans _ (near_size J hr ht e p)
  apply Nat.add_le_add_right
  apply rank_le
  apply admits_supported (near J hr e p)
  · exact fun v hv => singleton _ none (inputs J hr e _ v hv)
  intro x hx
  have ne : output x ≠ mark p j e := by
    intro h
    exact hx (ite_eq_left h)
  have hn : data F hr t p j x ≠ 0 := by simpa only [erased,ite_eq_right ne] using hx
  have eq : x = row hr (output x) := by
    by_contra h
    exact hn (ite_eq_right h)
  have first : (output x).1 = j := by
    by_contra h
    exact hn ((ite_eq_left eq).trans (ite_eq_right h))
  have other : (output x).2 ≠ Sum.inl e := fun h => ne (Prod.ext first h)
  obtain ⟨i,hi⟩ := critical_cover J hr e _ other
  refine ⟨some i, ?_⟩
  rw [congrFun eq (some i)]
  exact hi

/-- Every marked letter pays for one term in a minimum decomposition:
the remainder has rank exactly one less, and the multiplier is independent
of the output coordinate. -/
theorem critical_output (F : Type) [Field F] (hr : 3 ≤ r) (ht : 1 ≤ t)
    (p : ℕ) (j : J) (e : Tuple r t) :
    rank available (erased F hr p j e) + 1 = rank available (data F hr t p j) ∧
    ∃ b : Point J r t p → F,
      (∀ x y, (∀ i, i ≠ none → x i = y i) → b x = b y) ∧
      ∀ x, data F hr t p j x = erased F hr p j e x +
        (if output x = mark p j e then 1 else 0) * b x := by
  let z : Alphabet J r t p none := mark p j e
  let b := fun x => data F hr t p j (Function.update x none z)
  have dep : ∀ x y : Point J r t p, (∀ i, i ≠ none → x i = y i) → b x = b y := by
    intro x y h
    apply congrArg (data F hr t p j)
    exact Function.update_eq_iff.mpr ⟨by simp, fun i hi => by
      rw [Function.update_of_ne hi, h i hi]⟩
  have eq (x) : data F hr t p j x = erased F hr p j e x +
      (if output x = mark p j e then 1 else 0) * b x := by
    by_cases h : output x = mark p j e
    · have upd : Function.update x none z = x :=
        Function.update_eq_iff.mpr ⟨h.symm,fun _ _ => rfl⟩
      simp [erased,h,b,upd]
    · simp [erased,h]
  refine ⟨le_antisymm ((erased_upper F hr ht p j e).trans (data_rank F hr ht p j).ge) ?_,
    b,dep,eq⟩
  have slice := admits_slice (X := Alphabet J r t p) none
    (singleton none (some 0) (by simp))
    (fun u : J × Label r t p => if u = mark p j e then (1 : F) else 0) b dep
  apply rank_le
  rw [funext eq]
  exact (ranked available (erased F hr p j e)).add slice

/-- A box preserving the truncated ordinary ranks of even just the
individual tables must keep all `s * t^r` marked output letters. -/
theorem output_count (F : Type) [Field F] (hr : 3 ≤ r) (ht : 1 ≤ t) {q : ℕ}
    (hq : r * (2*t-1) + 1 + p ≤ q) (S : ∀ i, Finset (Alphabet J r t p i))
    (keep : ∀ j, min q (rank available (Rect.keep S (data F hr t p j))) =
      min q (rank available (data F hr t p j))) :
    Fintype.card J * t ^ r ≤ (S none).card := by
  have mem (j : J) (e : Tuple r t) : mark p j e ∈ S none := by
    by_contra missing
    have eq : Rect.keep S (data F hr t p j) = Rect.keep S (erased F hr p j e) := by
      funext x
      unfold Rect.keep
      split
      · rename_i hx
        have ne : output x ≠ mark p j e := fun he => missing (he ▸
          (show output x ∈ S none from hx none))
        exact (ite_eq_right ne).symm
      · rfl
    obtain ⟨a,ha,h⟩ := ranked available (erased F hr p j e)
    have le := rank_le available (show Admits (ordinary _) (Rect.keep S (data F hr t p j))
        (rank available (erased F hr p j e)) from eq.symm ▸ ⟨a,ha,h.masked S⟩)
    have full := keep j
    rw [data_rank F hr ht, min_eq_right hq] at full
    exact (Nat.not_succ_le_self _) ((erased_upper F hr ht p j e).trans
      (full.ge.trans ((min_le_right _ _).trans le)))
  let f : J × Tuple r t → J × Label r t p := fun z => mark p z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨j,e⟩ ⟨k,d⟩ h
    simpa [f,mark] using h
  have sub : univ.image f ⊆ S none := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem _ _
  have bound := card_le_card sub
  simp [card_image_of_injective _ inj,Tuple] at bound
  exact bound

#check combination_rank
#print axioms combination_rank
#check critical_output
#print axioms critical_output
#check output_count
#print axioms output_count
end SliceCore.Block.Rectangular.MonomialCover.Example
