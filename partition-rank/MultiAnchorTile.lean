module

public import MultiAnchorSchur

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {F R : Type*} [Field F] [CommRing R] {m : ℕ}

def chosen (x : Option (Fin m)) : Finset (Binary m) :=
  x.elim univ (fun i => univ.filter fun l => l i = 0)

def localCost (m : ℕ) := ∑ x : Option (Fin m), (chosen x).card

theorem binary_count (m : ℕ) : Fintype.card (Binary m) = 2^m := by simp [Binary]

theorem cost_eq (m : ℕ) : 2 * localCost m = 2^m * (m+2) := by
  have half (i : Fin m) : 2 * (chosen (some i)).card = 2^m := by
    let p : Equiv.Perm (Binary m) := Equiv.piCongrRight fun _ => Equiv.swap 0 1
    have flip (x : Fin 2) : (Equiv.swap 0 1).symm x = 0 ↔ x ≠ 0 := by fin_cases x <;> decide
    have eq : (chosen (some i)).map p.toEmbedding = univ.filter (fun l : Binary m => ¬l i = 0) := by
      ext l; rw [mem_map_equiv]; simp only [chosen,Option.elim_some,mem_filter,mem_univ,true_and]
      exact flip _
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Binary m))) (fun l => l i = 0)
    rw [← eq,card_map,card_univ,binary_count] at h
    rw [two_mul]; exact h
  rw [localCost,Fintype.sum_option,mul_add,mul_sum]
  simp only [half,show chosen (m := m) none = univ from rfl,card_univ,binary_count,
    sum_const,nsmul_eq_mul,Fintype.card_fin]
  norm_cast
  ring

def LocalWords (ι : F →+* R) (T : Tile m R) (P : Option (Fin m) → Option (Fin m) → Prop) (t : ℕ) :=
  ∃ (a b : Fin t → Option (Fin m) → F) (c d : Fin t → Binary m → R),
    ∀ x y, P x y → ∀ u v, T x y u v = ∑ l, ι (a l x * b l y) * c l u * d l v

theorem LocalWords.of_index {J : Type} [Fintype J] {ι : F →+* R} {T : Tile m R}
    {P : Option (Fin m) → Option (Fin m) → Prop} {t : ℕ} (size : Fintype.card J = t)
    (a b : J → Option (Fin m) → F) (c d : J → Binary m → R)
    (eq : ∀ x y, P x y → ∀ u v, T x y u v = ∑ l, ι (a l x * b l y) * c l u * d l v) :
    LocalWords ι T P t := by
  let e := (Fintype.equivFinOfCardEq size).symm
  exact ⟨a ∘ e,b ∘ e,c ∘ e,d ∘ e,fun x y p u v => (eq x y p u v).trans
    (Equiv.sum_comp e (fun l => ι (a l x * b l y) * c l u * d l v)).symm⟩

theorem map_mark (ι : F →+* R) (l : Binary m) (x : Option (Fin m)) : ι (mark l x) = mark l x := by
  cases x <;> simp [mark,bit,apply_ite ι]

theorem tile (ι : F →+* R) (r : R) (hr : r * r = r - 1) (m : ℕ) :
    ∃ T : Tile m R, T none none = 1 ∧ (∃ D, localAlt T * D = 1) ∧
      (∀ z, LocalWords ι T (fun x y => Side z true x ∧ Side z false y) (2^m)) ∧
      LocalWords ι T Spec (localCost m) := by
  obtain ⟨A,B,comm,sqC,cut⟩ := binary_sites r hr m
  refine ⟨join A B,by simp [join],local_inv A B comm sqC,?_,?_⟩
  · intro z
    obtain ⟨C,D,e⟩ := cut z
    apply LocalWords.of_index (binary_count m) mark mark (fun l u => C u l) (fun l => D l)
    intro x y h u v
    simp only [e _ _ h.1 h.2,map_mul,map_mark]
  let z (x : Option (Fin m)) (i : Fin m) := decide (x = some i)
  choose C D eq using fun x => cut (z x)
  let J := Σ x : Option (Fin m), ↥(chosen x)
  have size : Fintype.card J = localCost m := by simp [J,Fintype.card_sigma,localCost]
  apply LocalWords.of_index size (fun l x => if x = l.1 then mark l.2.val l.1 else 0)
    (fun l y => mark l.2.val y) (fun l u => C l.1 u l.2.val) (fun l => D l.1 l.2.val)
  intro x y ok u v
  have hx : Side (z x) true x := by cases x <;> simp [Side,z]
  have hy : Side (z x) false y := by cases x <;> cases y <;> simp [Side,z,Spec] at *; exact ok
  rw [eq _ _ _ hx hy,Fintype.sum_sigma,sum_eq_single x]
  · simp only [↓reduceIte,map_mul,map_mark]
    refine Eq.trans ?_ (sum_attach (chosen x) (fun l => mark l x * mark l y * C x u l * D x l v)).symm
    symm; apply sum_subset (subset_univ _)
    intro l _ hl
    cases x with
    | none => simp [chosen] at hl
    | some i => simp [chosen] at hl; simp [mark,bit,hl]
  · intro x' _ ne; simp [Ne.symm ne]
  · simp

end Anchor.Multi
end
