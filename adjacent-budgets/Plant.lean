module
public import Isolation

@[expose] public section
namespace Adjacent.Hash
open Finset Filter Layout Protocol Product Adjacent.Uniform
open scoped Classical
noncomputable section
variable {s i : ℕ}

def binary : ∀ n : ℕ, ℕ → Word n
  | 0,_ => Fin.elim0
  | n+1,v => Fin.snoc (binary n (v/2)) (decide (v%2 = 1))

theorem binary_exact {n v : ℕ} (h : v < 2^n) : bits (binary n v) = v := by
  induction n generalizing v with
  | zero => simp at h; simp [bits,h]
  | succ n ih =>
    have hd : v/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [← pow_succ])
    have eq : bits (binary (n+1) v) =
        2*bits (binary n (v/2))+(decide (v%2=1)).toNat := by
      unfold bits
      rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
      simp [binary]
    rw [eq,ih hd]
    by_cases he : v%2=1 <;> simp [he] <;> omega

abbrev Label (s : ℕ) := Word (Nat.clog 2 s)
def label (s v : ℕ) : Label s := binary _ v

theorem label_exact {v : ℕ} (h : v < s) : choose (label s v) s = v := by
  unfold choose label
  rw [binary_exact (h.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)),Nat.mod_eq_of_lt h]

abbrev Code (s : ℕ) := Label s × Label s
abbrev Raw (s : ℕ) := Trial s (height s)

def trim (h : i ≤ height s) : Raw s ≃ Trial s i × Word (height s-i) :=
  let cut : Word (height s) ≃ Word i × Word (height s-i) :=
    (castWord (Nat.add_sub_of_le h).symm).trans (split _ _)
  ((Equiv.refl _).prodCongr cut).trans (Equiv.prodAssoc _ _ _).symm

def command (sim : Simulator) (p : Code s) : Word s → Word s :=
  sim s (choose p.1 s + 1) (choose p.2 s + 1)

def plantedField (p : Code s) (M : Pair s) (i : ℕ) : Field s :=
  (params s).symm (p,label (height s + 1) i,M)

def aim (_h : i ≤ height s) (y : Word s) (z : Trial s i) : Word (height s) := fun j =>
  if a : j.val < i then z.2 ⟨j.val,a⟩
  else hashBit (z.1.2 ⟨j.val-i,by have := j.isLt; omega⟩) y

def plant (p : Code s) (h : i ≤ height s) (y : Word s) (z : Trial s i) : Query s :=
  (queryParts s).symm (plantedField p z.1 i,aim h y z)

theorem field_eq (p : Code s) (M : Pair s) (i : ℕ) :
    params s (plantedField p M i) = (p,label (height s+1) i,M) :=
  (params s).apply_symm_apply _

theorem choose_level (p : Code s) (M : Pair s) (h : i ≤ height s) :
    level (plantedField p M i) = i := by
  have hl := label_exact (s := height s + 1) (v := i) (Nat.lt_succ_of_le h)
  simp only [level,field_eq,hl]

theorem field_run (sim : Simulator) (p : Code s) (M : Pair s) (i : ℕ) (x : Word s) :
    run sim (plantedField p M i) x = command sim p x := by
  simp only [run,field_eq,command]

theorem plant_valid (sim : Simulator) (p : Code s) (h : i ≤ height s)
    (x y : Word s) (z : Trial s i) :
    target sim (plantedField p z.1 i) x = aim h y z ↔ passes h (command sim p) y x z := by
  let f := command sim p
  have a (j : Fin (height s)) :
      target sim (plantedField p z.1 i) x j =
      if j.val < i then hashBit (z.1.1 j) x else
        hashBit (z.1.2 ⟨j.val-i,by have := j.isLt; omega⟩) (f x) := by
    simp only [target,field_eq,choose_level p z.1 h,field_run,f]
  constructor
  · intro eq
    constructor
    · funext j
      have e := congrFun eq (j.castLE h)
      have hj : (j.castLE h).val < i := j.isLt
      rw [a,ite_eq_left hj,aim,dite_eq_left hj] at e
      exact e
    · funext j
      let u : Fin (height s) := ⟨j.val+i,by have := j.isLt; omega⟩
      have ge : ¬u.val < i := by simp [u]
      have e := congrFun eq u
      rw [a,ite_eq_right ge,aim,dite_eq_right ge] at e
      have t : (⟨u.val-i,by have := u.isLt; omega⟩ : Fin (height s)) =
          j.castLE (Nat.sub_le (height s) i) := by ext; simp [u]
      rw [t] at e
      exact e
  · rintro ⟨ha,hb⟩
    funext j
    rw [a,aim]
    by_cases hj : j.val < i
    · rw [ite_eq_left hj,dite_eq_left hj]
      exact congrFun ha ⟨j.val,hj⟩
    rw [ite_eq_right hj,dite_eq_right hj]
    exact congrFun hb ⟨j.val-i,by have := j.isLt; omega⟩

theorem planted_iff (sim : Simulator) (sat : Accept) (p : Code s) (h : i ≤ height s)
    (d : Fin 2) (y : Word s) (z : Trial s i) (w : Witness s) :
    questions sim sat s d (plant p h y z) w ↔
    passes h (command sim p) y (witnessParts s w).1 z ∧
      if d = 1 then (witnessParts s w).2 = (fun _ => false)
      else sat s (command sim p (witnessParts s w).1) (witnessParts s w).2 := by
  simp only [questions,plant,Equiv.apply_symm_apply,plant_valid sim p h,field_run]

def validExternal (sat : Accept) (f : Word s → Word s) (d : Fin 2) (y : Word s) (w : Witness s) :=
  f (witnessParts s w).1 = y ∧ (d ≠ 1 → sat s y (witnessParts s w).2)

theorem isolated_answers (sim : Simulator) (sat : Accept) (p : Code s) (h : i ≤ height s)
    (d : Fin 2) (y : Word s) (z : Trial s i) (iso : isolated h (command sim p) y z) :
    ((∃ w, validExternal sat (command sim p) d y w) →
      ∃ w, questions sim sat s d (plant p h y z) w) ∧
    ∀ w, questions sim sat s d (plant p h y z) w → validExternal sat (command sim p) d y w := by
  constructor
  · rintro ⟨w,_,hw⟩
    obtain ⟨x,hx⟩ := iso.1
    refine ⟨(witnessParts s).symm (x,if d = 1 then fun _ => false else (witnessParts s w).2),
      (planted_iff ..).mpr ?_⟩
    simp only [Equiv.apply_symm_apply,iso.2 _ hx]
    by_cases hd : d = 1
    · simp [hd,hx]
    simpa [hd] using And.intro hx (hw hd)
  · intro w hw
    obtain ⟨hx,good⟩ := (planted_iff ..).mp hw
    have eq := iso.2 _ hx
    exact ⟨eq,fun hd => by rw [ite_eq_right hd,eq] at good; exact good⟩

theorem plant_labels {p : Code s} {j : ℕ} {h : i ≤ height s} {k : j ≤ height s}
    {x y : Word s} {z : Trial s i} {w : Trial s j}
    (eq : plant p h x z = plant p k y w) : i = j := by
  have e := congrArg (fun q => level (queryParts s q).1) eq
  simp only [plant,Equiv.apply_symm_apply,choose_level p z.1 h,choose_level p w.1 k] at e
  exact e

theorem plant_same {p : Code s} {h : i ≤ height s} {x y : Word s} {z w : Trial s i}
    (eq : plant p h x z = plant p h y w) : z = w := by
  have e := (queryParts s).symm.injective eq
  have m : plantedField p z.1 i = plantedField p w.1 i := congrArg Prod.fst e
  have u : aim h x z = aim h y w := congrArg Prod.snd e
  have v := congrArg (params s) m
  rw [field_eq,field_eq] at v
  refine Prod.ext (congrArg (fun t => t.2.2) v) ?_
  funext j
  have k := congrFun u (j.castLE h)
  have hj : (j.castLE h).val < i := j.isLt
  rw [aim,aim,dite_eq_left hj,dite_eq_left hj] at k
  exact k

theorem plant_unique (sim : Simulator) {p : Code s} {h : i ≤ height s} {x y : Word s}
    {z w : Trial s i} (eq : plant p h x z = plant p h y w)
    (hx : isolated h (command sim p) x z) (hy : isolated h (command sim p) y w) : x = y := by
  have same := plant_same eq
  subst w
  have hxy : aim h x z = aim h y z := congrArg Prod.snd ((queryParts s).symm.injective eq)
  obtain ⟨a,ha⟩ := hx.1
  have hits := (plant_valid sim p h a x z).mpr ha
  rw [hxy] at hits
  exact (hx.2 _ ha).symm.trans (hy.2 _ ((plant_valid sim p h a y z).mp hits))

#print axioms plant_valid
#print axioms isolated_answers
#print axioms plant_unique
end
end Adjacent.Hash
