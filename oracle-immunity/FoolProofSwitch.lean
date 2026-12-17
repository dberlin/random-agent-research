module
public import Endpoint

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Test (n : ℕ) := Cube n → Bool
abbrev Fn (n : ℕ) := Cube n → ℚ
abbrev Mask (n q : ℕ) := (Fin n → Fin q) × Cube n

variable {n q k t : ℕ}

def slice (j : Fin q) (r : Mask n q) (x : Cube n) : Cube n :=
  fun i => if r.1 i = j then x i else r.2 i

inductive Tree : ℕ → Test n → Prop where
  | const (t : ℕ) (b : Bool) : Tree t (fun _ => b)
  | query {t : ℕ} (i : Fin n) (g : Bool → Test n) (h : ∀ b, Tree t (g b)) :
    Tree (t+1) (fun x => g (x i) x)

def Cert (k : ℕ) (b : Bool) (f : Test n) := ∀ x, f x = b →
  ∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ y : Cube n, (∀ i ∈ s, y i = x i) → f y = b

theorem Tree.cert {f : Test n} (h : Tree k f) (b : Bool) : Cert k b f := by
  induction h with
  | const t c => intro x hx; exact ⟨∅,by simp,fun _ _ => hx⟩
  | @query t i g _ ih =>
    intro x hx
    obtain ⟨s,hs,he⟩ := ih (x i) x hx
    refine ⟨insert i s,(card_insert_le ..).trans (by omega),fun y hy => ?_⟩
    change g (y i) y = b
    rw [hy i (mem_insert_self ..)]
    exact he y (fun a ha => hy a (mem_insert_of_mem ha))

/-- Advice records the position in the current certificate, the old hidden bit,
the branch taken, and whether the same certificate continues at the next query. -/
abbrev Hint (k : ℕ) := Fin k × Bool × Bool × Bool

def Seq (α : Type) : ℕ → Type
  | 0 => Unit
  | t+1 => α × Seq α t

instance seqFinite {α : Type} [Fintype α] : (t : ℕ) → Fintype (Seq α t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t+1 => by
    letI := seqFinite (α := α) t
    exact inferInstanceAs (Fintype (α × Seq α t))

theorem card_seq (α : Type) [Fintype α] (t : ℕ) : Fintype.card (Seq α t) = Fintype.card α ^ t := by
  induction t with
  | zero => exact (Fintype.card_unit).trans (pow_zero _).symm
  | succ t ih => exact (Fintype.card_prod α (Seq α t)).trans (by rw [ih,pow_succ'])

def put (r : Mask n q) (i : Fin n) (c : Fin q) (a : Bool) : Mask n q :=
  (Function.update r.1 i c, Function.update r.2 i a)

variable (j : Fin q) (f : Test n) (b : Bool) (s : Cube n → Finset (Fin n))

def fits (r : Mask n q) (x : Cube n) := f x = b ∧ ∀ i ∈ s x, r.1 i ≠ j → r.2 i = x i

def first (r : Mask n q) (x : Cube n) := fits j f b s r x ∧
  ∀ y, fits j f b s r y → Fintype.equivFin (Cube n) x ≤ Fintype.equivFin (Cube n) y

def extendsMask (r u : Mask n q) := ∀ i, r.1 i ≠ j → u.1 i = r.1 i ∧ u.2 i = r.2 i

theorem fits.back {r u : Mask n q} {x : Cube n} (h : fits j f b s u x)
    (e : extendsMask j r u) : fits j f b s r x := by
  refine ⟨h.1,fun i hi he => ?_⟩
  obtain ⟨hc,ha⟩ := e i he
  exact ha.symm.trans (h.2 i hi (hc ▸ he : u.1 i ≠ j))

theorem first.unique {r : Mask n q} {x y : Cube n} (hx : first j f b s r x)
    (hy : first j f b s r y) : x = y :=
  (Fintype.equivFin _).injective (le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1))

def bad (t : ℕ) (r : Mask n q) := ¬ Tree t (fun x => f (slice j r x))

theorem bad.step {r : Mask n q} (h : bad j f (t+1) r) {i : Fin n} (hi : r.1 i = j)
    {c : Fin q} (hc : c ≠ j) : ∃ a, bad j f t (put r i c a) := by
  by_contra! h'
  have he : (fun x => f (slice j r x)) = fun x => f (slice j (put r i c (x i)) x) := by
    funext x
    apply congrArg f
    funext l
    by_cases hl : l = i
    · simp [slice,put,hl,hi,hc]
    · simp [slice,put,hl]
  apply h
  rw [he]
  exact .query i (fun a x => f (slice j (put r i c a) x)) (fun a => not_not.mp (h' a))

theorem bad.first {r : Mask n q} (h : bad j f t r)
    (hs : ∀ x, f x = b → ∀ y : Cube n, (∀ i ∈ s x, y i = x i) → f y = b) :
    ∃ x, first j f b s r x ∧ ∃ i ∈ s x, r.1 i = j := by
  classical
  have ne : (univ.filter (fits j f b s r)).Nonempty := by
    by_contra hn
    apply h
    have e : (fun x => f (slice j r x)) = fun _ => !b := by
      funext x
      by_cases he : f (slice j r x) = b
      · exact (hn ⟨slice j r x,mem_filter.mpr ⟨mem_univ _,he,fun i _ hi => by simp [slice,hi]⟩⟩).elim
      · cases b <;> simp_all only [Bool.not_false,Bool.not_true,Bool.not_eq_true,Bool.not_eq_false]
    rw [e]; exact .const ..
  obtain ⟨x,hx,hl⟩ := exists_min_image _ (Fintype.equivFin _) ne
  have hf := (mem_filter.mp hx).2
  refine ⟨x,⟨hf,fun y hy => hl y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩,?_⟩
  by_contra! hn
  apply h
  have e : (fun y => f (slice j r y)) = fun _ => b := by
    funext y
    exact hs x hf.1 _ (fun i hi => by simpa [slice,hn i hi] using hf.2 i hi (hn i hi))
  rw [e]; exact .const ..

/-- The decoder sees a completed restriction. Earlier incompatible certificates
stay incompatible. The first live one is recovered before its queries are undone. -/
def decode (idx : Cube n → Fin k → Option (Fin n)) : (t : ℕ) → Option (Cube n) →
    Mask n q → Seq (Hint k) t → Option (Mask n q × Seq {c : Fin q // c ≠ j} t)
  | 0, _, u, _ => some (u,())
  | t+1, p, u, hints => by
    classical
    let ⟨⟨l,a,v,cont⟩,tail⟩ := (hints : Hint k × Seq (Hint k) t)
    let pick := if h : ∃ x, first j f b s u x then some h.choose else none
    exact do
      let x ← p.or pick
      let i ← idx x l
      if hc : u.1 i ≠ j then
        let (r,colors) ← decode idx t (if cont then some x else none) (put u i (u.1 i) v) tail
        return (put r i j a,(⟨u.1 i,hc⟩,colors))
      else none

variable {j f b s}

theorem encode (hs : ∀ x, f x = b → ∀ y : Cube n, (∀ i ∈ s x, y i = x i) → f y = b)
    (idx : Cube n → Fin k → Option (Fin n))
    (hidx : ∀ x i, i ∈ s x → ∃ l, idx x l = some i)
    (t : ℕ) (p : Option (Cube n)) (r : Mask n q) (h : bad j f t r)
    (hp : ∀ x, p = some x → ∃ i ∈ s x, r.1 i = j) (cs : Seq {c : Fin q // c ≠ j} t) :
    ∃ (u : Mask n q) (hints : Seq (Hint k) t), extendsMask j r u ∧
      (∀ x, p = some x → ∀ i ∈ s x, r.1 i = j → u.1 i ≠ j → u.2 i = x i) ∧
      decode j f b s idx t p u hints = some (r,cs) := by
  classical
  induction t generalizing p r with
  | zero =>
    change Unit at cs
    cases cs
    exact ⟨r,(),fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ he hn => (hn he).elim,rfl⟩
  | succ t ih =>
    obtain ⟨x,hx,i,hi,hij⟩ : ∃ x, (p = some x ∨ (p = none ∧ first j f b s r x)) ∧
        ∃ i ∈ s x, r.1 i = j := by
      cases p with
      | none =>
        obtain ⟨x,hx,he⟩ := bad.first j f b s h hs
        exact ⟨x,Or.inr ⟨rfl,hx⟩,he⟩
      | some x => exact ⟨x,Or.inl rfl,hp x rfl⟩
    change {c : Fin q // c ≠ j} × Seq {c : Fin q // c ≠ j} t at cs
    obtain ⟨c,cs⟩ := cs
    obtain ⟨l,hl⟩ := hidx x i hi
    obtain ⟨v,hv⟩ := bad.step j f h hij c.property
    let r' := put r i c v
    let cont := decide (∃ a ∈ s x, r'.1 a = j)
    let p' := if cont then some x else none
    have hc' : ∀ y, p' = some y → ∃ a ∈ s y, r'.1 a = j := by
      intro y hy
      simp [p',cont] at hy
      rcases hy with ⟨he,rfl⟩
      exact he
    obtain ⟨u,hints,hu,hsat,hdec⟩ := ih p' r' hv hc' cs
    let z := put u i c (x i)
    have hzc : z.1 i = c := by simp [z,put]
    have ext : extendsMask j r z := by
      intro a ha
      have hai : a ≠ i := by rintro rfl; contradiction
      simpa [z,r',put,hai] using hu a (by simp [r',put,hai,ha])
    have sat : ∀ a ∈ s x, r.1 a = j → z.1 a ≠ j → z.2 a = x a := by
      intro a ha hja hn
      by_cases e : a = i
      · simp [e,z,put]
      have h' : r'.1 a = j := by simp [r',put,e,hja]
      have he : p' = some x := ite_eq_left (decide_eq_true ⟨a,ha,h'⟩)
      simpa [z,put,e] using hsat x he a ha h' (by simpa [z,put,e] using hn)
    have pick : p.or (if h : ∃ y, first j f b s z y then some h.choose else none) = some x := by
      rcases hx with he | ⟨he,hm⟩
      · rw [he]; rfl
      have hz : first j f b s z x := by
        refine ⟨⟨hm.1.1,fun a ha hn => ?_⟩,fun y hy => hm.2 _ (fits.back j f b s hy ext)⟩
        by_cases hja : r.1 a = j
        · exact sat a ha hja hn
        exact (ext a hja).2.trans (hm.1.2 a ha hja)
      have hf : ∃ y, first j f b s z y := ⟨x,hz⟩
      rw [he,dite_eq_left hf,first.unique j f b s hf.choose_spec hz]; rfl
    refine ⟨z,((l,r.2 i,v,cont),hints),ext,?_,?_⟩
    · intro y hy
      rcases hx with he | ⟨he,_⟩
      · rw [he] at hy; cases hy; exact sat
      · rw [he] at hy; contradiction
    have undo : put z i c v = u := by
      have hh := hu i (by simp [r',put,c.property])
      simp only [r',put,Function.update_self] at hh
      simp [z,put,← hh.1,← hh.2]
    have orig : put r' i j (r.2 i) = r := by simp [r',put,← hij]
    rw [decode]
    simp only [pick,Option.bind_eq_bind,Option.bind_some,hl,hzc,dite_eq_left c.property,undo]
    unfold p' at hdec
    rw [hdec]
    simp [orig]

def avg {α : Type} [Fintype α] (g : α → ℚ) := (∑ x, g x) / Fintype.card α

section
variable {α β : Type} [Fintype α] [Fintype β]
@[simp] theorem avg_const [Nonempty α] (a : ℚ) : avg (fun _ : α => a) = a := by
  have h : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,h]

theorem avg_mono {g h : α → ℚ} (e : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => e x)) (by positivity)

omit [Fintype β] in
theorem avg_sum (z : Finset β) (g : β → α → ℚ) :
    avg (fun x => ∑ y ∈ z, g y x) = ∑ y ∈ z, avg (g y) := by
  unfold avg; rw [sum_comm,sum_div]

theorem avg_mul (a : ℚ) (g : α → ℚ) : avg (fun x => a*g x) = a * avg g := by
  unfold avg; rw [← mul_sum,mul_div_assoc]

theorem avg_sub (g h : α → ℚ) : avg (fun x => g x - h x) = avg g - avg h := by
  unfold avg; rw [sum_sub_distrib,sub_div]

theorem avg_prod (g : α × β → ℚ) : avg g = avg (fun x => avg (fun y => g (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem avg_comm (g : α → β → ℚ) :
    avg (fun x => avg (g x)) = avg (fun y => avg (fun x => g x y)) := by
  unfold avg
  rw [← sum_div,← sum_div,sum_comm]
  ring
end

open scoped Classical in
theorem switching (j : Fin (16*k+1)) {f : Test n} (hc : Cert k b f) (t : ℕ) :
    avg (fun r : Mask n (16*k+1) => if bad j f t r then 1 else 0) ≤ reserve t := by
  classical
  have h : ∀ x, ∃ s : Finset (Fin n), s.card ≤ k ∧
      (f x = b → ∀ y : Cube n, (∀ i ∈ s, y i = x i) → f y = b) := by
    intro x
    by_cases e : f x = b
    · obtain ⟨s,hs,ht⟩ := hc x e
      exact ⟨s,hs,fun _ => ht⟩
    exact ⟨∅,by simp,fun he => (e he).elim⟩
  choose s hs ht using h
  have hex (x) : ∃ g : Fin k → Option (Fin n), ∀ i ∈ s x, ∃ l, g l = some i := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(s x) ≤ Fintype.card (Fin k) by simpa using hs x)
    let g := fun l => if h : ∃ a, e a = l then some h.choose.val else none
    refine ⟨g,fun i hi => ⟨e ⟨i,hi⟩,?_⟩⟩
    have hh : ∃ a, e a = e ⟨i,hi⟩ := ⟨_,rfl⟩
    unfold g
    rw [dite_eq_left hh,e.injective hh.choose_spec]
  choose idx hidx using hex
  let R := Mask n (16*k+1)
  let B := {r : R // bad j f t r}
  let C := {c : Fin (16*k+1) // c ≠ j}
  have he (a : B × Seq C t) : ∃ z : R × Seq (Hint k) t,
      decode j f b s idx t none z.1 z.2 = some (a.1.val,a.2) := by
    obtain ⟨u,hints,_,_,hd⟩ := encode ht idx hidx t none a.1.val a.1.property (by simp) a.2
    exact ⟨(u,hints),hd⟩
  choose enc henc using he
  have hinj : Function.Injective enc := by
    intro a a' ha
    have eq := henc a
    rw [ha,henc a'] at eq
    have pair := Option.some.inj eq.symm
    have hsnd := congrArg Prod.snd pair
    exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) hsnd
  have hcC : Fintype.card C = 16*k := by
    change Fintype.card {c : Fin (16*k+1) // ¬ c = j} = _
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype_eq]; omega
  have hh := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod,Fintype.card_prod,card_seq,card_seq,hcC,
    show Fintype.card (Hint k) = 8*k by simp [Hint,Fintype.card_prod]; ring] at hh
  change avg (fun r : R => if bad j f t r then 1 else 0) ≤ reserve t
  by_cases hk : k = 0
  · subst k
    have hn (r : R) : ¬ bad j f t r := by
      intro hb
      obtain ⟨x,_,i,hi,_⟩ := bad.first j f b s hb ht
      exact (notMem_empty i) ((card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs x))) ▸ hi)
    simp only [hn,ite_false,avg_const]
    exact (reserve_pos t).le
  have hn := Nat.le_of_mul_le_mul_right (c := (8*k)^t)
    (a := Fintype.card B * 2^t) (b := Fintype.card R)
    (by rw [mul_assoc,← mul_pow,show 2*(8*k) = 16*k by ring]; exact hh) (by positivity)
  have hR : 0 < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  unfold avg reserve
  rw [sum_boole,← Fintype.card_subtype,one_div,inv_pow,div_le_iff₀ hR,
    inv_mul_eq_div,le_div_iff₀ (by positivity : (0:ℚ) < 2^t)]
  exact_mod_cast hn

#print axioms switching
end Oracle.PH.Fool
