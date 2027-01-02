module

public import ChartMiddleCostTable

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress
open ChartGaussian.Inversion

/-- A restricted growth string (read from the right) and the owner of each
of its blocks. An owner is a vertex of the coarser graph. -/
structure Word where
  code : List ℕ
  owner : List ℕ
  deriving DecidableEq

abbrev atN (l : List ℕ) (i : ℕ) := l.getD i 0

def choices (x : ℕ) (w : Word) : List ℕ :=
  w.owner.length :: (List.range w.owner.length).filter fun i => atN w.owner i == x

def grow (x : ℕ) (w : Word) (i : ℕ) : Word :=
  ⟨i :: w.code, if i = w.owner.length then w.owner ++ [x] else w.owner⟩

def words : List ℕ → List Word
  | [] => [⟨[],[]⟩]
  | x :: xs => (words xs).flatMap fun w => (choices x w).map (grow x w)

variable {xs : List ℕ} {w v : Word} {x i : ℕ}

lemma mem_choices : i ∈ choices x w ↔
    i = w.owner.length ∨ i < w.owner.length ∧ atN w.owner i = x := by simp [choices]

lemma mem_words : v ∈ words (x::xs) ↔ ∃ w ∈ words xs, ∃ i ∈ choices x w, grow x w i = v := by
  simp only [words,List.mem_flatMap,List.mem_map]

structure Good (xs : List ℕ) (w : Word) : Prop where
  len : w.code.length = xs.length
  bound : w.owner.length ≤ xs.length
  lt : ∀ i < xs.length, atN w.code i < w.owner.length
  colors : ∀ i < xs.length, atN w.owner (atN w.code i) = atN xs i
  onto : ∀ j < w.owner.length, ∃ i < xs.length, atN w.code i = j

lemma get_tail (x : ℕ) (xs : List ℕ) (i : ℕ) : atN (x::xs) (i+1) = atN xs i := by
  simp [atN,List.getD]

lemma get_head (x : ℕ) (xs : List ℕ) : atN (x::xs) 0 = x := by simp [atN,List.getD]

lemma get_append (h : i < xs.length) : atN (xs ++ [x]) i = atN xs i := by
  simp [atN,List.getD,List.getElem?_append_left h]

lemma get_last (xs : List ℕ) (x : ℕ) : atN (xs ++ [x]) xs.length = x := by
  simp [atN,List.getD]

lemma good (h : w ∈ words xs) : Good xs w := by
  induction xs generalizing w with
  | nil => simp [words] at h; subst w; constructor <;> simp
  | cons x xs ih =>
    obtain ⟨u,hu,j,hj,rfl⟩ := mem_words.mp h
    have g := ih hu
    have ha : u.owner.length ≤ (grow x u j).owner.length := by
      simp only [grow]; split <;> simp
    have ht : j < (grow x u j).owner.length ∧ atN (grow x u j).owner j = x := by
      rcases mem_choices.mp hj with rfl|⟨h₁,h₂⟩
      · simp [grow]
      · simp only [grow,ite_eq_right h₁.ne]; exact ⟨h₁,h₂⟩
    refine ⟨by simp [grow,g.len],?_,?_,?_,?_⟩
    · have := g.bound; simp only [grow,List.length_cons]; split <;> simp <;> omega
    · rintro (_|i) hi
      · simpa only [grow,get_head] using ht.1
      · exact lt_of_lt_of_le (g.lt i (Nat.succ_lt_succ_iff.mp hi)) ha
    · rintro (_|i) hi
      · simpa only [grow,get_head] using ht.2
      · have hi' := Nat.succ_lt_succ_iff.mp hi
        simp only [grow,get_tail]; split
        · rw [get_append (g.lt i hi'),g.colors i hi']
        · exact g.colors i hi'
    · intro t ht
      by_cases hh : t < u.owner.length
      · obtain ⟨i,hi,hi'⟩ := g.onto t hh
        exact ⟨i+1,Nat.succ_lt_succ hi,hi'⟩
      · refine ⟨0,Nat.zero_lt_succ _,?_⟩
        simp only [grow,get_head] at ht ⊢; split at ht
        · simp at ht; omega
        · exact (hh ht).elim

/-- The kernel condition ignores the numbering of blocks. -/
def Kernel (n : ℕ) (a b : ℕ → ℕ) : Prop :=
  ∀ i < n, ∀ j < n, a i = a j ↔ b i = b j

lemma unique (hw : w ∈ words xs) (hv : v ∈ words xs)
    (h : Kernel xs.length (atN w.code) (atN v.code)) : w = v := by
  induction xs generalizing w v with
  | nil => simp [words] at hw hv; exact hw.trans hv.symm
  | cons x xs ih =>
    obtain ⟨u,hu,i,hi,rfl⟩ := mem_words.mp hw
    obtain ⟨z,hz,j,hj,rfl⟩ := mem_words.mp hv
    have hz' : u = z := ih hu hz fun a ha b hb =>
      h (a+1) (Nat.succ_lt_succ ha) (b+1) (Nat.succ_lt_succ hb)
    subst z
    have he (a) (ha : a < xs.length) : i = atN u.code a ↔ j = atN u.code a :=
      h 0 (Nat.zero_lt_succ _) (a+1) (Nat.succ_lt_succ ha)
    suffices i = j by rw [this]
    rcases mem_choices.mp hi with rfl|⟨hi,_⟩
    · rcases mem_choices.mp hj with rfl|⟨hj,_⟩
      · rfl
      obtain ⟨a,ha,rfl⟩ := (good hu).onto j hj
      exact (he a ha).mpr rfl
    obtain ⟨a,ha,rfl⟩ := (good hu).onto i hi
    exact ((he a ha).mp rfl).symm

lemma nodup (xs : List ℕ) : (words xs).Nodup := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    rw [words,List.nodup_flatMap]
    constructor
    · intro w _
      have hn : (choices x w).Nodup := by
        simp [choices,List.nodup_range.filter]
      exact hn.map fun _ _ he => (List.cons.inj (congrArg Word.code he)).1
    · refine ih.imp_of_mem ?_
      intro a b ha hb hne u hu hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,he⟩ := List.mem_map.mp hv
      have hh : b.code = a.code := (List.cons.inj (congrArg Word.code he)).2
      exact hne (unique ha hb (by rw [hh]; exact fun _ _ _ _ => Iff.rfl))

lemma complete (xs : List ℕ) (a : ℕ → ℕ)
    (h : ∀ i < xs.length, ∀ j < xs.length, a i = a j → atN xs i = atN xs j) :
    ∃ w ∈ words xs, Kernel xs.length (atN w.code) a := by
  induction xs generalizing a with
  | nil => exact ⟨⟨[],[]⟩,by simp [words],by simp [Kernel]⟩
  | cons x xs ih =>
    obtain ⟨w,hw,hk⟩ := ih (fun i => a (i+1)) (fun i hi j hj =>
      h (i+1) (Nat.succ_lt_succ hi) (j+1) (Nat.succ_lt_succ hj))
    have hex : ∃ t ∈ choices x w, ∀ i < xs.length, t = atN w.code i ↔ a 0 = a (i+1) := by
      by_cases hh : ∃ j < xs.length, a 0 = a (j+1)
      · obtain ⟨j,hj,hz⟩ := hh
        refine ⟨atN w.code j,mem_choices.mpr (.inr ⟨(good hw).lt j hj,?_⟩),?_⟩
        · exact ((good hw).colors j hj).trans (h (j+1) (Nat.succ_lt_succ hj) 0 (Nat.zero_lt_succ _) hz.symm)
        · intro i hi; rw [hz]; exact hk j hj i hi
      · refine ⟨w.owner.length,mem_choices.mpr (.inl rfl),fun i hi => iff_of_false
          ((good hw).lt i hi).ne' (fun e => hh ⟨i,hi,e⟩)⟩
    obtain ⟨t,ht,he⟩ := hex
    refine ⟨_,mem_words.mpr ⟨w,hw,t,ht,rfl⟩,?_⟩
    rintro (_|i) hi (_|j) hj
    · simp
    · exact he j (Nat.succ_lt_succ_iff.mp hj)
    · exact (eq_comm.trans (he i (Nat.succ_lt_succ_iff.mp hi))).trans eq_comm
    · exact hk i (Nat.succ_lt_succ_iff.mp hi) j (Nat.succ_lt_succ_iff.mp hj)

end SphericalCovering.ChartMiddle.Cost.Compress
