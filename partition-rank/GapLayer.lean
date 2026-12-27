module

public import GapExchange
public import GapFilters

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {D : Type} [DecidableEq D] [Fintype D] {K : Type*} [Field K]
    {t : ℕ} {L : Finset D} {w : Finset D → K}

private theorem mixed (h : Vanish t w) (a b : Finset D) (lt : a.card + b.card < t) :
    ∑ s, (if a ⊆ s ∧ Disjoint b s then w s else 0) = 0 := by
  induction b using Finset.induction_on generalizing a with
  | empty => simpa [moment] using h a (by simpa using lt)
  | @insert x b hx ih =>
    rw [card_insert_of_notMem hx] at lt
    have eq := congrArg₂ (· - ·) (ih a (by omega))
      (ih (insert x a) (by have := card_insert_le x a; omega))
    rw [← sum_sub_distrib,sub_zero] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro s _
    simp only [disjoint_insert_left,insert_subset_iff]
    split_ifs <;> simp_all

private theorem short (h : Layer L t w) (v : Vanish t w) (lt : L.card < 2*t) : w = 0 := by
  funext s
  by_contra ne
  obtain ⟨sub,sz⟩ := h s ne
  have eq := mixed v ∅ (L \ s) (by rw [card_sdiff_of_subset sub]; simp; omega)
  rw [sum_eq_single s] at eq
  · exact ne (by simpa [disjoint_sdiff_self_left] using eq)
  · intro u _ hu
    split_ifs with e
    · by_contra nz
      obtain ⟨sub',sz'⟩ := h u nz
      have us : u ⊆ s := by
        intro x hx
        by_contra no
        exact disjoint_left.mp e.2 (mem_sdiff.mpr ⟨sub' hx,no⟩) hx
      exact hu (eq_of_subset_of_card_le us (by omega))
    · rfl
  · simp

omit [Fintype D] in
def generators (K : Type*) [Field K] (L : Finset D) (t : ℕ) :=
  {w : Finset D → K | ∃ T ⊆ L, Exchange T t w}

omit [Fintype D] in
def pack (K : Type*) [Field K] (L : Finset D) (t : ℕ) :=
  Submodule.span K (generators K L t)

private theorem valid (h : w ∈ pack K L t) : Layer L t w ∧ Vanish t w := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T,hT,hf⟩ := hf
    exact ⟨fun s hs => ⟨(hf.layer s hs).1.trans hT,(hf.layer s hs).2⟩,hf.vanish⟩
  | zero => exact ⟨fun s hs => (hs rfl).elim,fun a _ => by simp [moment]⟩
  | add u v _ _ hu hv =>
    refine ⟨fun s hs => ?_,fun a ha => ?_⟩
    · by_cases z : u s = 0
      · exact hv.1 s (by simpa [z] using hs)
      · exact hu.1 s z
    · have eq := congrArg₂ (· + ·) (hu.2 a ha) (hv.2 a ha)
      simp only [moment,← sum_add_distrib,add_zero] at eq
      unfold moment
      refine Eq.trans (sum_congr rfl ?_) eq
      intro s _; split <;> simp
  | smul r u _ hu =>
    refine ⟨fun s hs => hu.1 s (right_ne_zero_of_mul hs),fun a ha => ?_⟩
    have eq := congrArg (r * ·) (hu.2 a ha)
    simpa [moment,mul_sum,mul_ite] using eq

omit [Fintype D] in
private theorem lift_slice {x : D} (hx : x ∉ L) (le : 2*t < L.card)
    (h : w ∈ pack K L t) : ∃ v ∈ pack K (insert x L) (t+1), slice x v = w := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T,hT,hf⟩ := hf
    have no : ¬ L ⊆ T := fun sub => (hf.size.trans_lt le).not_ge (card_le_card sub)
    obtain ⟨y,hy,hyt⟩ := not_subset.mp no
    have ne : x ≠ y := fun e => hx (e.symm ▸ hy)
    refine ⟨put x f - put y f,Submodule.subset_span ⟨_,insert_subset_insert _
      (insert_subset hy hT),hf.pair (notMem_mono hT hx) hyt ne⟩,?_⟩
    funext s
    by_cases e : x ∈ s
    · have z : f s = 0 := by by_contra nz; exact hx (hT ((hf.layer _ nz).1 e))
      simp [slice,e,z]
    have z : f ((insert x s).erase y) = 0 := by
      by_contra nz
      exact hx (hT ((hf.layer _ nz).1 (mem_erase.mpr ⟨ne,mem_insert_self ..⟩)))
    simp [slice,e,put,z]
  | zero => exact ⟨0,Submodule.zero_mem _,by ext; simp [slice]⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,rfl⟩ := hu
    obtain ⟨b,hb,rfl⟩ := hv
    exact ⟨a+b,Submodule.add_mem _ ha hb,by ext; simp [slice]; split <;> simp⟩
  | smul r u _ hu =>
    obtain ⟨a,ha,rfl⟩ := hu
    exact ⟨r • a,Submodule.smul_mem _ _ ha,by ext; simp [slice,mul_ite]⟩

/-- Upper marginals alone suffice. Their vanishing generates all mixed marginals. -/
theorem exchange_span (h : Layer L t w) (v : Vanish t w) : w ∈ pack K L t := by
  induction L using Finset.induction_on generalizing t w with
  | empty =>
    cases t with
    | zero =>
      have e : w = w ∅ • (fun s : Finset D => if s = ∅ then (1:K) else 0) := by
        funext s; by_cases z : s = ∅
        · simp [z]
        · have : w s = 0 := by by_contra nz; exact z (card_eq_zero.mp (h _ nz).2)
          simp [z,this]
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,Subset.rfl,Exchange.empty⟩)
    | succ t => rw [short h v (by simp)]; exact Submodule.zero_mem _
  | @insert x L hx ih =>
    have mono : pack K L t ≤ pack K (insert x L) t := Submodule.span_mono (by
      rintro f ⟨T,sub,hT⟩; exact ⟨T,sub.trans (subset_insert ..),hT⟩)
    cases t with
    | zero =>
      apply mono; apply ih _ v
      intro s hs
      have sz := (h s hs).2
      exact ⟨by rw [card_eq_zero.mp sz]; simp,sz⟩
    | succ t =>
      by_cases lt : (insert x L).card < 2*(t+1)
      · rw [short h v lt]; exact Submodule.zero_mem _
      have hl : Layer L t (slice x w) := by
        intro s hs
        unfold slice at hs
        split_ifs at hs with e
        · contradiction
        obtain ⟨sub,sz⟩ := h _ hs
        rw [card_insert_of_notMem e] at sz
        exact ⟨fun i hi => (mem_insert.mp (sub (mem_insert_of_mem hi))).resolve_left
          (fun eq => e (eq ▸ hi)),by omega⟩
      have hv : Vanish t (slice x w) := by
        intro a ha
        by_cases e : x ∈ a
        · apply sum_eq_zero; intro s _; split_ifs with sub
          · simp [slice,sub e]
          · rfl
        rw [moment_slice _ _ _ e,v _ (by rw [card_insert_of_notMem e]; omega)]
      obtain ⟨z,hz,eq⟩ := lift_slice hx (by rw [card_insert_of_notMem hx] at lt; omega) (ih hl hv)
      have rest : Layer L (t+1) (w-z) := by
        intro s hs
        have e : x ∉ s := by
          intro xs
          have he := congrFun eq (s.erase x)
          apply hs; simpa [slice,insert_erase xs,sub_eq_zero,eq_comm] using he
        have sub : s ⊆ insert x L ∧ s.card = t+1 := by
          by_cases no : w s = 0
          · exact (valid hz).1 _ (by simpa [no] using hs)
          · exact h _ no
        exact ⟨fun i hi => (mem_insert.mp (sub.1 hi)).resolve_left (fun eq => e (eq ▸ hi)),sub.2⟩
      have van : Vanish (t+1) (w-z) := by
        intro a ha
        have e := congrArg₂ (· - ·) (v a ha) ((valid hz).2 a ha)
        simp only [moment,← sum_sub_distrib,sub_zero] at e
        unfold moment
        refine Eq.trans (sum_congr rfl ?_) e
        intro s _; split <;> simp
      simpa using Submodule.add_mem _ (mono (ih rest van)) hz

end PureWords.Gap
end
