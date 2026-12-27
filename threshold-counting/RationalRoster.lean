module

public import SamplingList
public import RationalSupport
public import RationalInput

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

variable {K : Type} [DecidableEq K] {b : K → ℕ} {ε : ℚ}

def blocks (n : ℕ) : List (Block n) :=
  none :: (([false,true].product (List.finRange (n+1))).map some)

lemma block_mem {n : ℕ} (k : Block n) : k ∈ blocks n := by
  rcases k with _ | ⟨c,j⟩
  · simp [blocks]
  · cases c <;> simp [blocks]

def boxes (b : K → ℕ) : List K → List (Box b)
  | [] => [fun _ => none]
  | i :: is => (boxes b is).flatMap fun p => (blocks (b i)).map fun q => Function.update p i q

lemma box_mem (order : Order K) (p : Box b) : p ∈ boxes b order.items := by
  have build (is : List K) : ∃ q ∈ boxes b is, ∀ i ∈ is, q i = p i := by
    induction is with
    | nil => exact ⟨fun _ => none,List.mem_singleton_self _,by simp⟩
    | cons i is ih =>
      obtain ⟨q,hq,e⟩ := ih
      refine ⟨Function.update q i (p i),List.mem_flatMap.mpr ⟨q,hq,
        List.mem_map.mpr ⟨p i,block_mem _,rfl⟩⟩,fun j hj => ?_⟩
      by_cases h : j = i
      · subst j; exact Function.update_self _ _ _
      · rw [Function.update_of_ne h,e j ((List.mem_cons.mp hj).resolve_left h)]
  obtain ⟨q,hq,e⟩ := build order.items
  rwa [← show q = p from funext fun i => e i (order.all i)]

omit [DecidableEq K] in
lemma Order.perm [Fintype K] (order : Order K) : order.items.Perm univ.toList := by
  exact (List.perm_ext_iff_of_nodup order.unique (nodup_toList _)).mpr fun i => by
    simp [order.all i]

variable [Fintype K]

/-- Keep the real error parameter out of the sampler. -/
def panelBias (b : K → ℕ) (ε : ℚ) : ℚ :=
  ε / (8 * Fintype.card (K → Bool) * Fintype.card (Box b) * ∏ i, 16 * ((b i : ℚ) + 2))

lemma panelBias_cast (b : K → ℕ) (ε : ℚ) : (panelBias b ε : ℝ) = accuracy b ε := by
  rw [panelBias,accuracy,allowance]; push_cast; rfl

def raw (p : Box b) (ε : ℚ) :=
  if volume p = 1 then [(⟨0,volume_pos p⟩, (1 : ℚ))]
  else cyclicList (volume_pos p) (∑ i, b i) (panelBias b ε)

lemma raw_weight (he : 0 < ε) (p : Box b) (t : Fin (volume p)) :
    (listWeight (raw p ε) t : ℝ) = panelSampler b ε p t := by
  rw [raw]
  split
  next h =>
    have mass := (cyclic_valid (volume_pos p) (volume_bound p)
      (accuracy_pos (show (0:ℝ) < ε by exact_mod_cast he) b)).2.1
    have eq (u : Fin (volume p)) : u = t := Fin.ext (by omega)
    rw [sum_eq_single t (fun u _ ne => (ne (eq u)).elim) (by simp)] at mass
    change _ = cyclic (volume_pos p) _ _ t
    rw [mass]; simp [listWeight,eq]
  next => rw [cyclicList_weight,panelBias_cast]; rfl

lemma raw_pos (p : Box b) (ε : ℚ) (v : Fin (volume p) × ℚ) (hv : v ∈ raw p ε) :
    0 < v.2 := by
  rw [raw] at hv
  split at hv
  · obtain rfl := List.mem_singleton.mp hv
    exact one_pos
  · exact samplingList_pos (volume_pos p) _ _ v hv

/-- Every occurrence has positive weight. Deduplicate sampled locations
without rescanning the list to compute a mass at each location. -/
def supportIndices (p : Box b) (ε : ℚ) :=
  ((raw p ε).map Prod.fst).dedup

lemma support_iff (he : 0 < ε) (p : Box b) (t : Fin (volume p)) :
    t ∈ supportIndices p ε ↔ panelSampler b ε p t ≠ 0 := by
  rw [← raw_weight he, Ne, Rat.cast_eq_zero]
  rw [supportIndices,List.mem_dedup]
  exact (listWeight_support _ t (raw_pos p ε)).2

def rows (he : 0 < ε) (p : Box b) : List (Tests b ε) :=
  (supportIndices p ε).attach.map fun t => ⟨p,t.val,(support_iff he p t.val).mp t.property⟩

lemma rows_full (he : 0 < ε) (t : Tests b ε) : t ∈ rows he t.1 := by
  rcases t with ⟨p,t,h⟩
  exact List.mem_map.mpr ⟨⟨t,(support_iff he p t).mpr h⟩,List.mem_attach _ _,rfl⟩

def panelRoster (order : Order K) (b : K → ℕ) (he : 0 < ε) : Roster (Tests b ε) :=
  let l := ((boxes b order.items).flatMap (rows he)).dedup
  have full (t : Tests b ε) : t ∈ l := List.mem_dedup.mpr
    (List.mem_flatMap.mpr ⟨t.1,box_mem order _,rows_full he t⟩)
  have ne : l ≠ [] := by
    obtain ⟨t⟩ := panel_nonempty b (show (0:ℝ) < ε by exact_mod_cast he)
    intro e; have h := full t; rw [e] at h; contradiction
  Roster.fromList l ne (List.nodup_dedup _) full

lemma panelRoster_size (order : Order K) (b : K → ℕ) (he : 0 < ε) :
    (panelRoster order b he).items.length ≤
      Fintype.card (Box b) * sampleCount (∑ i, b i) (accuracy b ε) := by
  rw [Roster.length]
  exact panel_size b (by exact_mod_cast he)

end ThresholdCounting.ProductPanel
