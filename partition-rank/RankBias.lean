module

public import RankPartial
public import RankKernelCount

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart

variable {k : ℕ} {F X : Type*} [Field F] [Fintype X]

abbrev Inputs (k : ℕ) (X F : Type*) := Fin k → X → F

def restrictTo (B : Box k X) (v : Inputs k X F) : Inputs k X F := fun i => clip (B (some i)) (v i)

def vanish (B : Box k X) (s : Finset (Fin k)) (T : Tensor k X F) (v : Inputs k X F) :=
  ∀ a ∈ B none, part s T (restrictTo B v) (fun _ => a) = 0

theorem commute {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s)
    (T : Tensor k X F) (z : Inputs k X F) (v : X → F) :
    part s (slice i T v) z = slice i (part s T z) v := by
  funext x
  simp only [part,slice,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro w _
  have eq : Function.update (fill s x w) (some i) b = fill s (Function.update x (some i) b) w := by
    funext j
    cases j with
    | none => simp [fill]
    | some j => by_cases e : j = i <;> simp [fill,e,hi]
  rw [eq]; ring

theorem swap_vanish (B : Box k X) {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s)
    (T : Tensor k X F) (z : Inputs k X F) (v : X → F) :
    vanish B (insert i s) T (Function.update z i v) ↔
      vanish B s (slice i T (clip (B (some i)) v)) z := by
  have e : part s T (restrictTo B (Function.update z i v)) = part s T (restrictTo B z) := by
    apply part_congr
    intro j hj
    simp [restrictTo,show j ≠ i by rintro rfl; contradiction]
  unfold vanish
  rw [insert_part hi,e,commute hi]
  simp [restrictTo]

variable [Fintype F]

def hits (B : Box k X) (s : Finset (Fin k)) (T : Tensor k X F) :=
  ∑ z, if vanish B s T z then 1 else (0:ℕ)

theorem exchange (B : Box k X) {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s)
    (T : Tensor k X F) :
    ∑ v : X → F, hits B s (slice i T (clip (B (some i)) v)) =
      Fintype.card (X → F) * hits B (insert i s) T := by
  let f (p : (X → F) × Inputs k X F) := (p.2 i,Function.update p.2 i p.1)
  have inv : Function.Involutive f := by rintro ⟨v,z⟩; simp [f]
  let e : Equiv.Perm ((X → F) × Inputs k X F) := ⟨f,f,inv,inv⟩
  have h := Equiv.sum_comp e (fun p => if vanish B (insert i s) T p.2 then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  change (∑ v, ∑ z, if vanish B (insert i s) T (Function.update z i v) then 1 else (0:ℕ)) =
    ∑ _v : X → F, hits B (insert i s) T at h
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  simpa only [swap_vanish B hi,hits] using h

theorem boost (B : Box k X) {i : Fin k} {s : Finset (Fin k)} (hi : i ∉ s)
    (T : Tensor k X F) (P : (X → F) → Prop) [DecidablePred P] (b m n : ℕ)
    (le : b + m ≤ n) (cap : Fintype.card (X → F) ≤ Fintype.card F ^ b * Fintype.card {v // P v})
    (est : ∀ v, P v → Fintype.card (Inputs k X F) ≤
      Fintype.card F ^ m * hits B s (slice i T (clip (B (some i)) v))) :
    Fintype.card (Inputs k X F) ≤ Fintype.card F ^ n * hits B (insert i s) T := by
  have upper : Fintype.card {v // P v} * Fintype.card (Inputs k X F) ≤
      Fintype.card F ^ m * (Fintype.card (X → F) * hits B (insert i s) T) := by
    rw [← exchange B hi,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (filter_subset P univ))
    calc
      _ = ∑ _v ∈ univ.filter P, Fintype.card (Inputs k X F) := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_subtype]
      _ ≤ _ := sum_le_sum fun v hv => est _ (mem_filter.mp hv).2
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X → F))
  apply le_trans (Nat.mul_le_mul_right _ cap)
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ upper)
  rw [← mul_assoc,← pow_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos le))

theorem first (B : Box k X) (i : Fin k) (T : Tensor k X F) (n : ℕ) (h : Light B [i] T n) :
    Fintype.card (Inputs k X F) ≤ Fintype.card F ^ (2*n) * hits B {i} T := by
  obtain ⟨b,m,L,le,good⟩ := h
  let G : (X → F) →ₗ[F] X → F :=
    { toFun := fun v => clip (B none) (fun a => slice i T (clip (B (some i)) v) (fun _ => a))
      map_add' := by
        intro u v; ext a
        have e : clip (B (some i)) (u+v) = clip (B (some i)) u + clip (B (some i)) v := by
          ext x; by_cases hx : x ∈ B (some i) <;> simp [clip,hx]
        rw [e]; by_cases ha : a ∈ B none <;> simp [clip,ha,slice,mul_add,sum_add_distrib]
      map_smul' := by
        intro c v; ext a
        have e : clip (B (some i)) (c • v) = c • clip (B (some i)) v := by ext; simp [clip]
        rw [e]; by_cases ha : a ∈ B none <;> simp [clip,ha,slice,mul_sum,mul_left_comm] }
  have cap (v) (hv : L v = 0) : (univ.filter fun a => G v a ≠ 0).card ≤ m := by
    obtain ⟨P,hp,p⟩ := good v hv
    refine (card_le_card ?_).trans hp
    intro a ha
    by_contra hn
    apply (mem_filter.mp ha).2
    by_cases e : a ∈ B none
    · simp only [G,LinearMap.coe_mk,AddHom.coe_mk,clip,e,↓reduceIte]; exact p a e hn
    · simp [G,clip,e]
  have ker := sparse_kernel L G cap
  refine boost B (notMem_empty i) T (fun v => G v = 0) _ 0 _ (by omega) ker ?_
  intro v hv
  have ok (z : Inputs k X F) : vanish B ∅ (slice i T (clip (B (some i)) v)) z := by
    intro a ha; rw [part_empty]
    simpa only [G,LinearMap.coe_mk,AddHom.coe_mk,clip,ha,↓reduceIte,Pi.zero_apply] using
      congrFun hv a
  simp [hits,ok]

theorem Light.bias (B : Box k X) (t : List (Fin k)) (T : Tensor k X F) (n : ℕ)
    (h : Light B t T n) (nd : t.Nodup) (ne : t ≠ []) :
    Fintype.card (Inputs k X F) ≤ Fintype.card F ^ (2*n) * hits B t.toFinset T := by
  induction t generalizing T n with
  | nil => contradiction
  | cons i t ih =>
    by_cases e : t = []
    · subst t; simpa using first B i T n h
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨b,m,L,le,good⟩ := h
    have c := kernel_count L
    rw [Fintype.card_fun (α := Fin b),Fintype.card_fin] at c
    rw [List.toFinset_cons]
    exact boost B (by simpa using hi : i ∉ t.toFinset) T (fun v => L v = 0) b (2*m) _
      (by omega) c (fun v hv => ih _ _ (good v hv) nd e)

end PartitionRank.Release
end
