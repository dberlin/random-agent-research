module

public import RankHamming
public import RankOutputInterpolation

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart

variable {k : ℕ} {F X : Type*} [Field F] [Fintype X]

abbrev Tensor (k : ℕ) (X F : Type*) := (Axis k → X) → F
abbrev Box (k : ℕ) (X : Type*) := Axis k → Set X

def clip (S : Set X) (v : X → F) (x : X) := if x ∈ S then v x else 0

def slice (i : Fin k) (T : Tensor k X F) (v : X → F) (x : Axis k → X) :=
  ∑ y, T (Function.update x (some i) y) * v y

def Light (B : Box k X) : List (Fin k) → Tensor k X F → ℕ → Prop
  | [], T, n => ∃ P : Finset X, P.card ≤ n ∧ ∀ a ∈ B none, a ∉ P → T (fun _ => a) = 0
  | i :: t, T, n => ∃ (b m : ℕ) (L : (X → F) →ₗ[F] Fin b → F), b + m ≤ n ∧
      ∀ v, L v = 0 → Light B t (slice i T (clip (B (some i)) v)) m

variable {B : Box k X} {T U : Tensor k X F} {n m : ℕ} {t : List (Fin k)}

namespace Light

theorem mono (h : Light B t T n) (le : n ≤ m) : Light B t T m := by
  cases t with
  | nil => obtain ⟨P,c,e⟩ := h; exact ⟨P,c.trans le,e⟩
  | cons i t => obtain ⟨b,d,L,c,e⟩ := h; exact ⟨b,d,L,c.trans le,e⟩

theorem zero (B : Box k X) (t : List (Fin k)) : Light B t (0 : Tensor k X F) 0 := by
  induction t with
  | nil => exact ⟨∅,le_rfl,fun _ _ _ => rfl⟩
  | cons i t ih =>
    refine ⟨0,0,0,le_rfl,fun v _ => ?_⟩
    rwa [show slice i (0 : Tensor k X F) (clip (B (some i)) v) = 0 by ext; simp [slice]]

theorem add (h : Light B t T n) (g : Light B t U m) : Light B t (T+U) (n+m) := by
  induction t generalizing T U n m with
  | nil =>
    obtain ⟨P,hp,p⟩ := h
    obtain ⟨Q,hq,q⟩ := g
    refine ⟨P ∪ Q,(card_union_le _ _).trans (Nat.add_le_add hp hq),fun a ha hn => ?_⟩
    rw [Pi.add_apply,p a ha (fun e => hn (mem_union_left _ e)),
      q a ha (fun e => hn (mem_union_right _ e)),zero_add]
  | cons i t ih =>
    obtain ⟨b,d,L,c,l⟩ := h
    obtain ⟨a,e,M,f,r⟩ := g
    let N : (X → F) →ₗ[F] Fin (b+a) → F :=
      { toFun := fun v => Fin.append (L v) (M v)
        map_add' := by intros; ext j; cases j using Fin.addCases <;> simp
        map_smul' := by intros; ext j; cases j using Fin.addCases <;> simp }
    refine ⟨b+a,d+e,N,by omega,fun v hv => ?_⟩
    have hl : L v = 0 := by ext j; simpa [N] using congrFun hv (Fin.castAdd a j)
    have hr : M v = 0 := by ext j; simpa [N] using congrFun hv (Fin.natAdd b j)
    have eq (w : X → F) : slice i (T+U) w = slice i T w + slice i U w := by
      ext; simp [slice,add_mul,sum_add_distrib]
    rw [eq]; exact ih (l _ hl) (r _ hr)

theorem sum {Y : Type*} (s : Finset Y) (f : Y → Tensor k X F)
    (h : ∀ y, Light B t (f y) n) : Light B t (∑ y ∈ s, f y) (s.card * n) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,card_empty,zero_mul]; exact zero _ _
  | insert y s hy ih =>
    rw [sum_insert hy,card_insert_of_notMem hy,add_mul,one_mul,add_comm (s.card*n)]
    exact (h y).add ih

theorem scale (h : Light B t T n) (c : F) : Light B t (c • T) n := by
  induction t generalizing T n with
  | nil =>
    obtain ⟨P,hp,p⟩ := h
    exact ⟨P,hp,fun a ha hn => by rw [Pi.smul_apply,p a ha hn,smul_zero]⟩
  | cons i t ih =>
    obtain ⟨b,d,L,hb,l⟩ := h
    refine ⟨b,d,L,hb,fun v hv => ?_⟩
    have eq (w : X → F) : slice i (c • T) w = c • slice i T w := by
      ext; simp [slice,mul_sum,mul_assoc]
    rw [eq]; exact ih (l _ hv)

theorem restrict {A : Box k X} (h : Light A t T n) (sub : ∀ i, B i ⊆ A i) : Light B t T n := by
  induction t generalizing T n with
  | nil =>
    obtain ⟨P,hp,p⟩ := h
    exact ⟨P,hp,fun a ha => p a (sub _ ha)⟩
  | cons i t ih =>
    obtain ⟨b,d,L,hb,l⟩ := h
    let M : (X → F) →ₗ[F] X → F :=
      { toFun := clip (B (some i))
        map_add' := by intros; ext; simp [clip]; split <;> simp
        map_smul' := by intros; ext; simp [clip] }
    refine ⟨b,d,L.comp M,hb,fun v hv => ?_⟩
    have e : clip (A (some i)) (M v) = clip (B (some i)) v := by
      ext x
      by_cases hx : x ∈ B (some i)
      · simp [M,clip,hx,sub _ hx]
      · simp [M,clip,hx]
    rw [← e]; exact ih (l _ hv)

end Light
end PartitionRank.Release
end
