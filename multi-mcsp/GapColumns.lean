module

public import CoverArrays

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Classical
variable {n : ℕ}

def batch {X Y : Type} {A : Finset X} (L : Fin A.card ≃ ↥A) (f : X → Y) :=
  (List.ofFn fun i => (L i).val).map f

lemma batch_size {X Y : Type} {A : Finset X} (L : Fin A.card ≃ ↥A) (f : X → Y) :
    (batch L f).length = A.card := by simp only [batch,List.length_map,List.length_ofFn]

private lemma perm {X Y : Type} (A : Finset (Finset X)) (idx : X → ℕ)
    (L : Fin A.card ≃ ↥A) (f : Finset X → Y) :
    List.Perm (batch L f) ((ordered idx A).map f) := by
  have h : (List.ofFn fun i => (L i).val).Nodup :=
    List.nodup_ofFn.mpr fun _ _ e => L.injective (Subtype.ext e)
  have d : (ordered idx A).Nodup := (List.mergeSort_perm A.toList _).nodup_iff.mpr A.nodup_toList
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup h d]
  intro x
  rw [List.mem_ofFn,ordered_mem]
  exact ⟨fun ⟨i,e⟩ => e ▸ (L i).property,fun hx =>
    ⟨L.symm ⟨x,hx⟩,congrArg Subtype.val (L.apply_symm_apply _)⟩⟩

def auxList (n : ℕ) := batch ((auxOrder n).trans (enumerate (aux n)))
  (fun a => printBits (mono a))

def edgeList {E : Finset (Finset (Fin n))} (L : Fin E.card ≃ ↥E) :=
  batch L (fun e => printBits (edge (code n) e))

/-- Auxiliary columns in the reduction's own order, then edges in the
    order supplied by the input incidence matrix. -/
def outputs (E : Finset (Finset (Fin n))) (L : Fin E.card ≃ ↥E) := auxList n ++ edgeList L

theorem permutes (E : Finset (Finset (Fin n))) (L : Fin E.card ≃ ↥E) :
    List.Perm (outputs E L) (columns E) :=
  (perm (aux n) index ((auxOrder n).trans (enumerate (aux n))) (fun a => printBits (mono a))).append
    (perm E Fin.val L (fun e => printBits (edge (code n) e)))

lemma same_check (E : Finset (Finset (Fin n))) (L : Fin E.card ≃ ↥E)
    (s : ℕ) (l : List (Bits (CodeBit n))) :
    verify (outputs E L) s l = true ↔ verify (columns E) s l = true := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,(permutes E L).mem_iff]

end Multi.CoverScan.Gap
