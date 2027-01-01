module

public import PromiseTotalReset

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I K : Type} {J : I → Type}

def unpack (x : Cube (Sigma J)) (i : I) (j : J i) := x ⟨i,j⟩

def packed [Fintype I] (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) : Promise (Cube (Sigma J)) :=
  fun x => composition f g (unpack x)

variable [Fintype I] [∀ i, Fintype (J i)]

theorem packed_degree (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) :
    bdeg (packed f g) = degree (blocks J) (composition f g) := by
  apply le_antisymm
  · obtain ⟨p,d,u,l⟩ := optimal (blocks J) (composition f g)
    have h := d.subst (unpack (J:=J)) (y:=(ordinary (Sigma J)).coord) (a:=1)
      (fun j => Deg.var (x:=(ordinary (Sigma J)).coord) j)
    rw [mul_one] at h
    exact minimum (p:=fun x => p (unpack x)) ⟨h,fun x => u _,fun x b e => l _ b e⟩
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) (packed f g)
  let pack (x : Blocks J) (j : Sigma J) := x j.1 j.2
  have h := d.subst pack (y:=(blocks J).coord) (a:=1) (fun j => Deg.var (x:=(blocks J).coord) j)
  rw [mul_one] at h
  exact minimum (p:=fun x => p (pack x)) ⟨h,fun x => u _,fun x b e => l (pack x) b e⟩

variable [Fintype K]

theorem permute (e : K ≃ I) (F : Promise (Cube K)) (f : Promise (Cube I))
    (comm : ∀ x, F (x ∘ e) = f x) : bdeg F = bdeg f := by
  apply le_antisymm
  · obtain ⟨p,d,u,l⟩ := optimal (ordinary I) f
    have h := d.subst (fun x : Cube K => x ∘ e.symm) (y:=(ordinary K).coord) (a:=1)
      (fun i => Deg.var (x:=(ordinary K).coord) (e.symm i))
    rw [mul_one] at h
    refine minimum (p:=fun x => p (x ∘ e.symm)) ⟨h,fun x => u _,?_⟩
    intro x b hx
    apply l _ b
    rw [← comm,Function.comp_assoc,e.symm_comp_self,Function.comp_id,hx]
  obtain ⟨p,d,u,l⟩ := optimal (ordinary K) F
  have h := d.subst (fun x : Cube I => x ∘ e) (y:=(ordinary I).coord) (a:=1)
    (fun i => Deg.var (x:=(ordinary I).coord) (e i))
  rw [mul_one] at h
  exact minimum (p:=fun x => p (x ∘ e)) ⟨h,fun x => u _,fun x b hx => l _ b ((comm x).trans hx)⟩

end PartialComposition.ParityReset
