module

public import BitYSourceForms
public import BitYSourceInvoke
public import BitYFlagAccess

@[expose] public section

/-! A normalized coefficient input uses a fixed positive dummy modulus
because neither coefficient formula examines the modulus. It is replaced
by the input modulus in the frame header. -/
namespace BitYSource.Forms
open BitXCode BitYCost
open BitYProbeCount (rowIn)
open BitYFeasible (Small Fast Num Index)
open BitYMetadata (Signed)
open BitYBackend (Rate Cost)
open BitYSetup.Field.Guard (Input input weight count read tree tree_exact)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N Q r n i j k l M : ℕ} {P A B ρ x y z t : T} {bad : ℤ}
  {on : Prop} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}

def seed (n Q r g xs : T) :=
  T.mk (.literal (num 1)) (.mk n (.mk Q (.mk r (.mk g xs))))

structure Fits (N : ℕ) (bad : ℤ) (s : Input) (M : ℕ) : Prop where
  bound : s.N=1 ∧ s.n≤M ∧ s.Q.size≤M ∧ s.r.size≤M ∧ s.xs.length≤M ∧ s.K≤M ∧ s.B≤M
  limit : bad.natAbs.size≤N.size^3+1

theorem room_ge (M : ℕ) : M≤room M := by unfold room; omega

theorem width_bound {s : Input} (ok : Fits N bad s M) (l : Bool) :
    (region N bad l s).Width (room M) := by
  have ⟨one,a,b,c,d,e,h⟩ := ok.bound
  have u : weight s + 2 ≤ 6*M+s.N.size+2 := by unfold weight; omega
  rw [one, show Nat.size 1=1 by decide] at u
  have le : cap l M ≤ room M := by cases l <;> unfold room <;> omega
  refine ⟨b.trans (room_ge M),c.trans (room_ge M),a.trans (room_ge M),?_,?_,ok.limit⟩
  · apply le_trans _ le
    exact (Nat.pow_le_pow_left (by omega : weight s+2≤6*M+3) (width l)).trans (by unfold cap; omega)
  · apply le_trans _ le
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left
      (by omega : weight s+2≤6*M+3) (exp l)) 8).trans (by unfold cap; omega)

theorem make {g : T} (hf : Arrow (RF (n+2+1)) (fun _=>RI) f g)
    (ht : RL (RO RI) xs t) (h : on → Field N Q r f xs bad g t M) :
    ∃ s : Input, s.N=1 ∧ s.Q=Q ∧ s.r=r ∧ s.n=n ∧
      (∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
        (u : Fin 5→BitPrivateTopInput.Params) (v : BitPrivateRecursiveInput.Schedule),
        single rh grh N Q r u v f xs bad = single rh grh N s.Q s.r u v s.f s.xs bad) ∧
      input s= .pair (num 1) (.pair (num n) (.pair (num Q) (.pair (num r) (.pair g t)))) ∧
      (on → Fits N bad s M) := by
  have eq := tree_exact ht
  subst t
  by_cases live : on
  · have z := h live
    let s : Input := ⟨1,n,Q,r,f,g,xs,M,M,by decide,z.lookup,z.bound,z.coord⟩
    exact ⟨s,rfl,rfl,rfl,rfl,fun _ _ _ _=>rfl,rfl,
      fun _=>⟨⟨rfl,z.degree,z.qSize,z.rSize,z.length,le_rfl,le_rfl⟩,z.badSize⟩⟩
  obtain ⟨K,ev⟩ := BitYMetadata.oracle hf
  obtain ⟨L,tape⟩ := BitYFlag.tape_bound xs
  let B := Finset.univ.sup (fun i=>(f i).natAbs.size)
  let s : Input := ⟨1,n,Q,r,f,g,xs,K,B+L,by decide,ev,
    fun i=>(Finset.le_sup (f:=fun i=>(f i).natAbs.size) (Finset.mem_univ i)).trans
      (Nat.le_add_right _ _),fun i=>(tape i).trans (Nat.le_add_left _ _)⟩
  exact ⟨s,rfl,rfl,rfl,rfl,fun _ _ _ _=>rfl,rfl,fun paid=>False.elim (live paid)⟩

end
end BitYSource.Forms
set_option linter.hashCommand false in
#print axioms BitYSource.Forms.make
