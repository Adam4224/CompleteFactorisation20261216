module

public import BitYPublicGoCore

@[expose] public section

/-! Public continuation under the exact same-value and same-suffix
logical relation as the surrounding generated cursor. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Go
open LateAuxiliaryOrderedPivot (Draw)
open BitPublicPaidPivot (fields)
open BitPublicPivotDebit (needed)
open BitAuxiliaryNumberSchedule (mount)
open Fields (RDraw RForms RBads)
open BitAuxiliaryPaidTrial (trial)
open BitYSparseMount (data)
open BitYSparseMount (represents)
variable {A : ℕ → Type} {k N m : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {xs : List Draw} {forms : Fin xs.length → FieldIncidences.Form (m+2)}
  {bad : Fin xs.length → ℤ} {log : Returned (LatePrivateCutoffs.raw k N)}
  {run x F B v g ρ : T} {bits : List Bool}

abbrev ContinueR (s : ℕ) (R : Rel (A N)) :=
  Arrow (RResponse N s) fun _ => RInput R
abbrev Rule {A : ℕ → Type} (R : ∀ N, Rel (A N)) :=
  Arrow RN fun {k} => Arrow RN fun {N} => Arrow RN fun {m} =>
  Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
  Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ =>
  Arrow (RL RDraw) fun xs => Arrow (RForms xs.length m) fun _ =>
  Arrow (RBads xs.length) fun _ =>
  Arrow (RRows (LatePrivateCutoffs.raw k N)) fun _ =>
  Arrow (ContinueR (A:=A) (N:=N) xs.length (R N)) fun _ => RInput (R N)

theorem realizes {A : ℕ → Type} (R : ∀ N, Rel (A N))
    (htrial : ∀ ρ, Realizes Mounted.TrialRule trial run ρ) (ρ : T) :
    Realizes (Rule R) (@read A) (code run) ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  intro xs x rx
  apply Realizes.lam
  intro forms F rf
  apply Realizes.lam
  intro bad B rb
  apply Realizes.lam
  intro log v rv
  apply Realizes.lam
  intro finish g hg
  apply Realizes.lam
  intro bits t ht
  obtain rfl := input_eq ht
  obtain ⟨_,ev,_,y,rfl,rfl,ry⟩ := select_value (k:=k) (N:=N) htrial rx rf rb rv rh grh bits g ρ
  let out := paid k N m rh grh xs forms bad log bits
  let e := frame (.pair (num out.1) y) post (cap run k N m x F B v g bits ρ)
  have arg : Within .arg e (.pair (num out.1) y) 2 := .arg
  unfold read SmallFactorStreamedTrials.thenRead BitAuxiliaryPaidDrive.cursor
  cases eq : (paid k N m rh grh xs forms bad log bits).2 with
  | none =>
    rw [eq] at ry
    change y=.nil at ry
    subst y
    exact ⟨_,Eval.app .lam ev (arg.right.no (b:=.app (.app (index 2)
      (.fst (.fst (.snd .arg)))) (.snd (.fst (.snd .arg)))) Within.literal).value,rfl⟩
  | some got =>
    obtain ⟨o,s⟩ := got
    rw [eq] at ry
    obtain ⟨_,rfl,u,w,rfl,ru,rw⟩ := ry
    obtain ⟨f,hf,r⟩ := hg o u ru
    obtain ⟨z,hz,q⟩ := r s w rw
    have p := indexed 2 (ρ:=frame (.pair (num out.1) (yes u w)) post
      (cap run k N m x F B v g bits ρ)) (x:=g) rfl
    have c := hf.run p.value arg.right.left.left.value
    exact ⟨_,Eval.app .lam ev (Eval.yes arg.right.value (hz.run c arg.right.left.right.value)),q⟩

end Go
end BitYPublic
#print axioms BitYPublic.Go.realizes
