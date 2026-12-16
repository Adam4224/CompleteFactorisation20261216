module

public import BitYFlagSource
public import BitYPublicLookups
public import BitYArithmeticEuclid

@[expose] public section

/-! Extract the actual auxiliary draws in order from the probe lookup
closure. Each reached draw is requested exactly once. -/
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

open BitYFlag (RData RTape AuxCalls)
open BitYProbeCount (RNumbers access FinCalls)
open BitYFamily (I Lookups)
open BitPublicPivotCursor (draws auxSlot)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateUniformOpenedProbes (trip)
open NativeLateMainJointLaw (Tape)
open Fields (RDraw RBads)

def drawBody : T :=
  let addr := T.fst (.snd .arg)
  let lookup := T.snd (.snd .arg)
  let next := T.mk (.app predCode (.fst .arg)) (.mk (.app succCode addr) lookup)
  let pack := T.mk (.fst (.fst .arg)) (.mk (.snd (.fst .arg)) (.fst (.snd .arg)))
  .branch (.fst .arg) (.literal .nil)
    (.mk (.app (.lam pack) (.app lookup addr)) (.app .self next))

def drawCost (m M K : ℕ) := m*(30*M.size+K+70)+5

theorem draw_run {m i M K : ℕ} {f : Fin m → Tape} {g : T}
    (h : ∀ j : Fin m, ∃ t, Call g (num (i+j.val)) t K ∧ RTape (f j) t)
    (le : i+m ≤ M) (ρ : T) :
    ∃ v, Within drawBody (frame (.pair (num m) (.pair (num i) g)) drawBody ρ)
      v (drawCost m M K) ∧ RL RDraw (List.ofFn (fun j => trip (f j))) v := by
  unfold drawCost
  induction m generalizing i with
  | zero =>
    rw [List.ofFn_zero,num_zero]
    exact ⟨_,(Within.arg.left.no .literal).mono (by omega),rfl⟩
  | succ m ih =>
    have tail : ∀ j : Fin m, ∃ t, Call g (num (i+1+j.val)) t K ∧ RTape (f j.succ) t := by
      intro j
      rw [show i+1+j.val=i+j.succ.val by simp only [Fin.val_succ]; omega]
      exact h _
    obtain ⟨v,hv,rv⟩ := ih (f:=fun j => f j.succ) tail (by omega)
    obtain ⟨z,hz,⟨_,_,hp,hl,hr⟩,ht,_⟩ := h 0
    let e := frame (.pair (num (m+1)) (.pair (num i) g)) drawBody ρ
    have a : Within .arg e (.pair (num (m+1)) (.pair (num i) g)) 2 := .arg
    have u := hz.run a.right.right a.right.left
    let pack := T.mk (.fst (.fst .arg)) (.mk (.snd (.fst .arg)) (.fst (.snd .arg)))
    have p : Within .arg (frame z pack e) z 2 := .arg
    have pr := p.fst
    rw [hp] at pr
    have cur := Within.app .lam u (pr.left.mk (pr.right.mk p.snd.fst))
    have r := Within.app Within.self
      ((BitYProbeCount.pred a.left).mk ((BitYProbeCount.succ a.right.left).mk a.right.right)) hv
    rw [List.ofFn_succ,Nat.succ_mul m]
    have s1 := Nat.size_le_size (show m+1≤M by omega)
    have s2 := Nat.size_le_size (show i≤M by omega)
    exact ⟨_,(a.left.positive (Nat.succ_pos _) (cur.mk r)).mono (by omega),_,_,rfl,
      ⟨_,_,rfl,hl,_,_,rfl,hr,ht⟩,rv⟩

theorem to_finite {m : ℕ} {S : Fin m → Type} {Q : ∀ i, Rel (S i)}
    {f : ∀ i, S i} {g : T} (h : Arrow (RF m) Q f g) : ∃ K, FinCalls Q K f g := by
  have a : ∀ i : Fin m, ∃ t j, Call g (num i.val) t j ∧ Q i (f i) t := by
    intro i
    obtain ⟨t,h,r⟩ := h i _ rfl
    obtain ⟨j,hj⟩ := app_call h
    exact ⟨_,_,hj,r⟩
  choose t j hj r using a
  exact ⟨Finset.univ.sup j,fun i => ⟨_,(hj i).mono (Finset.le_sup (Finset.mem_univ i)),r i⟩⟩

theorem to_lookups {m : ℕ} {S : Option (Fin m) → Type} {Q : ∀ i, Rel (S i)}
    {f : ∀ i, S i} {g : T} (h : Arrow (I m) Q f g) : ∃ K, Lookups Q K f g := by
  have a : ∀ i, ∃ t j, Call g (BitYFamily.slot i) t j ∧ Q i (f i) t := by
    intro i
    have ri : I m i (BitYFamily.slot i) := by
      cases i with
      | none => rfl
      | some _ => exact ⟨_,rfl,rfl⟩
    obtain ⟨t,h,r⟩ := h i _ ri
    obtain ⟨j,hj⟩ := app_call h
    exact ⟨_,_,hj,r⟩
  choose t j hj r using a
  exact ⟨Finset.univ.sup j,fun i => ⟨_,(hj i).mono (Finset.le_sup (Finset.mem_univ i)),r i⟩⟩

end BitYPublic
#print axioms BitYPublic.draw_run
