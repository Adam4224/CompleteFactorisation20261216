module

public import AdaptiveClassTape
public import KalaiBinaryChronology

@[expose] public section

/-! Astra 6.2. Fair-word price of arbitrary events on the original array,
including events referring to unexposed entries of an early-stopping driver. -/
noncomputable section
namespace LiteralClassVector
open AdaptiveClassDraw AdaptiveClassTape FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiOuterAcceptance ClassSamplerPrecision Filter
open scoped BigOperators Classical Topology

def pack (n : ℕ) (x : α) (t : Fin n→α) : Fin (n+1)→α := Fin.cons x t

def separate (n : ℕ) (α : Type*) : (Fin (n+1)→α)≃α×(Fin n→α) where
  toFun t:=(t 0,fun i=>t i.succ)
  invFun t:=pack n t.1 t.2
  left_inv t:=Fin.cons_self_tail t
  right_inv t:=by rcases t with ⟨x,t⟩;simp [pack]

def decision : (n : ℕ)→((Fin n→α)→Bool)→Plan α n
  | 0,event=>.stop (event Fin.elim0)
  | n+1,event=>.ask (fun x=>decision n (fun t=>event (pack n x t)))

def sample (p : Cursor (Option α)) : (n : ℕ)→Cursor (Option (Fin n→α))
  | 0=>pureValue (some Fin.elim0)
  | n+1=>chain p (fun z=>z.elim (pureValue none)
      (fun x w=>let s:=sample p n w;(s.1.map (pack n x),s.2)))

theorem executed (p : Cursor (Option α)) (n : ℕ) (event : (Fin n→α)→Bool) (w : List Bool) :
    (execute p (decision n event) w).1=((sample p n w).1).elim false event := by
  induction n generalizing w with
  | zero=>rfl
  | succ n ih=>
    simp only [decision,execute,sample,chain]
    obtain ⟨z,rest,e⟩ : ∃z rest,p w=(z,rest):=⟨_,_,Prod.mk.eta.symm⟩
    rw [e]
    cases z with
    | none=>rfl
    | some x=>
      change (execute p (decision n (fun t=>event (pack n x t))) rest).1=_
      rw [ih]
      change ((sample p n rest).1.elim false (fun t=>event (pack n x t)))=(((sample p n rest).1.map (pack n x)).elim false event)
      cases (sample p n rest).1 <;> rfl

theorem averaged [Fintype α] (n : ℕ) (event : (Fin n→α)→Bool) :
    AdaptiveClassDraw.ideal (decision n event)=
      (∑ t : Fin n→α,score (event t))/(Fintype.card α:ℝ)^n := by
  classical
  induction n with
  | zero=>
    change score (event Fin.elim0)=_
    rw [Finset.univ_unique,Finset.sum_singleton,pow_zero,div_one]
    exact congrArg (fun v=>score (event v)) (Subsingleton.elim _ _)
  | succ n ih=>
    change (∑ x : α,AdaptiveClassDraw.ideal (decision n (fun t=>event (pack n x t))))/(Fintype.card α:ℝ)=_
    simp_rw [ih]
    rw [←Finset.sum_div,div_div,pow_succ]
    congr 1
    have sum:=Equiv.sum_comp (separate n α).symm (fun t=>score (event t))
    rw [Fintype.sum_prod_type] at sum
    simpa only [separate,Equiv.coe_fn_symm_mk] using! sum

theorem bits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀r R : ℕ, 2≤r → 1≤R → 2*R*(19+4*scale N)≤2^r →
    let K:=scale N
    let L:=PhysicalRectangleRatio.limits K r (count K r)
    ∀ event : (Fin R→Reduced N)→Bool, ∃B : ℕ,∀m,B≤m →
      (1/2:ℝ)*((∑ t : Fin R→Reduced N,score (event t))/(Fintype.card (Fin R→Reduced N):ℝ))≤
      uniform m (fun w=>score (((sample (KalaiBinaryClassCursor.accepted rh grh N L) R w).1).elim false event)) := by
  filter_upwards [AdaptiveClassTape.original rh grh] with N hN
  intro odd large r R acc many precision
  dsimp only
  intro event
  obtain ⟨B,h⟩:=hN odd large r R acc many precision (decision R event)
  refine ⟨B,fun m room=>?_⟩
  have b:=h m room
  simpa only [averaged,executed,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using b

end LiteralClassVector
set_option linter.hashCommand false in
#print axioms LiteralClassVector.bits
