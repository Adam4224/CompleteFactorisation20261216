module

public import PrivateFactorSearchLoop
public import FifthRationalLedger

@[expose] public section

/-! Astra 6.2. A complete private row evaluates each returned word
with the exact multiplicity of its verified numerical prime. -/
noncomputable section
namespace PrivateWordProduct
open Finset MainInternalChildLoop FifthRationalLedger
open MainInternalRequestLoop (Word)
open scoped Classical
set_option maxRecDepth 15500
set_option maxHeartbeats 2200000

abbrev Records := List ((ℕ×ℕ)×Word)

def value (N Q r : ℕ) (ws : Records) : ZMod N :=
  (ws.map (fun w=>(rationalValue N Q w.2 * fieldValue N Q r w.2)^w.1.2)).prod

def units (N Q r : ℕ) (ws : Records) : Prop :=
  ∀w∈ws,∀atom∈w.2,IsUnit (evalAtom N Q r atom)

theorem actual {N : ℕ} (Q r : ℕ) (T : ℕ→Type) (search : (p : ℕ)→T p→Outcome N Word)
    (fs : SmallPart.Factors) (bits : PrivateFactorSearchLoop.Coins T fs) (ws : Records)
    (each : ∀pe∈fs,∀(t : T pe.1) (w : Word),search pe.1 t=.row w →
      (∀atom∈w,IsUnit (evalAtom N Q r atom)) ∧ rationalValue N Q w*fieldValue N Q r w=(pe.1:ZMod N))
    (returned : PrivateFactorSearchLoop.run T search fs bits=.row ws) :
    units N Q r ws ∧ value N Q r ws=(SmallPart.value fs:ZMod N) := by
  induction fs generalizing ws with
  | nil =>
    cases returned
    exact ⟨by simp [units],by simp [value,SmallPart.value]⟩
  | cons pe ps ih =>
    obtain ⟨p,e⟩:=pe
    obtain ⟨t,rest⟩:=bits
    cases first : search p t with
    | failed => simp [PrivateFactorSearchLoop.run,first] at returned
    | factor d ok => simp [PrivateFactorSearchLoop.run,first] at returned
    | row w =>
      cases tail : PrivateFactorSearchLoop.run T search ps rest with
      | failed => simp [PrivateFactorSearchLoop.run,first,tail,PrivateFactorSearchLoop.consReturned] at returned
      | factor d ok => simp [PrivateFactorSearchLoop.run,first,tail,PrivateFactorSearchLoop.consReturned] at returned
      | row more =>
        simp only [PrivateFactorSearchLoop.run,first,tail,PrivateFactorSearchLoop.consReturned,Outcome.row.injEq] at returned
        subst ws
        obtain ⟨ok,eval⟩:=each (p,e) (List.mem_cons_self ..) t w first
        obtain ⟨restOK,restEq⟩:=ih rest more (fun v hv => each v (List.mem_cons_of_mem _ hv)) tail
        constructor
        · intro x hx atom mem
          rcases List.mem_cons.mp hx with h|h
          · subst x;exact ok atom mem
          · exact restOK x h atom mem
        · simp only [value,List.map_cons,List.prod_cons]
          change (rationalValue N Q w * fieldValue N Q r w)^e*value N Q r more=_
          rw [eval,restEq]
          simp only [SmallPart.value,Nat.cast_mul,Nat.cast_pow]

end PrivateWordProduct
#print axioms PrivateWordProduct.actual
