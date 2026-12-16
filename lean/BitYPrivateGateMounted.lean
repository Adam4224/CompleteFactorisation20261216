module

public import BitYPrivateGateRun
public import BitYPrivateCutoffs

@[expose] public section

/-! Curried private gate with counted metadata, cofactor descent, and
report assembly. It uses the same arguments as the generated gate. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open BitScreenArithmeticCutoffs (baseCutoff target)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def gateReady : T :=
  let N := index 5
  let a := index 3
  let base := T.fst .arg
  let y := T.fst (.snd .arg)
  let L := T.snd (.snd .arg)
  let tape := index 1
  .app (.lam numericalGate) (.mk N (.mk a (.mk base (.mk y (.mk L tape)))))

def countedGateBody : T :=
  .app (.lam gateReady) (.app (.lam (BitYSeed.body cutoff_pair_fast)) (.mk (index 5) (.mk (index 4) (index 3))))

def countedGateCode : T := lamN 8 countedGateBody

def countedGateEnv (s : CutoffArgs) (a : ℕ) (w : List Bool) (ρ : T) : T :=
  frameN countedGateBody [.nil,.nil,num s.k,num s.N,num s.screen.val,num a,.nil,.bits w] ρ

theorem paid_gate_source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : CutoffArgs) {a : ℕ} (pos : 0<a) (w : List Bool) :
    BitPrivatePaidScreen.gate rh grh s.k s.N s.screen a pos w =
      BitScreenArithmeticNativeGate.prepared rh grh s.N s.screen a pos (baseCutoff s.k s.N s.screen)
        (target s.N s.screen) (genusPrefix rh grh (baseCutoff s.k s.N s.screen) s.N.size s.N pos) w := by
  have genus : (fun t => (BitPrivatePaidScreen.paidWalk rh grh s.k s.N s.screen a pos t).out) =
      genusPrefix rh grh (baseCutoff s.k s.N s.screen) s.N.size s.N pos :=
    funext (paid_gate_genus rh grh s.k s.N s.screen pos)
  unfold BitPrivatePaidScreen.gate BitScreenArithmeticNativeGate.run
  rw [genus]

theorem counted_gate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : CutoffArgs) {a : ℕ} (pos : 0<a) (w : List Bool) (ρ : T) {F G : ℕ}
    (fee : FastFee s.N (target s.N s.screen) s.N.size F)
    (genus : Within runGenus (.pair (runInput (baseCutoff s.k s.N s.screen) s.N.size s.N a w) (.pair runGenus .nil))
      (treeTape (genusPrefix rh grh (baseCutoff s.k s.N s.screen) s.N.size s.N pos w)) G) :
    Within countedGateBody (countedGateEnv s a w ρ)
      (reportTape (BitPrivatePaidScreen.gate rh grh s.k s.N s.screen a pos w))
      (G+gateExtra s.N a F+(s.width+2)^BitYSeed.exp cutoff_pair_fast+38*s.N.size+560) := by
  let env := countedGateEnv s a w ρ
  let next := T.pair s.result (.pair gateReady env)
  have k : Within (index 5) env (num s.k) 12 := indexed 5 rfl
  have n : Within (index 4) env (num s.N) 10 := indexed 4 rfl
  have i : Within (index 3) env (num s.screen.val) 8 := indexed 3 rfl
  have setup := Within.app Within.lam (Within.mk k (Within.mk n i)) (BitYSeed.priced cutoff_pair_fast s _)
  have NRep : Within (index 5) next (num s.N) 12 := indexed 5 rfl
  have aRep : Within (index 3) next (num a) 8 := indexed 3 rfl
  have bRep : Within (.fst .arg) next (num (baseCutoff s.k s.N s.screen)) 3 := Within.arg.left
  have yRep : Within (.fst (.snd .arg)) next (num (target s.N s.screen)) 4 := Within.arg.right.left
  have LRep : Within (.snd (.snd .arg)) next (num s.N.size) 4 := Within.arg.right.right
  have tape : Within (index 1) next (.bits w) 4 := indexed 1 rfl
  have work := numerical_gate_counted rh grh s.screen pos fee w genus (.pair numericalGate next)
  rw [paid_gate_source]
  refine (Within.app Within.lam setup (Within.app Within.lam
    (Within.mk NRep (Within.mk aRep (Within.mk bRep (Within.mk yRep (Within.mk LRep tape))))) work)).mono ?_
  omega

theorem counted_gate_rule (ρ : T) : Realizes PaidGateRel BitPrivatePaidScreen.gate countedGateCode ρ := by
  unfold PaidGateRel countedGateCode
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro pos _ rfl
  apply Realizes.lam
  intro w t rep
  have eq := BitYCoin.input_repr w t rep
  subst t
  let y := target N i
  obtain ⟨F,fee⟩ := bounded_fees (fun b => fastNodePrice ⟨b,y,N.size,N.size⟩
    (nativeCap (FastEllipticSchedule.width y+1))+walkWork b N+300) N
  obtain ⟨_,_,genus⟩ := genus_counted rh grh
  exact ⟨_,(counted_gate rh grh ⟨k,N,i⟩ pos w ρ fee
    (genus (baseCutoff k N i) N.size N a pos w (.pair runGenus .nil))).value,
    report_tape_rel _⟩

end BitYPrivate
