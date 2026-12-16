module

public import BitYScreenTally

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYSeed (body exp priced)
open BitYPre (indexed le_apply)
open BitPrivateBandTest (quota passes)

def passBody :=
  let q := (body quotaFast).lam.app ((index 2).mk (index 1))
  let l := (T.mk (.literal tallyBody) ((index 2).mk (index 1))).app T.arg.fst
  (leCode.app q).app l

def passCode := lamN 4 passBody
def passEnv (a N : ℕ) (i : Fin 5) (s ρ : T) := frameN passBody [num a,num N,num i.val,s] ρ
def passFee (w : ℕ) := (w+2)^exp quotaFast+w*tallyStep w+38*w+150

theorem passed (N : ℕ) (i : Fin 5) (s : State a) (hs : StateR a s t)
    (hn : N.size≤w) (ha : a.size≤w) (ρ : T) :
    Within passBody (passEnv a N i t ρ) (.bit (passes N i s)) (passFee w) := by
  let e := passEnv a N i t ρ
  have p := (indexed 2 (ρ:=e) (x:=num N) rfl).mk (indexed 1 (ρ:=e) (x:=num i.val) rfl)
  have q := Within.app .lam p (priced quotaFast ⟨N,i⟩ _)
  have arg : Within T.arg.fst e (factorsTree s.factors) 3 := by rw [←factors_eq hs.1]; exact Within.arg.fst
  have l := (limits s).2.1.trans ha
  have run := tally_run hn l (fun z hz=>(factors_width s z hz).trans ha) i
  have o := Within.app (.mk .literal p) arg run
  have b := Nat.mul_le_mul_right (tallyStep w) l
  have r := (BitYPre.size_self (tally N i s.factors)).trans ((tally_le N i s.factors).trans l)
  have cap := Nat.pow_le_pow_left (show N.size+2≤w+2 by omega) (exp quotaFast)
  exact (le_apply q o).mono (by unfold passFee; simp only [Band.scale]; omega)

abbrev PassRule : Rel (∀ {a : ℕ}, ℕ → Fin 5 → State a → Bool) :=
  Arrow RN (fun a=>Arrow RN (fun _=>Arrow (RF 5) (fun _=>Arrow (StateR a) (fun _=>RB))))

theorem pass_rule (ρ : T) : Realizes PassRule (@passes) passCode ρ := by
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro s t hs
  exact ⟨_,(passed N i s hs (le_max_left _ _) (le_max_right _ _) ρ).value,rfl⟩
end BitYScreen
#print axioms BitYScreen.pass_rule
