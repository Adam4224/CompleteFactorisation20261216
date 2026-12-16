module

public import BitYArithmeticPowMod
public import BitYPreResidue
public import BitYProbeCountMeters
public import BitPublicFinalClock

@[expose] public section

/-! Binary arithmetic for the final scalar join. The power is reduced
at each multiplication, and its source meter is also returned exactly. -/
namespace BitYScalar

open BitXCode BitYCost BitYFeasible BitYPre
open BitYArithmetic (powModStep powMod_loop mulRed)
open BitPublicModularClock (natPowerRun unitTicks natPower_value)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

theorem mod_pow_counted {n : ℕ} {a : ZMod n} {b : ℕ} {N A B ρ : T} {i j k : ℕ}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j)
    (hb : Within B ρ (num b) k) :
    Within (.app (.app (.app zmodPowCode N) A) B) ρ (residue n (a^b))
      (i+j+k+b.size*powModStep n.size+440) := by
  refine (curried_residue (P := zmodPowBody) hn ha hb (c := b.size*powModStep n.size+434) ?_).mono ?_
  swap
  · omega
  intro env
  let body := zmodPowBody (.fst (.snd (.snd .outer))) (.fst .outer) .arg
  let e := T.pair (num b) (.pair body
    (.pair (residue n a) (.pair (.lam body) (.pair (num n) (.pair (.lam (.lam body)) env)))))
  have nm : Within (.fst (.snd (.snd .outer))) e (num n) 6 := Within.outer.right.right.left
  have ar : Within (.fst .outer) e (residue n a) 4 := Within.outer.left
  have ex : Within .arg e (num b) 2 := Within.arg
  have rep := zmodPow_body (a:=a) nm.value ar.value ex.value
  rw [residue_pos pos] at ar
  have loop := powMod_loop e a.val b n n.size pos (residue_width pos a) le_rfl
  have work := Within.positive (a := .app (.app intPowCode (.fst .outer)) .arg) nm pos
    (Within.app Within.lam (Within.mk ar (Within.mk ex nm)) loop)
  exact within_value (work.mono (by omega)) rep

variable {S : Type} {e : S → T} {w n b A : S → ℕ}

theorem power_fast {a : ∀s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hn : Num e w n) (hb : Num e w b)
    (ha : Fast e w (fun s => residue (n s) (a s))) :
    Fast e w (fun s => residue (n s) (a s ^ b s)) := by
  obtain ⟨pn,_,cn,en⟩ := hn.fast
  obtain ⟨pa,_,ca,ea⟩ := ha
  obtain ⟨pb,_,cb,eb⟩ := hb.fast
  have d := hn.width
  have p : Small w (fun s => powModStep (n s).size) := by
    unfold powModStep mulRed
    exact ((Small.const 2).mul
      (((d.mul (((Small.const 64).mul d).add (.const 60))).add
      ((d.add d).mul (((Small.const 159).mul d).add (.const 192)))).add (.const 53))).add (.const 42)
  refine ⟨.app (.app (.app zmodPowCode pn) pa) pb,_,
    (((cn.add ca).add cb).add (hb.width.mul p)).add (.const 440),?_⟩
  intro s ρ
  exact mod_pow_counted (pos s) (en s ρ) (ea s ρ) (eb s ρ)

theorem unit_fee (hA : Num e w A) (hn : Num e w n) :
    Num e w (fun s => unitTicks (A s) (n s)) := by
  unfold unitTicks
  have k := hn.size.add (.const 1)
  exact (((Num.const 32).mul (hA.add (.const 1))).mul (k.mul k)).eq
    (fun _ => by rw [pow_two])

theorem power_fee {a : ∀s, ZMod (n s)} (hA : Num e w A) (hn : Num e w n) (hb : Num e w b) :
    Num e w (fun s => (natPowerRun (A s) (a s) (b s)).2) := by
  refine ((((BitYProbeCount.power_fee hb).add hb.size).add (.const 1)).mul
    (unit_fee hA hn)).eq ?_
  intro s
  simp only [natPowerRun, BitYProbeCount.power_eq]

theorem power_run {a : ∀s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hA : Num e w A) (hn : Num e w n) (hb : Num e w b)
    (ha : Fast e w (fun s => residue (n s) (a s))) :
    Fast e w (fun s => .pair (residue (n s) (natPowerRun (A s) (a s) (b s)).1)
      (num (natPowerRun (A s) (a s) (b s)).2)) := by
  have h := (power_fast pos hn hb ha).pair (power_fee (a:=a) hA hn hb).fast
  obtain ⟨p,f,small,run⟩ := h
  exact ⟨p,f,small,fun s ρ => by simpa only [natPower_value] using run s ρ⟩

end BitYScalar

#print axioms BitYScalar.mod_pow_counted
#print axioms BitYScalar.power_run
