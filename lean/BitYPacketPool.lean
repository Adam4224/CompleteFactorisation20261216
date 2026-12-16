module

public import BitYPacketLoop

@[expose] public section

/-! Return to the actual pool expression of the numerical setup cursor.
The delayed call and its final application both pay interpreter visits. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
open BitYBaseCalls (Coefficients)
open BitYSeed (unary_count binary_count fast_mainHeight fast_mainScale fast_auxiliaryHeight fast_auxScale)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainDegree auxiliaryDegree)
open BitNumericalSetupCursor (mainScale auxScale)
open BitYArithmetic (primeCode)

open BitYDelayed (call smaller delay)
noncomputable def go := T.app (.app (.lam (.lam (call smaller))) (index 1))
  (.app handler (index 2))
noncomputable def pool := curry 3 (T.app go (index 0))
noncomputable def poolEnv (f : T) (n : ℕ) (t : List Bool) (ρ : T) :=
  put [f,num n,.bits t] pool ρ

theorem enter {f : T} {A : ℕ} (read : Paced f A) (n : ℕ) (t : List Bool) (ρ : T) :
    Reads (.app go (index 0)) (poolEnv f n t ρ) (bill A n n + 15*n+100) := by
  let e := poolEnv f n t ρ
  let cap := BitYDelayCost.closure smaller (num n) e
  obtain ⟨u,h,work⟩ := delayed read e cap n n le_rfl
  have r : Within (call smaller) (.pair (fn f e) cap) u (7+1+(15*n+23+17)+1) :=
    h.run (.app .lam Within.outer.left .lam) .literal
  have g : Within go e u (1+4+1+1+(1+6+1+1)+(7+1+(15*n+23+17)+1)+1) :=
    Within.app (.app .lam (idx 1 (num n) (env:=e) rfl) .lam)
      (.app .lam (idx 2 f (env:=e) rfl) .lam) r
  obtain ⟨y,z,k⟩ := work t
  exact ⟨y,(z.run g (idx 0 (.bits t) (env:=e) rfl)).mono (by omega),k⟩

theorem pool_counted {a b c f ρ : T} {A n i j k : ℕ} {t : List Bool}
    (read : Paced f A) (ha : Within a ρ f i) (hb : Within b ρ (num n) j)
    (hc : Within c ρ (.bits t) k) :
    Reads (.app (.app (.app pool a) b) c) ρ (i+j+k+bill A n n+15*n+110) := by
  obtain ⟨y,z,r⟩ := enter read n t ρ
  exact ⟨y,(Within.app (.app (.app .lam ha .lam) hb .lam) hc z).mono (by omega),r⟩

end
end BitYReaders
#print axioms BitYReaders.pool_counted
