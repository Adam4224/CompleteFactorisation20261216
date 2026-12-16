module

public import BitYExecuteLink
public import BitYRowsRate

@[expose] public section

/-! The reader under the generated dispatch. A row receipt refers to
the exact source event, records and unread suffix. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)

structure Input (k N n m : ℕ) (τ x y : T) (w : List Bool) (ρ : T) : Prop where
  k₀ : get ρ 21 = num k
  N₀ : get ρ 20 = num N
  n₀ : get ρ 14 = num n
  m₀ : get ρ 13 = num m
  test₀ : get ρ 7 = .pair primeCode.right τ
  x₀ : get ρ 6 = x
  y₀ : get ρ 5 = y
  w₀ : get ρ 1 = .bits w

variable {k N n m : ℕ} [NeZero N] {τ x y ρ z : T} {w t : List Bool}

theorem read (h : Input k N n m τ x y w ρ) (hx : Coefficients N n x)
    (hy : Coefficients N m y) :
    Reads compute ρ (BitYReaders.total k N n m+220) := by
  obtain ⟨v,r,o⟩ := BitYReaders.run (k:=k) hx hy τ w ρ
  have a := idx 21 (num k) h.k₀
  have b := idx 20 (num N) h.N₀
  have c := idx 14 (num n) h.n₀
  have d := idx 13 (num m) h.m₀
  have f := idx 7 (.pair primeCode.right τ) h.test₀
  have g := idx 6 x h.x₀
  have j := idx 5 y h.y₀
  have l := idx 1 (.bits w) h.w₀
  exact ⟨v,(Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam a .lam)
    b .lam) c .lam) d .lam) .literal .lam) f .lam) g .lam) j .lam) l r).mono (by omega),o⟩

theorem bits_injective {u v : List Bool} (h : T.bits u = T.bits v) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons b bs => exact False.elim (T.noConfusion h)
  | cons a as ih =>
    cases v with
    | nil => exact False.elim (T.noConfusion h)
    | cons b bs =>
      change T.pair (.bit a) (.bits as) = T.pair (.bit b) (.bits bs) at h
      have ab : a=b := by
        have eq := (T.pair.inj h).1
        cases a <;> cases b <;> simp_all only [T.bit, Bool.false_eq_true, ↓reduceIte,
          reduceCtorEq]
      rw [ab,ih (T.pair.inj h).2]

theorem seen {S : Seed N n (M N)} {U : Seed N m (fieldHeight k N)}
    (h : Input k N n m τ x y w ρ) (sx : RSeed N n (M N) S x)
    (sy : RSeed N m (fieldHeight k N) U y)
    (row : Eval compute ρ (somePair (.pair (.tag 1) z) (.bits t))) :
    ∃ p : Records n m, RoughSourcedProbeCursor.initial (k:=k) test S U w = some (.row p,t) ∧
      Produced k N n m p z.left := by
  have a : Realizes RN k (index 21) ρ := ⟨_,(idx 21 _ h.k₀).value,rfl⟩
  have b : Realizes RN N (index 20) ρ := ⟨_,(idx 20 _ h.N₀).value,rfl⟩
  have c : Realizes RN n (index 14) ρ := ⟨_,(idx 14 _ h.n₀).value,rfl⟩
  have d : Realizes RN m (index 13) ρ := ⟨_,(idx 13 _ h.m₀).value,rfl⟩
  have e := erased (inferInstance : NeZero N) ρ
  obtain ⟨u,v,o⟩ := YPrograms.correct.NativeLiteralPrimeTest.test τ
  have eq : u = .pair primeCode.right τ := BitYProbeCount.evaluation_unique v .lam
  subst u
  have f : Realizes (Arrow RN fun _ => RB) test (index 7) ρ := ⟨_,(idx 7 _ h.test₀).value,o⟩
  have g : Realizes (RSeed N n (M N)) S (index 6) ρ := ⟨_,(idx 6 _ h.x₀).value,sx⟩
  have j : Realizes (RSeed N m (fieldHeight k N)) U (index 5) ρ := ⟨_,(idx 5 _ h.y₀).value,sy⟩
  have l : Realizes (RL RB) w (index 1) ρ := ⟨_,(idx 1 _ h.w₀).value,bool_bits w⟩
  obtain ⟨v,ev,rel⟩ := (((((((((BitYSetup.strong ρ).app a).app b).app c).app d).app e).app f).app g).app j).app l
  rw [BitNumericalSetupCursor.run_eq test S U (NeZero.pos N) w,
    BitYProbeCount.evaluation_unique ev row] at rel
  cases hit : RoughSourcedProbeCursor.initial (k:=k) test S U w with
  | none =>
    rw [hit] at rel
    exact False.elim (T.noConfusion rel)
  | some ans =>
    obtain ⟨out,tail⟩ := ans
    rw [hit] at rel
    obtain ⟨p,hp,r,s,hs,hr,ht⟩ := rel
    cases hp
    cases hs
    have same := BitYPhase.bits_eq ht
    have et := bits_injective same
    change t = tail at et
    subst tail
    change BitYSetup.Field.OutcomeR N (BitYSetup.Assembled n m) out (.pair (.tag 1) z) at hr
    cases out with
    | failed => exact False.elim (T.noConfusion hr.1)
    | factor => exact False.elim (T.noConfusion (T.pair.inj hr.1).2)
    | row p => exact ⟨p,rfl,test,S,U,w,t,ρ,_,_,_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,j,l,row,hit,rfl⟩

end
end BitYExecute
#print axioms BitYExecute.read
#print axioms BitYExecute.seen
