module

public import BitYLastPublic
public import BitYLastSlots

@[expose] public section

/-! Price the actual arguments passed to validation and to the
public driver. A successful read returns the same row pointers. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYFlagPublic (driver body env)
open BitYSetup (get)
open BitYPublic (RKept)
open PrivateWordProduct (Records)
open BitPublicFinalCursor (readSlotsWith)

noncomputable def reading :=
  ((((curry 4 validation).app (index 18) |>.app (index 17)).app T.nil.literal).app (index 3))

noncomputable def launch (go : T) :=
  ((((((((((((((driver go).app (index 19)).app (index 18)).app (index 17)).app (index
    16)).app T.nil.literal).app (index 14)).app (index 13)).app T.nil.literal).app
    T.nil.literal).app (index 10)).app T.nil.literal).app (index 8)).app (index 0))

variable {k N n m : ℕ} {d u b g x go ρ : T} {xs : List (ℕ×Records)}

theorem reading_ok [NeZero N] (hk : get ρ 18 = num k) (hn : get ρ 17 = num N)
    (hx : get ρ 3 = x) (rep : RKept xs x) :
    ∃ z, Within reading ρ z (fee k N xs.length+100) ∧
      BitYPublic.Slots.Result (LatePrivateCutoffs.raw k N) x (readSlotsWith k N xs) z := by
  obtain ⟨z,t,h⟩ := validate rep k N ρ
  exact ⟨_,(Within.app (.app (.app (.app .lam (idx 18 _ hk) .lam) (idx 17 _ hn) .lam)
    .literal .lam) (idx 3 _ hx) t).mono (by omega),h⟩

structure Header (k N n m : ℕ) (d u b g x ρ : T) : Prop where
  config : get ρ 19=num k
  input : get ρ 18=num N
  main : get ρ 17=num n
  aux : get ρ 16=num m
  data : get ρ 14=d
  out : get ρ 13=u
  table : get ρ 10=b
  forms : get ρ 8=g
  log : get ρ 0=x

noncomputable def ready (go : T) (k N n m : ℕ) (d u b g x ρ : T) :=
  T.pair (body go)
    (put [num k,num N,num n,num m,.nil,d,u,.nil,.nil,b,.nil,g,x] (driver go) ρ)

theorem start (h : Header k N n m d u b g x ρ) (go : T) :
    Within (launch go) ρ (ready go k N n m d u b g x ρ) 450 := by
  unfold launch driver
  exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
    .lam (idx 19 _ h.config) .lam) (idx 18 _ h.input) .lam) (idx 17 _ h.main) .lam)
      (idx 16 _ h.aux) .lam) .literal .lam) (idx 14 _ h.data) .lam) (idx 13 _ h.out) .lam)
      .literal .lam) .literal .lam) (idx 10 _ h.table) .lam) .literal .lam)
      (idx 8 _ h.forms) .lam) (idx 0 _ h.log) .lam).mono (by decide)

theorem launch_ok {B : ℕ} {bits : List Bool} {z : T}
    (h : Within (body go) (env go k N n m d u b g x bits ρ) z B) :
    Call (ready go k N n m d u b g x ρ) (.bits bits) z B := Call.body h

end
end BitYLast
#print axioms BitYLast.launch_ok
