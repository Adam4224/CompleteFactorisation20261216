module

public import BitYPublicData
public import BitYSparseOrder

@[expose] public section

/-! Validate every absolute slot while keeping the original record pointers. -/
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

open BitYSparseMount BitYSparseCode
open LiteralReachedArchive (readSlots)
namespace Slots
def wrap : T := .branch .arg (.literal .nil) (.mk (.fst .outer) (.literal .nil))
def body : T :=
  .branch .arg (.mk .arg (.literal .nil))
    (.branch (lt (.fst (.fst .arg)) (.fst .outer)) (.literal .nil)
      (.app (.lam wrap) (.app .self (.snd .arg))))
def code := T.lam (.lam body)
def price (raw n : ℕ) := n*(38*raw.size+85)+8

variable {raw : ℕ} {v : T} {xs : List (ℕ×Records)}

def Result (raw : ℕ) (v : T) : Option (Returned raw) → T → Prop
  | none,z => z=.nil
  | some rows,z => z=.pair v .nil ∧ RRows raw rows v

theorem run (hv : RKept xs v) (ρ : T) :
    ∃ z, Within body (push v body (push (num raw) (.lam body) ρ)) z (price raw xs.length) ∧
      Result raw v (readSlots xs) z := by
  unfold price
  induction xs generalizing v with
  | nil =>
    change v=.nil at hv
    subst v
    exact ⟨_,(Within.no Within.arg (Within.arg.mk Within.literal)).mono (by simp),rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,r⟩ := x
    obtain ⟨_,w,rfl,⟨_,u,rfl,rfl,hr⟩,hw⟩ := hv
    let t := T.pair (.pair (num i) u) w
    let e := push t body (push (num raw) (.lam body) ρ)
    have arg : Within .arg e t 2 := .arg
    have cmp := lt_run arg.left.left Within.outer.left (min_le_right i.size raw.size)
    rw [List.length_cons,Nat.succ_mul,readSlots]
    by_cases ok : i < raw
    · rw [dite_eq_left ok]
      rw [decide_eq_true ok] at cmp
      obtain ⟨z,ev,hz⟩ := ih hw
      have c := Within.app Within.self arg.right ev
      cases eq : readSlots (raw:=raw) xs with
      | none =>
        rw [eq] at hz
        change z=.nil at hz
        subst z
        exact ⟨_,(arg.yes (cmp.yes (Within.app .lam c
          (Within.no Within.arg Within.literal)))).mono (by omega),rfl⟩
      | some row =>
        rw [eq] at hz
        obtain ⟨rfl,h⟩ := hz
        exact ⟨_,(arg.yes (cmp.yes (Within.app .lam c
          (Within.yes Within.arg (Within.outer.left.mk Within.literal))))).mono (by omega),
          rfl,_,_,rfl,⟨_,_,rfl,rfl,hr⟩,h⟩
    · rw [dite_eq_right ok]
      rw [decide_eq_false ok] at cmp
      exact ⟨_,(arg.yes (cmp.no .literal)).mono (by omega),rfl⟩

theorem correct {o : Option (Returned raw)} {z : T} (h : Result raw v o z) :
    RO (RRows raw) o z := by
  cases o with
  | none => exact h
  | some row => exact ⟨v,h⟩

abbrev Rule := Arrow RN fun {raw} => Arrow RKept fun _ => RO (RRows raw)
theorem realizes (ρ : T) : Realizes Rule (@readSlots) code ρ := by
  apply Realizes.lam
  rintro raw _ rfl
  apply Realizes.lam
  intro xs v h
  obtain ⟨z,e,hz⟩ := run (raw:=raw) h ρ
  exact ⟨z,e.value,correct hz⟩

theorem counted {a b ρ : T} {i j : ℕ}
    (ha : Within a ρ (num raw) i) (hb : Within b ρ v j) (hv : RKept xs v) :
    ∃ z, Within (.app (.app code a) b) ρ z (i+j+price raw xs.length+4) ∧
      Result raw v (readSlots xs) z := by
  obtain ⟨z,e,hz⟩ := run (raw:=raw) hv ρ
  exact ⟨z,(Within.app (Within.app .lam ha .lam) hb e).mono (by omega),hz⟩

theorem length {rows : Returned raw} (h : readSlots xs=some rows) : xs.length=rows.length := by
  induction xs generalizing rows with
  | nil => simp [readSlots] at h; subst rows; rfl
  | cons x xs ih =>
    obtain ⟨j,r⟩ := x
    rw [readSlots] at h
    split at h
    · cases e : readSlots (raw:=raw) xs with
      | none => simp [e] at h
      | some l =>
        simp only [e,Option.map_some,Option.some.injEq] at h
        subst rows
        simp only [List.length_cons,ih e]
    · contradiction

end Slots
end BitYPublic
#print axioms BitYPublic.Slots.realizes
#print axioms BitYPublic.Slots.counted
