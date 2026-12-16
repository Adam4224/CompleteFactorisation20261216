module

public import BitTapePickPattern

@[expose] public section

/-! A delimited Boolean encoding for the data used by the backend.
Its length is bounded by the volume of the same records in the reached
archive. No numerical label which is absent from that bound is needed. -/
namespace BitTape.Pick.Content
open NativeMixedLedger (Archive FieldSlot slotID)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagScan (Meter read pair atom record walk join)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
variable {X Y : Type} {raw k N : ℕ}

structure Code (X : Type) where
  put : X → List Bool
  unique : ∀ {x y : X} {a b : List Bool}, put x ++ a = put y ++ b → x=y ∧ a=b

def item : Code Bool where
  put b := [b]
  unique h := List.cons.inj h

def together (f : Code X) (g : Code Y) : Code (X × Y) where
  put p := f.put p.1 ++ g.put p.2
  unique h := by
    rw [List.append_assoc,List.append_assoc] at h
    obtain ⟨left,r⟩ := f.unique h
    obtain ⟨right,t⟩ := g.unique r
    exact ⟨Prod.ext left right,t⟩

def seq (f : Code X) : List X → List Bool
  | [] => [false]
  | x::xs => true :: (f.put x ++ seq f xs)

def many (f : Code X) : Code (List X) where
  put := seq f
  unique := by
    intro xs
    induction xs with
    | nil => intro ys a b h; cases ys <;> simp [seq] at h ⊢; exact h
    | cons x xs ih =>
      intro ys a b h
      cases ys with
      | nil => simp [seq] at h
      | cons y ys =>
        simp only [seq,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
        obtain ⟨rfl,t⟩ := f.unique h
        obtain ⟨rfl,q⟩ := ih t
        exact ⟨rfl,q⟩

theorem Code.inj (c : Code X) : Function.Injective c.put := by
  intro x y h
  exact (c.unique (congrArg (· ++ []) h)).1

def nat : Code ℕ where
  put n := (many item).put (low n n.size)
  unique := by
    intro x y a b h
    obtain ⟨eq,rfl⟩ := (many item).unique h
    have l : x.size=y.size := by simpa [low] using congrArg List.length eq
    rw [←l] at eq
    exact ⟨Merge.low_inj (Nat.lt_size_self x) (by rw [l]; exact Nat.lt_size_self y) eq,rfl⟩

def Fits (c : Code X) (x : X) (b : Meter) := (c.put x).length ≤ 2*b.bits

theorem together_bound {x : X} {y : Y} {f : Code X} {g : Code Y} {a b : Meter}
    (hx : Fits f x a) (hy : Fits g y b) : Fits (together f g) (x,y) (join a b) := by
  simp only [Fits,together,List.length_append,join] at *
  omega

theorem map_bound {f : Code X} {m : Y → Meter} (p : Y → X)
    (h : ∀ x, Fits f (p x) (m x)) (xs : List Y) :
    Fits (many f) (xs.map p) (walk m xs) := by
  induction xs with
  | nil => exact (by decide : 1≤2*(Nat.size 0+1))
  | cons x xs ih =>
    specialize h x
    simp only [Fits,many,List.map_cons,seq,List.length_cons,List.length_append,walk,join] at *
    omega

theorem many_bound {f : Code X} {m : X → Meter} (h : ∀ x, Fits f x (m x)) (xs : List X) :
    Fits (many f) xs (walk m xs) := by
  simpa only [List.map_id] using map_bound (f:=f) (m:=m) id h xs

theorem nat_bound (x : ℕ) : Fits nat x (read x) := by
  have len (xs : List Bool) : (seq item xs).length=2*xs.length+1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [seq,List.length_cons,List.length_append,ih,List.length_cons]
      have : (item.put x).length=1 := rfl
      omega
  simp only [Fits,nat,many,len,BitFlagScan.read]
  rw [show (low x x.size).length=x.size by simp [low]]
  omega

end BitTape.Pick.Content
#print axioms BitTape.Pick.Content.nat_bound
