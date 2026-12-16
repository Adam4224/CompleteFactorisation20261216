module

public import AdaptiveClassTape

@[expose] public section

/-! Astra 6.2. An explicit input budget controls both the unread suffix
and stability under adding arbitrary fair bits. This permits a numerical
word length even when the distribution proof chose a larger witness. -/
namespace BoundedNativeWord
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw

def Local (p : Cursor α) (n : ℕ) := ∀ w : List Bool,n≤w.length →
  w.length≤(p w).2.length+n ∧ ∀s : List Bool,p (w++s)=((p w).1,(p w).2++s)

theorem increase {p : Cursor α} {a b : ℕ} (h : Local p a) (le : a≤b) : Local p b := by
  intro w room
  obtain ⟨cost,app⟩:=h w (le.trans room)
  exact ⟨by omega,app⟩

theorem pure (x : α) : Local (pureValue x) 0 := by
  intro w _;exact ⟨by simp [pureValue],fun _=>rfl⟩

theorem read_append (r : Reader α) (w rest : List Bool) (v : α)
    (seen : r.read w=some (v,rest)) (s : List Bool) :
    r.read (w++s)=some (v,rest++s) := by
  induction r generalizing w with
  | done a=>
    simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    rw [←seen.1,←seen.2];rfl
  | draw l u hl hu=>
    cases w with
    | nil=>contradiction
    | cons b w=>cases b with
      | false=>exact hl w seen
      | true=>exact hu w seen

theorem depth_of_total (r : Reader α) (n : ℕ)
    (total : ∀w : List Bool,w.length=n→(r.read w).isSome=true) : r.depth≤n := by
  induction r generalizing n with
  | done a=>exact Nat.zero_le _
  | draw l u hl hu=>
    cases n with
    | zero=>exact False.elim (by simpa [Reader.read] using total [] rfl)
    | succ n=>
      have a:=hl n (fun w hw=>total (false::w) (by simp [hw]))
      have b:=hu n (fun w hw=>total (true::w) (by simp [hw]))
      exact Nat.succ_le_succ (max_le a b)

theorem certified (p : Cursor α) (r : Reader α) (n : ℕ)
    (agree : ∀w : List Bool,n≤w.length → Reader.read r w=some (p w)) : Local p n := by
  have depth:=depth_of_total r n (fun w hw=>by rw [agree w hw.ge];rfl)
  intro w room
  have first:=agree w room
  obtain ⟨x,rest,seen⟩ : ∃x rest,p w=(x,rest):=⟨_,_,Prod.mk.eta.symm⟩
  rw [seen] at first ⊢
  refine ⟨?_,fun s=>?_⟩
  · have cost:=LiteralIntervalRetry.consumed r w rest x first
    dsimp only;omega
  · have h:=agree (w++s) (by rw [List.length_append];omega)
    exact Option.some.inj (h.symm.trans (read_append r w rest x first s))

theorem chain_of_reached (p : Cursor α) (f : α→Cursor β) {a b : ℕ} (first : Local p a)
    (next : ∀w : List Bool,a≤w.length→Local (f (p w).1) b) : Local (chain p f) (a+b) := by
  intro w room
  obtain ⟨cost,app⟩:=first w (by omega)
  obtain ⟨cost',app'⟩:=next w (by omega) (p w).2 (by omega)
  refine ⟨?_,fun s=>?_⟩
  · change w.length≤(f (p w).1 (p w).2).2.length+(a+b)
    omega
  · simp only [chain,app s,app' s]

theorem optional (p : Cursor (Option α)) (f : α→Cursor (Option β)) {a b : ℕ}
    (first : Local p a) (next : ∀w : List Bool,a≤w.length→∀z,(p w).1=some z→Local (f z) b) :
    Local (KalaiBinaryClassCursor.bind p f) (a+b) := by
  let k : Option α→Cursor (Option β):=fun z=>z.elim (pureValue none) f
  have eq : KalaiBinaryClassCursor.bind p f=chain p k := by
    funext w
    obtain ⟨z,t,h⟩ : ∃z t,p w=(z,t):=⟨_,_,Prod.mk.eta.symm⟩
    cases z <;> simp [chain,k,KalaiBinaryClassCursor.bind,h,pureValue]
  rw [eq]
  apply chain_of_reached p k first
  intro w hw
  cases h : (p w).1 with
  | none=>exact increase (pure none) (Nat.zero_le _)
  | some x=>exact next w hw x h

theorem map (p : Cursor α) {a : ℕ} (loc : Local p a) (f : α→β) :
    Local (fun w=>(f (p w).1,(p w).2)) a := by
  intro w hw
  exact ⟨(loc w hw).1,fun s=>by dsimp only;rw [(loc w hw).2 s]⟩

theorem pull {p : Cursor α} {q : Cursor β} (e : α→β) (inj : Function.Injective e)
    (agree : ∀w,q w=(e (p w).1,(p w).2)) {n : ℕ} (loc : Local q n) : Local p n := by
  intro w room
  obtain ⟨count,app⟩:=loc w room
  rw [agree w] at count
  refine ⟨count,fun s=>?_⟩
  have eq:=app s
  rw [agree (w++s),agree w] at eq
  have left:=congrArg (Prod.fst : β×List Bool→β) eq
  have right:=congrArg (Prod.snd : β×List Bool→List Bool) eq
  exact Prod.ext (inj left) right

theorem retry (p : Cursor (Option α)) {a : ℕ} (h : Local p a) (n : ℕ) :
    Local (KalaiBinaryClassCursor.retry p n) (n*a) := by
  induction n with
  | zero=>rw [Nat.zero_mul];exact pure none
  | succ n ih=>
    let f : Option α→Cursor (Option α):=fun z=>match z with
      | none=>KalaiBinaryClassCursor.retry p n
      | some x=>pureValue (some x)
    have equal : KalaiBinaryClassCursor.retry p (n+1)=chain p f := by
      funext w
      obtain ⟨z,t,e⟩ : ∃z t,p w=(z,t):=⟨_,_,Prod.mk.eta.symm⟩
      cases z <;> simp [KalaiBinaryClassCursor.retry,chain,f,e,pureValue]
    rw [equal,Nat.succ_mul,Nat.add_comm]
    apply chain_of_reached p f h
    intro w _
    cases (p w).1 with
    | none=>exact ih
    | some x=>exact increase (pure (some x)) (Nat.zero_le _)

theorem stabilize (p : Cursor α) {n : ℕ} (h : Local p n) (f : α→ℝ) (u : ℕ) (room : n≤u) (e : ℕ) :
    uniform (u+e) (fun w=>f (p w).1)=uniform u (fun w=>f (p w).1) := by
  rw [Nat.add_comm u e,←uniform_take u e (fun w=>f (p w).1)]
  have same (w : List Bool) (len : w.length=e+u) : f (p w).1=f (p (w.take u)).1 := by
    have hw : n≤(w.take u).length := by rw [List.length_take,len];omega
    have eq:=congrArg Prod.fst ((h (w.take u) hw).2 (w.drop u))
    rw [List.take_append_drop] at eq
    exact congrArg f eq
  exact le_antisymm (uniform_mono _ _ _ fun w hw=>(same w hw).le)
    (uniform_mono _ _ _ fun w hw=>(same w hw).ge)

end BoundedNativeWord
set_option linter.hashCommand false in
#print axioms BoundedNativeWord.stabilize
